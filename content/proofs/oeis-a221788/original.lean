import OMAStatements.S_oeis_a221788

/-!
Proof of Barker's g.f. and closed form for A221788.

Arrays of moves. A valid map `m` is the same as an array `dirOf m` giving the move (an index into
the offset tables `offS`, `offT`) of every cell, read by columns (the scan); every move stays inside
the array (`good_dirOf`, `valid_mapD`, `occ_dirOf`, `occ_mapD`). The occupancy of a cell in scan
row `s` only depends on the rows `s - 1`, `s`, `s + 1` of moves (`occD_arr`), through the
arrivals inside the row and the arrivals from its neighbours (`arr`). The row data are packed in
`INFO` and checked against the definitions (`info_ok`). Bad pairs of moves (2-loops and left turns) occur inside a row or between consecutive rows, so they are checked by the flag `rowTurn` and the bit `compat` of the edge codes (`nobad_dirOf`, `nobad_mapD`).

The automaton. For an array with `m + 1` scan rows, a tail is the code of its last row together with
the edge code `u` with the row before it (`EB` if none). The sets of tails reachable with a given
word of occupancy rows are the 85 lists `tails s` of a deterministic automaton (`tau`, state
85 is dead), the subset construction of the nondeterministic step: soundness (`sound`) and
completeness (`complete`) are inductions on the number of rows whose steps are finite checks
(`chk_fwd`, `chk_bwd`, the latter with stored witnesses `wit`). So `a (m + 1) = acc 0 m`, the
number of words with `m + 1` letters accepted from the start state (`a_succ`).

Counting. `acc s (m + 1) = Sum_g acc (tau s g) m` (`acc_succ`). The vectors `acc · k` for small `k`
are the table `VT` (`acc_vt`); they are annihilated by the polynomial with coefficients `pc`
(`chk_ann`), so `Sum_k pc k * acc s (m + k) = 0` for every `m` (`ann`). For the start state this is
the recurrence with Barker's denominator, which gives the generating function; the closed form
satisfies the same recurrence and agrees on the initial terms.
-/

namespace OMA.Helpers

open OMA.S_oeis_a221788 Finset

/-! ### Moves, rows and their codes -/

/-- A row of the scan: the move of each of its 3 cells, as an index into `offS`, `offT`. -/
abbrev Row := Fin 3 → Fin 4

/-- A row of an occupancy array, with entries at most 4. -/
abbrev Lt := Fin 3 → Fin 5

/-- Offsets of the moves along the scan (from one row of the scan to the next). -/
def offS : Fin 4 → ℤ := ![1, -1, 1, -1]

/-- Offsets of the moves inside a row of the scan. -/
def offT : Fin 4 → ℤ := ![0, 0, -1, 1]

/-- The offset (row offset, column offset) of a move, as in the statement. -/
def mvp (k : Fin 4) : ℤ × ℤ := (offT k, offS k)

theorem offS_cases : ∀ k : Fin 4, offS k = -1 ∨ offS k = 0 ∨ offS k = 1 := by decide

/-- The index of a move, from its offset. -/
def mcode (p : ℤ × ℤ) : Fin 4 :=
  if p = (0, 1) then 0 else if p = (0, -1) then 1 else if p = (-1, 1) then 2 else 3

theorem mvp_mcode : ∀ p ∈ Moves, mvp (mcode p) = p := by decide

theorem mvp_mem : ∀ k : Fin 4, mvp k ∈ Moves := by decide

/-- The index of a cell along the scan. -/
def cS {n : ℕ} (c : Cell n) : Fin n := c.2

/-- The position of a cell inside its row of the scan. -/
def cT {n : ℕ} (c : Cell n) : Fin 3 := c.1

/-- The cell with scan index `s` and position `t`. -/
def mk {n : ℕ} (s : Fin n) (t : Fin 3) : Cell n := (t, s)

theorem cell_eq {n : ℕ} {c d : Cell n} :
    c = d ↔ (cS c : ℤ) = cS d ∧ (cT c : ℤ) = cT d := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨a, b⟩ := c
    obtain ⟨a', b'⟩ := d
    simp only [cS, cT] at h1 h2
    simp only [Prod.mk.injEq, Fin.ext_iff]
    omega

theorem mvp_cells {n : ℕ} (c d : Cell n) :
    (dr c d, dc c d) = ((cT d : ℤ) - cT c, (cS d : ℤ) - cS c) := rfl

theorem sum_cell {n : ℕ} (f : Cell n → ℕ) :
    ∑ c, f c = ∑ s : Fin n, ∑ t : Fin 3, f (mk s t) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- The code of a row. -/
def rc (r : Row) : ℕ := (r 0).val + 4 * (r 1).val + 16 * (r 2).val

/-- The row with code `c`. -/
def rowOf (c : ℕ) : Row := fun j => ⟨c / 4 ^ j.val % 4, Nat.mod_lt _ (by norm_num)⟩

theorem rowOf_rc : ∀ r : Row, rowOf (rc r) = r := by
  decide +kernel

theorem rc_lt (r : Row) : rc r < 64 := by
  have := (r 0).isLt
  have := (r 1).isLt
  have := (r 2).isLt
  unfold rc
  omega

theorem rc_rowOf : ∀ c < 64, rc (rowOf c) = c := by
  decide +kernel

/-- The code of a row of an occupancy array. -/
def lc (b : Lt) : ℕ := (b 0).val + 5 * (b 1).val + 25 * (b 2).val

/-- The row of an occupancy array with code `g`. -/
def ltOf (g : ℕ) : Lt := fun j => ⟨g / 5 ^ j.val % 5, Nat.mod_lt _ (by norm_num)⟩

theorem ltOf_lc : ∀ b : Lt, ltOf (lc b) = b := by
  decide +kernel

theorem lc_lt (b : Lt) : lc b < 125 := by
  have := (b 0).isLt
  have := (b 1).isLt
  have := (b 2).isLt
  unfold lc
  omega

theorem lc_ltOf : ∀ g < 125, lc (ltOf g) = g := by
  decide +kernel

theorem lc_inj {b b' : Lt} (h : lc b = lc b') : b = b' := by
  rw [← ltOf_lc b, ← ltOf_lc b', h]

/-! ### Rows: arrivals and local conditions -/

/-- `arr δ r t`: the number of cells of the row `r`, lying `δ` steps after a target row along
the scan, whose element ends in the cell `t` of the target row. -/
def arr (δ : ℤ) (r : Row) (t : Fin 3) : ℕ :=
  ∑ t' : Fin 3, if δ + offS (r t') = 0 ∧ (t' : ℤ) + offT (r t') = t then 1 else 0

/-- Every move of the row stays inside the row's span across the scan. -/
def colOK (r : Row) : Prop := ∀ t : Fin 3, 0 ≤ (t : ℤ) + offT (r t) ∧ (t : ℤ) + offT (r t) < 3

/-- No move of the row goes to the previous row of the scan. -/
def noUp (r : Row) : Prop := ∀ t : Fin 3, offS (r t) ≠ -1

/-- No move of the row goes to the next row of the scan. -/
def noDn (r : Row) : Prop := ∀ t : Fin 3, offS (r t) ≠ 1

instance : DecidablePred colOK := fun r => by unfold colOK; infer_instance
instance : DecidablePred noUp := fun r => by unfold noUp; infer_instance
instance : DecidablePred noDn := fun r => by unfold noDn; infer_instance

/-- Two consecutive moves, `k1` into a cell and `k2` out of it, form a 2-loop (`k2` undoes `k1`) or
a left turn (positive cross product, as `LeftTurn`). -/
def bad (k1 k2 : Fin 4) : Prop :=
  ((mvp k2).1 = -(mvp k1).1 ∧ (mvp k2).2 = -(mvp k1).2) ∨
    0 < (mvp k1).1 * (mvp k2).2 - (mvp k1).2 * (mvp k2).1

instance : DecidableRel bad := fun a b => by unfold bad; infer_instance

/-- No bad pair of moves inside the row. -/
def rowTurn (r : Row) : Prop :=
  ∀ t t' : Fin 3, offS (r t) = 0 → (t : ℤ) + offT (r t) = t' → ¬ bad (r t) (r t')

instance : DecidablePred rowTurn := fun r => by unfold rowTurn; infer_instance

/-- No bad pair of moves between the row `r` and the next row `s` of the scan. -/
def compat (r s : Row) : Prop :=
  (∀ t t' : Fin 3, offS (r t) = 1 → (t : ℤ) + offT (r t) = t' → ¬ bad (r t) (s t')) ∧
    (∀ t t' : Fin 3, offS (s t) = -1 → (t : ℤ) + offT (s t) = t' → ¬ bad (s t) (r t'))

instance : DecidableRel compat := fun r s => by unfold compat; infer_instance

/-- The row data, packed: for the row with code `c`, bits `31 c ..` hold the arrivals inside the
row, from the row into the next row and from the row into the previous row (three vectors of
base-8 digits), followed by the flags `colOK`, `noUp`, `noDn`, `rowTurn`. -/
def INFO : ℕ :=
  1329328940072817466635681229828864218868547909878381432029534838513391365246714727599912353365580686099391521767816633261738966813712246936805627131928071887094842831327674965267822656305573900842739746788575835286093105898310537414903384231347327332648438470455715354823239847889475293523493565045298102418862877467529585570577432947085199317576419708252384971647805462117512411232460366223645241932736449516829895068566883285077040827623172163868689874702677380032749513440930502616119496523005901444701162783282729291152292889069715278043735813619618343006786333353891896125751309978198027047424

/-- The packed data of the row with code `c`. -/
def info (c : ℕ) : ℕ := INFO / 2 ^ (31 * c) % 2 ^ 31

def vhz (c : ℕ) : ℕ := info c % 512
def vdn (c : ℕ) : ℕ := info c / 2 ^ 9 % 512
def vup (c : ℕ) : ℕ := info c / 2 ^ 18 % 512
def flag (c k : ℕ) : ℕ := info c / 2 ^ (27 + k) % 2

/-- The base-8 digit `j` of `v`. -/
def dig (v j : ℕ) : ℕ := v / 8 ^ j % 8

theorem info_ok : ∀ r : Row,
    (∀ t : Fin 3, arr 0 r t = dig (vhz (rc r)) t ∧ arr (-1) r t = dig (vdn (rc r)) t ∧
      arr 1 r t = dig (vup (rc r)) t) ∧
    (colOK r ↔ flag (rc r) 0 = 1) ∧ (noUp r ↔ flag (rc r) 1 = 1) ∧
    (noDn r ↔ flag (rc r) 2 = 1) ∧
    (rowTurn r ↔ flag (rc r) 3 = 1) := by
  decide +kernel

theorem arr0_eq (r : Row) (t : Fin 3) : arr 0 r t = dig (vhz (rc r)) t := ((info_ok r).1 t).1
theorem arrm_eq (r : Row) (t : Fin 3) : arr (-1) r t = dig (vdn (rc r)) t := ((info_ok r).1 t).2.1
theorem arrp_eq (r : Row) (t : Fin 3) : arr 1 r t = dig (vup (rc r)) t := ((info_ok r).1 t).2.2

theorem arr_bnd : ∀ r : Row, ∀ t : Fin 3, arr 0 r t ≤ 0 ∧ arr (-1) r t ≤ 2 ∧
    arr 1 r t ≤ 2 := by
  decide +kernel

/-- `compat` on codes: bit `64 c + x`. -/
def COMPATN : ℕ :=
  901822268963585738384115418625283104195657288462921178437200375062251523525070656208999106824592731414757327468009938109651618940099973010371255553199970634897439144502562411810585799810932267286138955109000769122132724192889399959817542581905368262613471693130358842223170548799769248974017834050412994203753596436041276061254722012087791624807993416924767217379846415575900051678648489028824114532284522605105239347184728698758563038879664533823249329765770484336172450904667376809235446348262976642921675662801526597794018200778179645019114282891414089425381699988555318788994882513657676928054981610584037399712605609291430536613009273113046936362439453247631531711637576481036767724106569599640200477668156814564518034811275651769514308840837728230094347205961834804383371851590871381151068088283735304186400163593952796532605506092567723159316939347147007352872779195220685172808304543882977757033236180182812430695163584279788194460938278916909184937079870389195808198097501492267634518869931596086823836984020682948380386706905780550686451968490446166382464499916153653920000585919188434159897442523562876099141369071812236000807844865278452720663046304540914734209283786785987867475781283523324666164035171114432961357807617

def compatF (c x : ℕ) : ℕ := COMPATN / 2 ^ (64 * c + x) % 2

theorem compat_ok : ∀ r s : Row, compat r s ↔ compatF (rc r) (rc s) = 1 := by
  decide +kernel

/-! ### Edge codes and the letter of a row -/

/-- The code standing for a missing neighbouring row. -/
def EB : ℕ := 524288

/-- The edge code between a row `c` and the next row `x`: the arrivals from `c` into `x` and
from `x` into `c`, plus 262144 when the two rows are not `compat`. -/
def ecF (c x : ℕ) : ℕ := vdn c + 512 * vup x + 262144 * (1 - compatF c x)

theorem vdn_lt (c : ℕ) : vdn c < 512 := Nat.mod_lt _ (by norm_num)
theorem vup_lt (c : ℕ) : vup c < 512 := Nat.mod_lt _ (by norm_num)
theorem compatF_le (c x : ℕ) : compatF c x ≤ 1 :=
  Nat.lt_succ_iff.mp (Nat.mod_lt _ (by norm_num))

theorem ecF_lt (c x : ℕ) : ecF c x < EB := by
  have := vdn_lt c
  have := vup_lt x
  have := compatF_le c x
  unfold ecF EB
  omega

theorem ecF_ne (c x : ℕ) : ecF c x ≠ EB := (ecF_lt c x).ne

theorem ecF_lo (c x : ℕ) : ecF c x % 512 = vdn c := by
  have := vdn_lt c
  have := vup_lt x
  have := compatF_le c x
  unfold ecF
  omega

theorem ecF_hi (c x : ℕ) : ecF c x / 512 % 512 = vup x := by
  have := vdn_lt c
  have := vup_lt x
  have := compatF_le c x
  unfold ecF
  omega

theorem ecF_cb (c x : ℕ) : ecF c x / 262144 % 2 = 1 - compatF c x := by
  have := vdn_lt c
  have := vup_lt x
  have := compatF_le c x
  unfold ecF
  omega

/-- The occupancy of the cell `j` of the row `c`, given the edge codes `u` with the previous row
and `d` with the next row. -/
def LF (c u d j : ℕ) : ℕ :=
  dig (vhz c) j + (if u = EB then 0 else dig (u % 512) j) +
    (if d = EB then 0 else dig (d / 512 % 512) j)

/-- The local conditions of a row. -/
def okC (c u d : ℕ) : Prop :=
  flag c 0 = 1 ∧ (u = EB → flag c 1 = 1) ∧ (d = EB → flag c 2 = 1) ∧ flag c 3 = 1 ∧ (u ≠ EB → u / 262144 % 2 = 0) ∧
    (d ≠ EB → d / 262144 % 2 = 0) ∧
    LF c u d 0 ≤ 4 ∧ LF c u d 1 ≤ 4 ∧ LF c u d 2 ≤ 4

instance (c u d : ℕ) : Decidable (okC c u d) := by
  unfold okC
  infer_instance

/-- The letter (code of the occupancy row) of a row, or 125 when a local condition fails. -/
def gF (c u d : ℕ) : ℕ := if okC c u d then LF c u d 0 + 5 * LF c u d 1 + 25 * LF c u d 2 else 125

theorem gF_ok {c u d : ℕ} (h : gF c u d ≠ 125) : okC c u d := by
  unfold gF at h
  split_ifs at h with h1
  · exact h1
  · exact absurd rfl h

theorem gF_lt (c u d : ℕ) (h : gF c u d ≠ 125) : gF c u d < 125 := by
  have hok := gF_ok h
  unfold gF
  rw [if_pos hok]
  obtain ⟨-, -, -, -, -, -, hb0, hb1, hb2⟩ := hok
  omega

theorem LF_le {c u d : ℕ} (h : okC c u d) (t : Fin 3) : LF c u d t ≤ 4 := by
  obtain ⟨-, -, -, -, -, -, hb0, hb1, hb2⟩ := h
  fin_cases t <;> assumption

theorem dig_gF {c u d : ℕ} (h : okC c u d) (t : Fin 3) :
    gF c u d / 5 ^ t.val % 5 = LF c u d t := by
  have hb := LF_le h
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  unfold gF
  rw [if_pos h]
  fin_cases t <;> simp at * <;> omega

/-! ### Arrays of moves -/

/-- The edge code of row `i` with the previous row (`EB` for the first row). -/
def upc {n : ℕ} (D : Fin n → Row) (i : Fin n) : ℕ :=
  if h : i.val = 0 then EB else ecF (rc (D ⟨i.val - 1, by omega⟩)) (rc (D i))

/-- The edge code of row `i` with the next row (`EB` for the last row). -/
def dnc {n : ℕ} (D : Fin n → Row) (i : Fin n) : ℕ :=
  if h : i.val + 1 < n then ecF (rc (D i)) (rc (D ⟨i.val + 1, h⟩)) else EB

/-- The letter of row `i`. -/
def gD {n : ℕ} (D : Fin n → Row) (i : Fin n) : ℕ := gF (rc (D i)) (upc D i) (dnc D i)

/-- All local conditions hold. -/
def good {n : ℕ} (D : Fin n → Row) : Prop := ∀ i, gD D i ≠ 125

/-- The occupancy array of an array of moves. -/
def occD {n : ℕ} (D : Fin n → Row) (x : Cell n) : ℕ :=
  (univ.filter (fun c : Cell n => (cS c : ℤ) + offS (D (cS c) (cT c)) = cS x ∧
    (cT c : ℤ) + offT (D (cS c) (cT c)) = cT x)).card

theorem arr_split (δ : ℤ) (r : Row) (t : Fin 3) :
    arr δ r t = (if δ = 0 then arr 0 r t else 0) + (if δ = -1 then arr (-1) r t else 0) +
      (if δ = 1 then arr 1 r t else 0) := by
  by_cases h0 : δ = 0
  · subst h0
    simp
  by_cases h1 : δ = -1
  · subst h1
    simp
  by_cases h2 : δ = 1
  · subst h2
    simp
  rw [if_neg h0, if_neg h1, if_neg h2]
  unfold arr
  apply Finset.sum_eq_zero
  intro t' _
  rw [if_neg]
  rintro ⟨h, -⟩
  rcases offS_cases (r t') with e | e | e <;> rw [e] at h <;> omega

theorem sum_d0 {n : ℕ} (i : Fin n) (f : Fin n → ℕ) :
    ∑ x : Fin n, (if (x : ℤ) - i = 0 then f x else 0) = f i := by
  rw [Fintype.sum_eq_single i]
  · simp
  · intro x hx
    rw [if_neg]
    intro h
    exact hx (Fin.ext (by omega))

theorem sum_dm1 {n : ℕ} (i : Fin n) (f : Fin n → ℕ) :
    ∑ x : Fin n, (if (x : ℤ) - i = -1 then f x else 0) =
      if h : i.val = 0 then 0 else f ⟨i.val - 1, by omega⟩ := by
  split_ifs with h0
  · apply Finset.sum_eq_zero
    intro x _
    rw [if_neg]
    omega
  · rw [Fintype.sum_eq_single ⟨i.val - 1, by omega⟩]
    · rw [if_pos]
      simp only
      omega
    · intro x hx
      rw [if_neg]
      intro h
      exact hx (Fin.ext (by simp only; omega))

theorem sum_dp1 {n : ℕ} (i : Fin n) (f : Fin n → ℕ) :
    ∑ x : Fin n, (if (x : ℤ) - i = 1 then f x else 0) =
      if h : i.val + 1 < n then f ⟨i.val + 1, h⟩ else 0 := by
  split_ifs with h1
  · rw [Fintype.sum_eq_single ⟨i.val + 1, h1⟩]
    · rw [if_pos]
      simp only [Nat.cast_add, Nat.cast_one]
      ring
    · intro x hx
      rw [if_neg]
      intro h
      exact hx (Fin.ext (by simp only; omega))
  · apply Finset.sum_eq_zero
    intro x _
    rw [if_neg]
    have := x.isLt
    omega

theorem occD_arr {n : ℕ} (D : Fin n → Row) (s : Fin n) (t : Fin 3) :
    occD D (mk s t) = arr 0 (D s) t +
      (if h : s.val = 0 then 0 else arr (-1) (D ⟨s.val - 1, by omega⟩) t) +
      (if h : s.val + 1 < n then arr 1 (D ⟨s.val + 1, h⟩) t else 0) := by
  unfold occD
  rw [Finset.card_filter, sum_cell]
  have inner : ∀ s' : Fin n, (∑ t' : Fin 3,
      if (cS (mk s' t') : ℤ) + offS (D (cS (mk s' t')) (cT (mk s' t'))) = cS (mk s t) ∧
        (cT (mk s' t') : ℤ) + offT (D (cS (mk s' t')) (cT (mk s' t'))) = cT (mk s t)
      then 1 else 0) = arr ((s' : ℤ) - s) (D s') t := by
    intro s'
    unfold arr
    apply Finset.sum_congr rfl
    intro t' _
    apply if_congr _ rfl rfl
    show ((s' : ℤ) + offS (D s' t') = s ∧ (t' : ℤ) + offT (D s' t') = t) ↔ _
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
  rw [Finset.sum_congr rfl (fun (s' : Fin n) _ => inner s')]
  rw [Finset.sum_congr rfl (fun (s' : Fin n) _ => arr_split ((s' : ℤ) - s) (D s') t)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_d0, sum_dm1, sum_dp1]

theorem occD_eq {n : ℕ} (D : Fin n → Row) (s : Fin n) (t : Fin 3) :
    occD D (mk s t) = LF (rc (D s)) (upc D s) (dnc D s) t := by
  rw [occD_arr]
  unfold LF upc dnc
  by_cases h0 : s.val = 0 <;> by_cases h1 : s.val + 1 < n <;>
    simp only [h1, ↓reduceDIte, not_false_eq_true] <;>
    simp only [h0, ↓reduceDIte, ↓reduceIte, ecF_ne, ecF_lo, ecF_hi, arr0_eq, arrm_eq,
      arrp_eq, add_zero, eq_self_iff_true, if_true, if_false, not_false_eq_true]

/-! ### From maps to arrays of moves and back -/

/-- The moves of a map `m`, scan row by scan row. -/
def dirOf {n : ℕ} (m : Cell n → Cell n) : Fin n → Row :=
  fun s t => mcode (dr (mk s t) (m (mk s t)), dc (mk s t) (m (mk s t)))

theorem mvp_dirOf {n : ℕ} {m : Cell n → Cell n} (hm : ∀ c, (dr c (m c), dc c (m c)) ∈ Moves)
    (c : Cell n) : mvp (dirOf m (cS c) (cT c)) = (dr c (m c), dc c (m c)) :=
  mvp_mcode _ (hm c)

theorem ofs_dirOf {n : ℕ} {m : Cell n → Cell n} (hm : ∀ c, (dr c (m c), dc c (m c)) ∈ Moves)
    (c : Cell n) : (cS c : ℤ) + offS (dirOf m (cS c) (cT c)) = cS (m c) ∧
      (cT c : ℤ) + offT (dirOf m (cS c) (cT c)) = cT (m c) := by
  have h := mvp_dirOf hm c
  rw [mvp_cells] at h
  simp only [mvp, Prod.mk.injEq] at h
  omega

theorem occ_dirOf {n : ℕ} {m : Cell n → Cell n} (hm : ∀ c, (dr c (m c), dc c (m c)) ∈ Moves) :
    occ m = occD (dirOf m) := by
  funext x
  unfold occ occD
  congr 1
  apply Finset.filter_congr
  intro c _
  obtain ⟨h1, h2⟩ := ofs_dirOf hm c
  rw [h1, h2]
  exact cell_eq

/-- The map of an array of moves (cells whose move leaves the array stay put). -/
def mapD {n : ℕ} (D : Fin n → Row) (c : Cell n) : Cell n :=
  if h : 0 ≤ (cS c : ℤ) + offS (D (cS c) (cT c)) ∧ (cS c : ℤ) + offS (D (cS c) (cT c)) < n ∧
      0 ≤ (cT c : ℤ) + offT (D (cS c) (cT c)) ∧ (cT c : ℤ) + offT (D (cS c) (cT c)) < 3 then
    mk ⟨((cS c : ℤ) + offS (D (cS c) (cT c))).toNat, by omega⟩
      ⟨((cT c : ℤ) + offT (D (cS c) (cT c))).toNat, by omega⟩
  else c

theorem upc_eq_EB {n : ℕ} (D : Fin n → Row) (s : Fin n) : upc D s = EB ↔ s.val = 0 := by
  unfold upc
  split_ifs with h
  · simp [h]
  · simp [h, ecF_ne]

theorem dnc_eq_EB {n : ℕ} (D : Fin n → Row) (s : Fin n) : dnc D s = EB ↔ ¬ s.val + 1 < n := by
  unfold dnc
  split_ifs with h
  · simp [h, ecF_ne]
  · simp [h]

theorem inb {n : ℕ} {D : Fin n → Row} (hg : good D) (s : Fin n) (t : Fin 3) :
    0 ≤ (s : ℤ) + offS (D s t) ∧ (s : ℤ) + offS (D s t) < n ∧ 0 ≤ (t : ℤ) + offT (D s t) ∧
      (t : ℤ) + offT (D s t) < 3 := by
  have hok := gF_ok (hg s)
  obtain ⟨f0, f1, f2, -⟩ := hok
  have hcol := ((info_ok (D s)).2.1.mpr f0) t
  have hs := s.isLt
  refine ⟨?_, ?_, hcol.1, hcol.2⟩
  · rcases offS_cases (D s t) with e | e | e
    · by_contra hcon
      have hs0 : s.val = 0 := by omega
      exact ((info_ok (D s)).2.2.1.mpr (f1 ((upc_eq_EB D s).mpr hs0))) t e
    · omega
    · omega
  · rcases offS_cases (D s t) with e | e | e
    · omega
    · omega
    · by_contra hcon
      have hs1 : ¬ s.val + 1 < n := by omega
      exact ((info_ok (D s)).2.2.2.1.mpr (f2 ((dnc_eq_EB D s).mpr hs1))) t e

theorem mapD_ofs {n : ℕ} {D : Fin n → Row} (hg : good D) (c : Cell n) :
    (cS (mapD D c) : ℤ) = (cS c : ℤ) + offS (D (cS c) (cT c)) ∧
      (cT (mapD D c) : ℤ) = (cT c : ℤ) + offT (D (cS c) (cT c)) := by
  have h := inb hg (cS c) (cT c)
  unfold mapD
  rw [dif_pos h]
  simp only [cS, cT, mk] at h ⊢
  omega

theorem mvp_mapD {n : ℕ} {D : Fin n → Row} (hg : good D) (c : Cell n) :
    (dr c (mapD D c), dc c (mapD D c)) = mvp (D (cS c) (cT c)) := by
  obtain ⟨h1, h2⟩ := mapD_ofs hg c
  rw [mvp_cells]
  simp only [mvp]
  rw [h1, h2]
  simp

theorem occ_mapD {n : ℕ} {D : Fin n → Row} (hg : good D) : occ (mapD D) = occD D := by
  funext x
  unfold occ occD
  congr 1
  apply Finset.filter_congr
  intro c _
  obtain ⟨h1, h2⟩ := mapD_ofs hg c
  rw [cell_eq, h1, h2]


theorem occD_le {n : ℕ} (D : Fin n → Row) (s : Fin n) (t : Fin 3) :
    occD D (mk s t) ≤ 4 := by
  rw [occD_arr]
  have b0 := (arr_bnd (D s) t).1
  have e1 : (if h : s.val = 0 then 0 else arr (-1) (D ⟨s.val - 1, by omega⟩) t) ≤ 2 := by
    split_ifs
    · omega
    · exact (arr_bnd _ t).2.1
  have e2 : (if h : s.val + 1 < n then arr 1 (D ⟨s.val + 1, h⟩) t else 0) ≤ 2 := by
    split_ifs
    · exact (arr_bnd _ t).2.2
    · omega
  omega

theorem m_eq_of {n : ℕ} {m : Cell n → Cell n} (hm : ∀ c, (dr c (m c), dc c (m c)) ∈ Moves)
    (s : Fin n) (t : Fin 3) (s' : Fin n) (t' : Fin 3)
    (h1 : (s : ℤ) + offS (dirOf m s t) = s') (h2 : (t : ℤ) + offT (dirOf m s t) = t') :
    m (mk s t) = mk s' t' := by
  obtain ⟨e1, e2⟩ := ofs_dirOf hm (mk s t)
  rw [cell_eq]
  exact ⟨by rw [← e1]; exact h1, by rw [← e2]; exact h2⟩

theorem nobad_of {n : ℕ} {m : Cell n → Cell n}
    (hT : ∀ c, ¬ bad (dirOf m (cS c) (cT c)) (dirOf m (cS (m c)) (cT (m c))))
    {s : Fin n} {t : Fin 3} {s' : Fin n} {t' : Fin 3} (e : m (mk s t) = mk s' t') :
    ¬ bad (dirOf m s t) (dirOf m s' t') := by
  have := hT (mk s t)
  rw [e] at this
  exact this

theorem nobad_dirOf {n : ℕ} {m : Cell n → Cell n} (hm : Valid m) (c : Cell n) :
    ¬ bad (dirOf m (cS c) (cT c)) (dirOf m (cS (m c)) (cT (m c))) := by
  unfold bad
  rw [mvp_dirOf hm.1 c, mvp_dirOf hm.1 (m c)]
  rintro (⟨h1, h2⟩ | h3)
  · apply hm.2.1 c
    simp only [dr, dc] at h1 h2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · exact hm.2.2 c h3

theorem gF_ne_of_ok {c u d : ℕ} (h : okC c u d) : gF c u d ≠ 125 := by
  unfold gF
  rw [if_pos h]
  obtain ⟨-, -, -, -, -, -, hb0, hb1, hb2⟩ := h
  omega

theorem okC_dirOf {n : ℕ} {m : Cell n → Cell n} (hm : ∀ c, (dr c (m c), dc c (m c)) ∈ Moves)
    (hLF : ∀ (s : Fin n) (t : Fin 3), LF (rc (dirOf m s)) (upc (dirOf m) s) (dnc (dirOf m) s) t ≤ 4)
    (hT : ∀ c, ¬ bad (dirOf m (cS c) (cT c)) (dirOf m (cS (m c)) (cT (m c))))
    (s : Fin n) : okC (rc (dirOf m s)) (upc (dirOf m) s) (dnc (dirOf m) s) := by
  have hof : ∀ t : Fin 3, (s : ℤ) + offS (dirOf m s t) = cS (m (mk s t)) ∧
      (t : ℤ) + offT (dirOf m s t) = cT (m (mk s t)) := fun t => ofs_dirOf hm (mk s t)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hLF s 0, hLF s 1, hLF s 2⟩
  · apply (info_ok (dirOf m s)).2.1.mp
    intro t
    have h1 := (hof t).2
    have := (cT (m (mk s t))).isLt
    omega
  · intro hu
    have hs0 := (upc_eq_EB _ s).mp hu
    apply (info_ok (dirOf m s)).2.2.1.mp
    intro t ht
    have h1 := (hof t).1
    omega
  · intro hd
    have hs1 := (dnc_eq_EB _ s).mp hd
    apply (info_ok (dirOf m s)).2.2.2.1.mp
    intro t ht
    have h1 := (hof t).1
    have := (cS (m (mk s t))).isLt
    have := s.isLt
    omega
  · apply (info_ok (dirOf m s)).2.2.2.2.mp
    intro t t' h0 ht'
    exact nobad_of hT (m_eq_of hm s t s t' (by omega) ht')
  · intro hu
    have hs0 : ¬ s.val = 0 := fun h => hu ((upc_eq_EB _ s).mpr h)
    have hcmp : compat (dirOf m ⟨s.val - 1, by omega⟩) (dirOf m s) := by
      constructor
      · intro t t' h1 ht'
        exact nobad_of hT (m_eq_of hm _ t s t' (by simp only; omega) ht')
      · intro t t' h1 ht'
        exact nobad_of hT (m_eq_of hm s t _ t' (by simp only; omega) ht')
    unfold upc
    rw [dif_neg hs0, ecF_cb, (compat_ok _ _).mp hcmp]
  · intro hd
    have hs1 : s.val + 1 < n := by
      by_contra h
      exact hd ((dnc_eq_EB _ s).mpr h)
    have hcmp : compat (dirOf m s) (dirOf m ⟨s.val + 1, hs1⟩) := by
      constructor
      · intro t t' h1 ht'
        exact nobad_of hT (m_eq_of hm s t _ t' (by simp only; omega) ht')
      · intro t t' h1 ht'
        exact nobad_of hT (m_eq_of hm _ t s t' (by simp only; omega) ht')
    unfold dnc
    rw [dif_pos hs1, ecF_cb, (compat_ok _ _).mp hcmp]

theorem good_dirOf {n : ℕ} {m : Cell n → Cell n} (hm : Valid m) : good (dirOf m) := by
  intro s
  apply gF_ne_of_ok
  apply okC_dirOf hm.1 _ (nobad_dirOf hm) s
  intro s' t
  rw [← occD_eq]
  exact occD_le _ s' t

theorem nobad_mapD {n : ℕ} {D : Fin n → Row} (hg : good D) (c : Cell n) :
    ¬ bad (D (cS c) (cT c)) (D (cS (mapD D c)) (cT (mapD D c))) := by
  obtain ⟨h1, h2⟩ := mapD_ofs hg c
  have hok := gF_ok (hg (cS c))
  obtain ⟨-, -, -, f3, fu, fd, -⟩ := hok
  have hlt := (cS (mapD D c)).isLt
  rcases offS_cases (D (cS c) (cT c)) with e | e | e
  · have hs0 : ¬ (cS c).val = 0 := by omega
    have hb := fu (fun h => hs0 ((upc_eq_EB _ _).mp h))
    unfold upc at hb
    rw [dif_neg hs0, ecF_cb] at hb
    have hc := compatF_le (rc (D ⟨(cS c).val - 1, by omega⟩)) (rc (D (cS c)))
    have hcmp := ((compat_ok (D ⟨(cS c).val - 1, by omega⟩) (D (cS c))).mpr (by omega)).2
      (cT c) (cT (mapD D c)) e (by omega)
    have hrow : cS (mapD D c) = ⟨(cS c).val - 1, by omega⟩ := Fin.ext (by simp only; omega)
    rw [hrow]
    exact hcmp
  · have hrow : cS (mapD D c) = cS c := Fin.ext (by omega)
    have := ((info_ok (D (cS c))).2.2.2.2.mpr f3) (cT c) (cT (mapD D c)) e (by omega)
    rw [hrow]
    exact this
  · have hs1 : (cS c).val + 1 < n := by omega
    have hb := fd (fun h => (dnc_eq_EB _ _).mp h hs1)
    unfold dnc at hb
    rw [dif_pos hs1, ecF_cb] at hb
    have hc := compatF_le (rc (D (cS c))) (rc (D ⟨(cS c).val + 1, hs1⟩))
    have hcmp := ((compat_ok (D (cS c)) (D ⟨(cS c).val + 1, hs1⟩)).mpr (by omega)).1
      (cT c) (cT (mapD D c)) e (by omega)
    have hrow : cS (mapD D c) = ⟨(cS c).val + 1, hs1⟩ := Fin.ext (by simp only; omega)
    rw [hrow]
    exact hcmp

theorem valid_mapD {n : ℕ} {D : Fin n → Row} (hg : good D) : Valid (mapD D) := by
  refine ⟨fun c => by rw [mvp_mapD hg c]; exact mvp_mem _, fun c hc => ?_, fun c hc => ?_⟩
  · apply nobad_mapD hg c
    left
    have e1 := mvp_mapD hg c
    have e2 := mvp_mapD hg (mapD D c)
    rw [hc] at e2
    rw [← e1, ← e2]
    simp only [dr, dc]
    constructor <;> ring
  · apply nobad_mapD hg c
    right
    have e1 := mvp_mapD hg c
    have e2 := mvp_mapD hg (mapD D c)
    rw [← e1, ← e2]
    exact hc

/-- An occupancy array from its rows. -/
def psi {n : ℕ} (w : Fin n → Lt) (x : Cell n) : ℕ := (w (cS x) (cT x)).val

theorem psi_inj {n : ℕ} : Function.Injective (psi (n := n)) := by
  intro w w' h
  funext s t
  apply Fin.ext
  have := congrFun h (mk s t)
  exact this

theorem psi_gD {n : ℕ} {D : Fin n → Row} (hg : good D) :
    psi (fun s => ltOf (gD D s)) = occD D := by
  funext x
  show (ltOf (gD D (cS x)) (cT x)).val = occD D (mk (cS x) (cT x))
  rw [occD_eq]
  exact dig_gF (gF_ok (hg (cS x))) (cT x)

theorem img_eq (n : ℕ) [DecidableEq (Cell n → ℕ)]
    [DecidablePred (fun m : Cell n → Cell n => Valid m)]
    [DecidablePred (fun w : Fin n → Lt => ∃ D, good D ∧ ∀ s, gD D s = lc (w s))] :
    (univ.filter (fun m : Cell n → Cell n => Valid m)).image occ =
      (univ.filter (fun w : Fin n → Lt => ∃ D, good D ∧ ∀ s, gD D s = lc (w s))).image psi := by
  ext x
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨m, hm, rfl⟩
    have hg := good_dirOf hm
    refine ⟨fun s => ltOf (gD (dirOf m) s), ⟨dirOf m, hg, fun s => ?_⟩, ?_⟩
    · exact (lc_ltOf _ (gF_lt _ _ _ (hg s))).symm
    · rw [occ_dirOf hm.1]
      exact psi_gD hg
  · rintro ⟨w, ⟨D, hg, hw⟩, rfl⟩
    refine ⟨mapD D, valid_mapD hg, ?_⟩
    rw [occ_mapD hg, ← psi_gD hg]
    congr 1
    funext s
    rw [hw s, ltOf_lc]

/-! ### The automaton -/

theorem snoc_lt {m : ℕ} (A : Fin (m + 1) → Row) (x : Row) (k : ℕ) (hk : k < m + 1) :
    (Fin.snoc A x : Fin (m + 2) → Row) ⟨k, by omega⟩ = A ⟨k, hk⟩ :=
  Fin.snoc_castSucc (α := fun _ => Row) (i := ⟨k, hk⟩) (p := A) (x := x)

theorem snoc_at_last {m : ℕ} (A : Fin (m + 1) → Row) (x : Row) :
    (Fin.snoc A x : Fin (m + 2) → Row) ⟨m + 1, by omega⟩ = x :=
  Fin.snoc_last (α := fun _ => Row) (p := A) (x := x)

theorem upc_snoc_cast {m : ℕ} (A : Fin (m + 1) → Row) (x : Row) (i : Fin (m + 1)) :
    upc (Fin.snoc A x : Fin (m + 2) → Row) i.castSucc = upc A i := by
  have hi := i.isLt
  unfold upc
  simp only [Fin.val_castSucc]
  split_ifs with h
  · rfl
  · rw [snoc_lt A x _ (by omega), Fin.snoc_castSucc]

theorem upc_snoc_last {m : ℕ} (A : Fin (m + 1) → Row) (x : Row) :
    upc (Fin.snoc A x : Fin (m + 2) → Row) (Fin.last (m + 1)) =
      ecF (rc (A (Fin.last m))) (rc x) := by
  unfold upc
  rw [dif_neg (by simp), Fin.snoc_last]
  congr 2
  simp only [Fin.val_last, Nat.add_sub_cancel]
  exact snoc_lt A x m (by omega)

theorem dnc_snoc_cast {m : ℕ} (A : Fin (m + 1) → Row) (x : Row) (i : Fin m) :
    dnc (Fin.snoc A x : Fin (m + 2) → Row) i.castSucc.castSucc = dnc A i.castSucc := by
  have hi := i.isLt
  unfold dnc
  simp only [Fin.val_castSucc]
  rw [dif_pos (by omega), dif_pos (by omega), Fin.snoc_castSucc, snoc_lt A x _ (by omega)]

theorem dnc_snoc_last {m : ℕ} (A : Fin (m + 1) → Row) (x : Row) :
    dnc (Fin.snoc A x : Fin (m + 2) → Row) (Fin.last m).castSucc =
      ecF (rc (A (Fin.last m))) (rc x) := by
  unfold dnc
  simp only [Fin.val_castSucc, Fin.val_last]
  rw [dif_pos (by omega), Fin.snoc_castSucc, snoc_at_last]

theorem dnc_last {m : ℕ} (A : Fin (m + 1) → Row) : dnc A (Fin.last m) = EB := by
  unfold dnc
  rw [dif_neg (by simp)]

theorem upc_le {n : ℕ} (A : Fin n → Row) (i : Fin n) : upc A i ≤ EB := by
  unfold upc
  split_ifs
  · exact le_rfl
  · exact (ecF_lt _ _).le

theorem P_snoc {m : ℕ} (A : Fin (m + 1) → Row) (x : Row) :
    Fin.init (gD (Fin.snoc A x : Fin (m + 2) → Row)) =
      Fin.snoc (Fin.init (gD A))
        (gF (rc (A (Fin.last m))) (upc A (Fin.last m)) (ecF (rc (A (Fin.last m))) (rc x))) := by
  funext i
  cases i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    show gD (Fin.snoc A x : Fin (m + 2) → Row) (Fin.last m).castSucc = _
    unfold gD
    rw [upc_snoc_cast, dnc_snoc_last, Fin.snoc_castSucc]
  | cast i =>
    rw [Fin.snoc_castSucc]
    show gD (Fin.snoc A x : Fin (m + 2) → Row) i.castSucc.castSucc = gD A i.castSucc
    unfold gD
    rw [upc_snoc_cast, dnc_snoc_cast, Fin.snoc_castSucc]

/-- A tail: the code `c` of the last row and the edge code `u` with the row before it. -/
def tc (c u : ℕ) : ℕ := 524289 * c + u

theorem tc_div (c u : ℕ) (hu : u ≤ EB) : tc c u / 524289 = c := by
  unfold tc EB at *
  omega

theorem tc_mod (c u : ℕ) (hu : u ≤ EB) : tc c u % 524289 = u := by
  unfold tc EB at *
  omega

/-- The tail of an array with at least one row. -/
def tl {m : ℕ} (A : Fin (m + 1) → Row) : ℕ := tc (rc (A (Fin.last m))) (upc A (Fin.last m))

theorem tl_snoc {m : ℕ} (A : Fin (m + 1) → Row) (x : Row) :
    tl (Fin.snoc A x : Fin (m + 2) → Row) = tc (rc x) (ecF (rc (A (Fin.last m))) (rc x)) := by
  unfold tl
  rw [upc_snoc_last, Fin.snoc_last]

theorem tl_one (A : Fin 1 → Row) : tl A = tc (rc (A 0)) EB := by
  unfold tl upc
  rfl

/-- The tails of the 85 live states. -/
def TS : List (List ℕ) :=
  [[524288, 1048577, 1572866, 2097155, 2621444, 3145733, 3670022, 4194311, 4718600, 5242889, 5767178, 6291467, 6815756, 7340045, 7864334, 8388623, 8912912, 9437201, 9961490, 10485779, 11010068, 11534357, 12058646, 12582935, 13107224, 13631513, 14155802, 14680091, 15204380, 15728669, 16252958, 16777247, 17301536, 17825825, 18350114, 18874403, 19398692, 19922981, 20447270, 20971559, 21495848, 22020137, 22544426, 23068715, 23593004, 24117293, 24641582, 25165871, 25690160, 26214449, 26738738, 27263027, 27787316, 28311605, 28835894, 29360183, 29884472, 30408761, 30933050, 31457339, 31981628, 32505917, 33030206, 33554495],
   [10, 17, 66, 73, 4194322, 4194378, 16777258, 16777265, 20971570, 25165882, 25165889, 25165938, 25165945, 29360194, 29360250],
   [2101318, 27267190],
   [8421402, 8421409, 12615714],
   [17, 73, 16777265, 25165889, 25165945],
   [66, 73, 4194378, 25165938, 25165945, 29360250],
   [73, 25165945],
   [2101318, 8421402, 8421409, 12615714, 27267190],
   [8421409],
   [65, 4194377, 25165937, 29360249],
   [1577028, 2101317, 5771340, 26742900, 27267189, 30937212],
   [3678280, 28844152],
   [2, 9, 4194314, 16777250, 16777257, 20971562, 25165874, 25165881, 29360186],
   [6324238, 6324245, 8421394, 8421401, 12615706, 23101486, 23101493, 31490110, 31490117],
   [14745630, 14745637],
   [9, 16777257, 25165881],
   [6324245, 8421401, 23101493, 31490117],
   [14745637],
   [2101254, 18878502, 27267126],
   [10522646],
   [1577028, 2101317, 5771340, 6324238, 6324245, 8421394, 8421401, 12615706, 23101486, 23101493, 26742900, 27267189, 30937212, 31490110, 31490117],
   [3678280, 10522646, 28844152],
   [65, 72, 1048643, 1048650, 4194377, 5242955, 25165937, 25165944, 26214515, 26214522, 29360249, 30408827],
   [1577028, 2101317, 3149895, 5771340, 26742900, 27267189, 28315767, 30937212],
   [64, 1048642, 4194376, 5242954, 25165936, 26214514, 29360248, 30408826],
   [1577027, 2101316, 3149894, 5771339, 26742899, 27267188, 28315766, 30937211],
   [3678279, 28844151],
   [2, 9, 65, 4194314, 4194321, 4194377, 16777250, 16777257, 20971562, 20971569, 25165874, 25165881, 25165937, 29360186, 29360193, 29360249],
   [1576972, 1577028, 2101254, 5771284, 5771340, 18354220, 18878502, 22548532, 26742844, 26742900, 27267126, 30937156, 30937212],
   [9, 65, 4194321, 4194377, 16777257, 20971569, 25165881, 25165937, 29360193, 29360249],
   [1576972, 1577028, 5771284, 5771340, 18354220, 22548532, 26742844, 26742900, 30937156, 30937212],
   [6324238, 6324245, 8421394, 8421401, 12615706, 12615713, 23101486, 23101493, 31490110, 31490117],
   [6324245, 8421401, 12615713, 23101493, 31490117],
   [9998364, 10522646, 14192676],
   [9998364, 14192676],
   [1, 4194313, 16777249, 20971561, 25165873, 29360185],
   [1576964, 5771276, 18354212, 22548524, 26742836, 30937148],
   [6324237, 8421393, 12615705, 23101485, 31490109],
   [7901200, 9998356, 14192668, 24678448, 33067072],
   [14745629],
   [16322592],
   [1576972, 1577028, 2101317, 5771284, 5771340, 18354220, 22548532, 26742844, 26742900, 27267189, 30937156, 30937212],
   [8421401, 12615713],
   [1576964, 2101253, 5771276, 18354212, 18878501, 22548524, 26742836, 27267125, 30937148],
   [3678216, 20455464, 28844088],
   [7901200, 9998356, 10522645, 14192668, 24678448, 33067072],
   [12099608],
   [1577028, 2101317, 3149895, 5771340, 6324245, 8421401, 12615713, 23101493, 26742900, 27267189, 28315767, 30937212, 31490117],
   [3678280, 9998364, 14192676, 28844152],
   [9, 16, 65, 72, 1048587, 1048594, 1048643, 1048650, 4194321, 4194377, 5242899, 5242955, 16777257, 16777264, 17825835, 17825842, 20971569, 22020147, 25165881, 25165888, 25165937, 25165944, 26214459, 26214466, 26214515, 26214522, 29360193, 29360249, 30408771, 30408827],
   [2101317, 3149895, 27267189, 28315767],
   [2101317, 3149895, 8421401, 8421408, 9469979, 9469986, 12615713, 13664291, 27267189, 28315767],
   [1, 8, 1048579, 1048586, 4194313, 5242891, 16777249, 16777256, 17825827, 17825834, 20971561, 22020139, 25165873, 25165880, 26214451, 26214458, 29360185, 30408763],
   [6324237, 6324244, 7372815, 7372822, 8421393, 8421400, 9469971, 9469978, 12615705, 13664283, 23101485, 23101492, 24150063, 24150070, 31490109, 31490116, 32538687, 32538694],
   [14745629, 14745636, 15794207, 15794214],
   [2101253, 3149831, 18878501, 19927079, 27267125, 28315703],
   [10522645, 11571223],
   [8421401, 8421408, 9469979, 9469986, 12615713, 13664291],
   [1, 8, 64, 1048579, 1048586, 1048642, 4194313, 4194320, 4194376, 5242891, 5242898, 5242954, 16777249, 16777256, 17825827, 17825834, 20971561, 20971568, 22020139, 22020146, 25165873, 25165880, 25165936, 26214451, 26214458, 26214514, 29360185, 29360192, 29360248, 30408763, 30408770, 30408826],
   [1576971, 1577027, 2101253, 3149831, 5771283, 5771339, 18354219, 18878501, 19927079, 22548531, 26742843, 26742899, 27267125, 28315703, 30937155, 30937211],
   [6324237, 6324244, 7372815, 7372822, 8421393, 8421400, 9469971, 9469978, 12615705, 12615712, 13664283, 13664290, 23101485, 23101492, 24150063, 24150070, 31490109, 31490116, 32538687, 32538694],
   [9998363, 10522645, 11571223, 14192675],
   [0, 1048578, 4194312, 5242890, 16777248, 17825826, 20971560, 22020138, 25165872, 26214450, 29360184, 30408762],
   [1576963, 5771275, 18354211, 22548523, 26742835, 30937147],
   [6324236, 7372814, 8421392, 9469970, 12615704, 13664282, 23101484, 24150062, 31490108, 32538686],
   [7901199, 9998355, 14192667, 24678447, 33067071],
   [14745628, 15794206],
   [16322591],
   [1577028, 2101317, 3149895, 5771340, 8421401, 8421408, 9469979, 9469986, 12615713, 13664291, 26742900, 27267189, 28315767, 30937212],
   [1576972, 1577028, 2101317, 3149895, 5771284, 5771340, 18354220, 22548532, 26742844, 26742900, 27267189, 28315767, 30937156, 30937212],
   [8, 64, 1048586, 1048642, 4194320, 4194376, 5242898, 5242954, 16777256, 17825834, 20971568, 22020146, 25165880, 25165936, 26214458, 26214514, 29360192, 29360248, 30408770, 30408826],
   [1576971, 1577027, 2101316, 3149894, 5771283, 5771339, 18354219, 22548531, 26742843, 26742899, 27267188, 28315766, 30937155, 30937211],
   [8421400, 9469978, 12615712, 13664290],
   [9998363, 14192675],
   [1576964, 1576971, 1577027, 2101253, 3149831, 5771276, 5771283, 5771339, 18354212, 18354219, 18878501, 19927079, 22548524, 22548531, 26742836, 26742843, 26742899, 27267125, 28315703, 30937148, 30937155, 30937211],
   [7901200, 9998356, 9998363, 10522645, 11571223, 14192668, 14192675, 24678448, 33067072],
   [1576963, 2101252, 3149830, 5771275, 18354211, 18878500, 19927078, 22548523, 26742835, 27267124, 28315702, 30937147],
   [3678215, 20455463, 28844087],
   [7901199, 9998355, 10522644, 11571222, 14192667, 24678447, 33067071],
   [12099607],
   [1577028, 2101317, 3149895, 5771340, 6324238, 6324245, 8421394, 8421401, 12615706, 12615713, 23101486, 23101493, 26742900, 27267189, 28315767, 30937212, 31490110, 31490117],
   [3678280, 9998364, 10522646, 14192676, 28844152],
   [1577027, 2101316, 3149894, 5771339, 6324237, 6324244, 7372815, 7372822, 8421393, 8421400, 9469971, 9469978, 12615705, 13664283, 23101485, 23101492, 24150063, 24150070, 26742899, 27267188, 28315766, 30937211, 31490109, 31490116, 32538687, 32538694],
   [3678279, 10522645, 11571223, 28844151],
   [1577028, 2101317, 3149895, 5771340, 6324238, 6324245, 8421394, 8421401, 12615706, 23101486, 23101493, 26742900, 27267189, 28315767, 30937212, 31490110, 31490117]]

/-- The tails of the state `s` (none for the dead state 85). -/
def tails (s : ℕ) : List ℕ := if s < 85 then TS.getD s [] else []

/-- The transitions, packed in base `2 ^ 7`: the state reached from `s` on the letter `g` is the
digit `125 s + g`. -/
def TAU : ℕ :=
  854166851575727225451586367344373383498072090510375346671298980095422183025449504009037926937273769264302601633184990570837055973907543886713982022562537191957764496736389369673459402254591043449092412366499782840100936771458115097755978491019555126097605029327274928654829034958321858667841852943489793044128146204000917222720313998693303727090064670273590942109237455702604050335769934946944323246134444941761358999416814569285646303783550703199091277396582050960469130146058662545339716474327221204699275383127876620466036502306233838172020154835280812159402214255675763987493934685932461717188823017155321031678651505849962741051926912735643826237450768063136274198603406584382209961168042477423129618864598778190538413487245911190800665822662679942276464254125209188143829876652332336336012707379851750507931796964868816045410303014514354415989886720953319915806807486747880563105836688299379145315573721839605004825310998745081943291684879116821182788542817589763435675018823200399110339203728785980107660819754075712974036473040077819423201594498067321837831113502826063113597873416208956023772938780876683002204263047836049496542565956256441304306415307359405751886568900875690768388885714223914071184314850362036094533740476826158209414452251879663453931314048422688336151387087489231613336970489883407268535685755708438932228495121019906228133341486154064117336465760744587171787548241995558012843391763596888362855584481532629099134805832732063611671108026813554912041791173831943310453279351975559689204687078209681475681752793939811517909101423330794368846188884345019067070405693066241196390485201412897137766370244298860651748802474328281953727937412213436143716681146805854867837059123502352832338976967673019700929862836045476226439211370637512933666882673676582154106090542064441876875074807013519901582622567553728534761252850040827472208728419790489806859484886622202500330891272403494258180389910342133804461283732360118705652716590739025446737645078184923876323244199231805651555834759335524529945861216232204464511212502536473381898520654979980020928834273256795777276033467265504113823150536917448517476732059160507533733531270298007670912797978402204393355925415215276613025919936850401797863464738326144737467567782319159484931238044056879968698297352372451957723104265402000000018383741272011184984248299937190486730727427347273540830341917692766633986892848129439108126944619202101132108251813434157335885213680345288287037280614757304516646782275824065673016399271248544851613716296141997265745937333677079401250098606935786471487995886222130544001805887935192472303237756606754609207230806467213281670472650886962197504876704294707198975759887387872900162619456251800713263673921633528532092416230690003718675507283988464620644841489151371996864810333480528297948868884283262227955707003761273358345811267636385881758138674131587646727563702713373967649448325498410244937905335966332487317087211769776341825955660615588903321168051197233592403333939228464475538853083069133825617044996949789718072759931306386402571673447580443292894428196270346590438893342827538804676650031131979539884961822439278907725767554630671566693032708231324065485590680188736428700055000790848637422855937625346255198355045810562562872673518362752734580049914331388621494973752772254381423084120845814893926343816216530842051786319499329516627284136630410869721078159972585177447694585698504578619085214733309155970421524062785202557018176208460837008661074411612312257056110203372472351360410354791979887552774670867805356205724250311781843959517649605276082097788424821741780178217626435678930930236243859521257754261219656862938427738884889684580442027498907560540516802452896364522269125951932696445312387019484618424900857882349933279796400194195381847036271833881593473899834694867816718424162167028319956608610446657795715905884543129838428418948575647015964832702347334544731614866628268110909698173496032701998244055198295724005310131602701361929730530645284991502386821243222147582771644747185292681224789863473259779172133950913016450776540973948531424750629164059885902768346621520589382498114129363166497128765434035392670760227205172704888518184028386730409857150136575826151826290658203060745863265023353001654187348320769640774389520113132986423022890041781723291481109488985477372934745931028180932401616322059073338233849360124427619030193163322604972274855707344779330139211650463228855269205215758770906898135230191533317889048066346914283930876267934181050676517991663671281873329013084768559098915642037910374965341647117797739651955665242778325767209360041211194673405193778004778737844730826720344692086542442126723437012010979835398386054936010881318383101076536974488116882184988741081642235279709550986365043257078663542710764872707869844968008651687359554044864162296196417270447839144816468599192688669292271167982296570644675281803336781995153359162808834283681072178444024380112589581949103861142068439557901139887823533671538608400063725942740666198730446133714609186768793049778266469603134363805594194920085617112368140835442985794263095348335048331343916692598834953644298592468320166451470772827568235365400423418059257229430831974936256091828566970997227222863049661799988518450522767328281748982254760450275475291480305693681659340466562654103964306559139473207063377108841630507578160531492089256746918899539320737382768541711270539969066427946779706305646700419676161268701792095954281452097243366494899231969885941373129567565448964129866345731774256532708170422693710495097162850166067807925206003136075483137242002576218635309877417741422849876302878831110567219084917669875633004616058129252434605301024212381523850683569419890353088512306044975238078737281622422817704517582130882213108054381141667130542324633135610048065668199085279807390445696929198362884320379212532795373875043255181375009458876649592139517147642651393934519741132038930963632764528369449612176399095749167580393437929103607372109565685066088750867785742872454231102717510881856910453625535194608006264662767299319053373033383141168175616432565614908444146035087302109919667149091307866262958395975837724881649661926918010917519078258051163961224966358095753943950313470176948218422816835066507412588649058582900102303991874386346396922660192608712944787572916091876169776108578754795985128391695177304340902531894427798812012357704446633460729827790560031630344838415053634835070862848648750085919300162966100466623989199819478875634768114820088965265015761278963587222243587511429665387628782435625309312598172089738806528466704033354025274361277442918562343667244453887659419488616700814315676928739485796947399046573745470249918191972934666341763890541713960226800488927855048719659116716145469020932051405715361555729994092918371254754791730911887423226615285232976972536634680477184648160988956824180628058619705076298494511449342913755240812394452768475136046300409869714153599842298019608561109477906133759585662380993928672349261441931432656566793745193937668183352830329008372962811088362711128562595529391068592948371756651440645499385492548823481596005051427660243250976758549254141495836111408231091144144956992980597026248099522903360123139913196495707137220292077535042404316530108299068247645837784102546218311598922910281664564341693583049727827852946027577872632007306214215009766176946793567037457598929180163284774361088756107993965298683199444339939414069702283517583812360281251247040374158038605144219233049808609233033815704783445936974789082663552728280015445078750008307476710916678153270414245865219350268838778795442782467795981887999461576709703606501317029371430986207068207087261977145048339590891210719122521583525841174129142322159626380734314167636669367801927241659701341749835316632443649407973429580013525806884312153875825402663578753809205830676348238531426162188080411865041131553008434591132997484526497586638088616951282113698537254916453098889110417063156496542405771331221117323661952810168794875423637661134326472412166811675028623184069330513749817173782758080978028508830602072494025656162437210916012889189346143957186835752796977923350870415849726526858285344007620320272556815553784021482857125912356709783678000642836835791636460200652807750274939224670068579031218758195990582137024820291775332883606250270886202666295848533059616330412941491954635819910414968147204957471962715473354864298705864360335501859101711152466588785254283460638527228501709386181334083254934702742302012626403525236756626482721578716126472840175671512436168608830986076049055391274003219789611392682659976709766804356035915587635983021209510912912891252013529380535957009732402883099722293157757716290266683366019109564093441947170639032336014089872225098533897066666685868623139007704016104977616743554000378354054336464157883561944955848509184555463995410029318223561379350495353503395783264160663541088122759454607466654490149975608922856427561476318150736696065309181835215083753252574858777394039475408755370566644117751542427334761437337023015836166915183656527121168724831021595981984758176093845277168644167025788324711287328077918865903393302304634754446649000558416152813550973756364561022028488774158298014641180709205868069553699008495247600093275681688269928003214811537934937211119546975439834819170371158517740305537500318754866852445708068958631711007094768959834196249626778656333054113656905387781606994285693863017110317570468806400251053851489306326913256990372067414678095984766427047601748599943502267657454560440836567732446072863738405488876311922821676648192694056399700067509720517699001672537988457829765663089300247460803716994569043557808888781589644550986947614384564313051089596523651037750500538749924827229039674097190112586167791897956480978186580800581836456450380815183617054948904898795871971117761327788113237127122506112772487525373976935865345030138543361976436327315647638291363278287362938100956731373766755864121045707887542141802876532436724015305077497947060487181167421498530748673461425633561506714705217722609095768076597179801608775606440784932420293701087464243845562889019786528840954056301968767086441743227295330510641050469376329594873724709461969024705298452933536681099646414269876720298464584744102895561515001818743384589043716467336123939673966228521948691233553171138654753505416380190046790861376127390645517065943788584891297130087378371348813317377454946929513834626147584640461608738608471780723896474864529829053882703118832356987674485244714631299187794419357051613745674677698800269187766380460284908306435703346967568855003982683648941664146495190977829664146292692260984207110874857243571690285405600915661682943212062323069042203716211775602609489941399533044095361875729233887512609926509114952391915466102699460064163035577265416625871244772982772598847519035943438255024771112774239417633172265750857580257067459830185482701852042587708701461481972132138449263859349763755152059346163797482639863222665556276161101898290231799744753115748206692145392958309652291629291182860246468791913856601657847893159331167447886951665777080858416923819975934592726862332617337220066584145679314063850295142294967706833441753266359413663735671671006113213697564710218874097996185837279515738105853243912770619405613672614487948671582996594413129746429341099731467823254176958980023764835782103837780335554610815768090425433280629330295839888965199170318172038392732185828888266606928033549364591632077131802926865722241369740383895273633384399868032980833190705399372936994604105797038171799233725956355798623679592648044715404020703978090250878816078689743120637789545697233342399496460641309254669666920966012088444943260119177377805420746968696163764311060540248172412806260428201666099453560674852857060965646013591292674637352423116827335056431008595549122950025400451194838278559516044088258655157996477740619758418622408627235399990259810041854354508110564291468145869897337717308419565557865368129687587101427814829563695559473208432723983438290912892142014934110747120546960012182771069821689865877716028307546974847171665569860395103928446230594075507005788141101921461791955687456304287814283824523602551765897122334338564744128895594914005536164736298461155501527956707385361492489552966657370202868675443980864539061541587555135447848342401998499337965890189385004390709619174011286172480564489627053448988204659218089887926820591003695122202814077234292583863705482776199933762843900502127215814916693399475912781517584197366232394203356586440708648891627897718913233297973693269130543716772336425934096236919286254853681642250694208746500819571983277741216539903837056169016247111491288321615462205113739791225865234127741734641207620175313900376725255770731047798446428611497891998964345623778591460695241701444547522489534933522199252172580389932019421097837752044614811213932133150100737380127520761573539052291293475020267707980212398232168184616426134513319306872812015892080808810000766488729103655137493944045032973776875492097375594688883699421676694062210792317173223474134092202577785759077224660481800810300648413683306442859545066496020756343569760759209885934180432311468070604567549595787091036121396165822517130950411382680288809676369183403968341239161518984171336794745143097908293712864091057075743689859879567885084619730840293485194966958495063427744547427310996314799308903237778484502474335298710546299356561697049130425121400047749388827627011261701602482563516192252575225480568372602948884583375671610436275183382550671076619999669964814873961994629484717173111273098464764981835042239380342321011706187548804384482803639965748283256693651220281408232670787132655503057500874257690664149029864192870125121123502518858157232599600282325197695381272277478496720633350259063755774013312367032387813216566398469568868271415413092263079382754866384885057161500694903987322743867890227819672100948516032155692119993302872515441343259069575044250968480770543489573847820505343725840199668978227235142579423639842390925269975300836781192480569601395645504851149059460065504144564177640169566743839628890679225511789172824926223312817541109061302349545917573392986618398428704829232943998480028679248109007704620096846943133251304555591352051185552452195750363871265833535747322682077828104809525720720652854086010796614153278809626626008981965607658176746158483052892906368038626974164074965832070110536444460442402079747813937307629966021151780340627017626356364882279689414814239725487560978107850374492789231654538441175542235571802643021968243587105944637649972902409353333880213527646360243011469192209843306292588854576538606750589895964729917777561259460683412536751039770312405199596659126548096615044337905914819444265972266992658720327782848202691304567165626012994025341493617867076319585090795384157555555753414395189562520858445913455235023296592638865594492876084890719207640718542542704306633135738146024284325894156591729019685420589535562710320447488415901806999619188219068294872135739193470048343852696321893182215638196059472123210056823238163267183103563735851946642203299290511985521620178948284249754624330626452214851059320400274777799807372134513463837787878894004108328556897992654968045756261600673152619547987851450095488447269327859766103240102245213155436835257010301016575899752023296019384845186865337030953616619486802662102751583209797797176702491265411948158856434517758657907038788769270551579163686481375584131936587654045506364396343263591612340378120855962201691285856818636280473901282574037210393967069769059854628552655929423311005357323436616597890240612783892099888091832335631759528827646662112322666776414298474548544290352351530227537749623605863816339462393354526670493383933731879361153614465884955878026611542693291167770574643117053796144390736748436420608738868112487980976806978343337059848339038317538840506458402440771833965772191000437602973342318929614676222362674079270354451947062848887934984016676698988087218378379019417993713131797223691199255286551219057894418337228561499566575808043946112019573600570344507264307820510103961147618323327611240860592244338897933661103950196509472957793589455595523302196640495964561769241733372267998604033240970004116621435270108774272655179145100637895226772704983701127106139616440344292752310353226198092450419477042739708316893757090977558232657848767367791671330604814296069662470938534504011331088784219394453876043826291375052063494643951254381319623185767046740022083719670621934356181466556254966546641083211733347479652214611053570314765937506960439610828800032983077480280463596533767748408862507726204387269121909620467455014228853070986525613605025684050023149960252135259778927188484588550475893404461670345163888768168438439425809594784367787627272058670472620882369705857705858922362645224460756391957479263753326262510136286473774231612567170460057510020168571686635738085464794800004960966746335896395411867700232579142616401856608273519357344796582917708539429655514949196595607661211915078591677804589897992370735209230211797186193908699720433914346765460320625960248331508381662342545688282957526264121625468921501358620333016979474231184213263786122347127213237193853047031780410882301660627112720827600625934911516170248875029156783840170083301894398983059222034993388917984551062391656271448707760863061398606913283428818579998286855781001609149187343320674582052746161993895510568636014226638304544026814245367547624774053343481279798599843080714785420659310737836898277973987683536251128286966487094164247733454935788202627835299510448718588472696887902416829509981771306895355965774298797982637645889488870983105869944186257033517866826733446815457538222026184425104544782790410146895873578537690608032958791272074368926475090550441259599959787711061478471944810001331016067099016196896676787229713735456002859043565582921241699557668920992709682045387346501376671678087361626028952631538538852491148063502685340286644858619723444140416955982283098917040491469411859048752247562604364363302906206648306749807826817802258939025701427922166136165237551736946604690138888395821789758833190766295517458744563387196811209840173306340629365828490844690081342631376250744539852377026001954972576417858074361529144585924205998848697128020415464952577223976504496163182524275823700737047455744690350726848467188893481760404043725347390987084414708823522197511381181329748000001474175913858965752804370359161955385214747059680799367390713807222775002845132411254014616979237772177891412104755461063658083055006699617718405181206890950724187866326955664236194635751471613270526909739351016865775740456310566935747677438746774635145581107995240693724607904810947105655418469604428553340344542631153172115918173969905214300297249202701506159974535025012708134166962739173492113616884903153345044097159484799710368036075849236950721610882967066897483505671490599796704857989846221394326539683782155071617362905585199729032691686268138592626958313593957679243812985149307104994029299235982569484388158566569159379344329756293638203920380248498296823477491239472638787557627061775964632974176127654662457338485643578106879764249436681188915244960633346563454896320661838596434089202223127019528670782643589203853461945769389103791152467171488697971603131945066709452780460780619947933241491095070983855835092850143121611960405293709041103621503840692771052496194447114290547295153434477105501445812586976416773044873921939555554429826594267219212208829238333893754448781406013048287902962029393336600555116012418294807118565568858496625173009561800279770561315296347878538951294437598066061933371459920110899270601676690273816898045131148496324451206510744797935423354600773010209130683563184241787903834040679882103825383141458457049934346181051715772658236046357413396621875525266836417932892953002707831206298772019375400124683991213048196011075059763453767358210812363505757029507544025249557616795067884622682973023459297544065458419837606161061394865045551122080412351454593930073192894913066990582426355534563117009291928425818098123895670167440301565052461928205370019069117189448050753159372036689506916783985300870742017125042857105350358499034234330686358139901978249702044386167501210024019289832384318579947185905502773608217098529050938940780212767774848898661352702181236641648862797920994090595992828925356478959975455259600865623749131138438834956261064920361211184452019124253719658604504172597287298940264304385248557137866567007930533449739232936151210862208921694950173119730298430379799054191661188495931088894763510920183854324626088954759267194907645890654456465082992346612611329240911974108067537263468067774694518447059394815777399799777363588658850418361485363839950684828208843214712674518841683343996689393002351968592582432546980693823419847322731249157142267997759008035051875460753163534027037198358244801170208056880812409422577428625506225813235962213642396477803906526872229923427888742046421404484907352288814100387499732869731120589451107092820008195939857001381461585011813456167467080326771255487926559334070883021993705519957791378975544173977867555907836598003684565444998696326461981245569813294510356755727130206557412570222176125146483565410881612402555306782181287083465668367315129155231788821414554663368542339638792287203319921804179914521844583455544271336537174614935341373256861178329533414494548469471361332799934947897304032523854134971266774911020661977436022413798316845876846711513647906447117834612656960840535668873317821030385587965131939177154467799149273479991939518686663001587690751280145282034180617958318045191816518407425454907963644919325096792242116672185531988884576108268835896263528819805640768661800199294320549946198737621574300442359160061085244815225770587712782941552764537365353571933988167545906202101054203526588492089570972957125594852080860251567656075193536801541208420373268096876832543399541608417106218374746069146610601238334757520292092160835313558815809845189649091870699468040189938596671759147661305724439090047295503936558892758949776383677347206290521905188716510222887390709669006194137714944013475487472835631418360053363886390052472767731311921702176177484952851653744765948252131238320761469233345528447042890156640480974570318276958873090278812571638797904184529574009665617492379330761950428242650264770718080846492310428048797970811263785384283693818376470294508129113941215303159402651611308802973760940579754797764222042661474101889

/-- The transition of the automaton (85 is the dead state). -/
def tau (s g : ℕ) : ℕ := if s < 85 ∧ g < 125 then TAU / 2 ^ (7 * (125 * s + g)) % 2 ^ 7 else 85

/-- The witnesses of the backward check: for the state `s`, the letter `g` and the `k`-th tail of
`tau s g`, the index of a tail of `s` it comes from. -/
def WT : List (List (List ℕ)) :=
  [[[40, 32, 8, 0, 40, 8, 40, 32, 40, 40, 32, 8, 0, 40, 8], [], [], [], [], [8, 8], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [40, 32, 40]],
   [[], [], [], [], [], [], [], [8, 6, 4, 0, 8, 4, 8, 6, 8, 8, 6, 4, 0, 8, 4], [], [], [], [7, 1, 7, 7, 1], [4, 4], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [5, 2, 5, 5, 2, 5], [], [], [], [3, 3], [5, 8, 6, 8, 5], [], [], [], [7]],
   [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 0, 0, 0], [], [], [], [], [0, 0, 0, 0, 0, 0], [], [], [], [], [0, 0]],
   [[], [], [], [], [], [], [], [2, 0, 2, 2, 0, 2, 2, 0, 2], [], [], [], [1, 1, 1], [2, 2, 2], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [2, 0, 2, 0, 2, 2, 0, 2, 0], [], [], [], [1, 1, 1, 1], [2], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [2, 0], [], [], [], [1]],
   [[], [], [], [], [], [], [], [], [], [], [], [2, 0, 2, 2, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 1], [], [], [], [], [2]],
   [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [2, 0, 2, 2, 0, 2], [], [], [], [1, 1], [2, 2]],
   [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 0]],
   [[], [], [], [], [], [], [], [3, 1, 3, 3, 1, 3, 3, 1, 3], [], [], [], [2, 2, 2], [3, 3, 3], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 0, 0, 0], [], [], [], [], [0, 0, 0, 3, 1, 3, 1, 3, 3, 1, 0, 0, 0, 3, 1], [], [], [], [2, 2, 2, 2], [0, 3, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [3, 1], [], [], [], [2]],
   [[], [], [], [], [], [], [], [], [], [], [], [0, 0, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 0, 0, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0]],
   [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 0, 1, 1, 0, 1], [], [], [], [], [1, 1]],
   [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 0, 2, 0, 1, 2, 1, 0, 2, 0, 1, 2], [], [], [], [], [1, 1, 2, 1, 1, 1, 2, 1], [], [], [], [], [1, 1]],
   [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0], [], [], [], [], [0, 0]],
   [[], [], [5, 3, 2, 0, 5, 2, 5, 3, 5, 5, 3, 2, 0, 5, 2], [], [], [], [4, 1, 4, 4, 1], [2, 2], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [5, 3, 5], [], [], [], [4]],
   [[], [], [4, 2, 0, 4, 5, 0, 4, 2, 4, 5, 4, 2, 0, 4, 5, 0], [], [], [], [3, 1, 6, 1, 3, 6, 3, 1, 6, 1], [5, 0, 4, 5, 0, 5, 4, 5, 5, 0, 4, 5, 0], [], [], [], [6, 1, 6, 1, 6, 6, 6, 1, 6, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [4, 2, 4, 2, 4, 5, 4, 2, 4, 2], [], [], [], [3, 3, 6, 3, 3], [5, 4, 5], [], [], [], [6, 6], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [4, 2], [], [], [], [3]],
   [[], [], [0, 0, 0, 0, 0, 0], [], [], [], [1, 1, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0], [], [], [], [1, 1, 1, 1, 1, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 0, 0, 0, 0], [], [], [], [1, 1, 1, 1, 1], [0, 0, 0, 0, 0], [], [], [], [1, 1, 1, 1, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0], [], [], [], [1], [0], [], [], [], [1]],
   [[], [], [], [], [], [], [1, 0, 1, 1, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1]],
   [[], [], [], [], [], [], [1, 0, 2, 0, 1, 2, 1, 0, 2, 0], [], [], [], [], [2, 0, 2, 0, 2, 2, 2, 0, 2, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 1, 2, 1, 1], [], [], [], [], [2, 2], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1]],
   [[], [], [], [], [], [], [0, 0, 0, 0, 0, 0], [], [], [], [], [0, 0, 0, 0, 0, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 0, 0, 0, 0], [], [], [], [], [0, 0, 0, 0, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0], [], [], [], [], [0]],
   [[], [], [1, 0, 1, 0, 1, 1, 1, 0, 1, 0], [], [], [], [], [1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0], [], [], [], [], [0, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 1], [], [], [], [], [1, 1]],
   [[], [], [0, 0, 0, 0, 0, 0], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0], [], [], [], [], [0, 0, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 0, 0, 0, 0], [], [], [], [], [0, 0, 0, 0, 0, 0], [], [], [], [], [0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0], [], [], [], [], [0]],
   [[], [], [7, 5, 3, 7, 8, 3, 7, 5, 7, 8, 7, 5, 3, 7, 8, 3], [], [], [], [6, 4, 9, 4, 6, 9, 6, 4, 9, 4], [8, 3, 7, 8, 3, 8, 7, 8, 8, 3, 7, 8, 3], [], [], [], [9, 4, 9, 4, 9, 9, 9, 4, 9, 4], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 0, 2, 0, 1, 2, 1, 0, 2, 0, 1, 2], [7, 5, 7, 5, 7, 8, 7, 5, 7, 5], [], [], [], [1, 1, 2, 1, 6, 6, 9, 6, 1, 1, 2, 1, 6], [8, 7, 8], [], [], [], [1, 9, 9, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [7, 5], [], [], [], [6]],
   [[], [], [1, 1, 1, 1, 1, 1], [], [], [], [], [1, 1, 1, 1, 1, 1, 1, 1, 1], [], [], [], [], [1, 1, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1], [], [], [], [0, 0], [1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1], [], [], [], [], [1]],
   [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [4, 0, 4, 4, 0, 4], [], [], [], [1, 1], [4, 4]],
   [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 0, 3, 0, 1, 3, 1, 0, 3, 0, 1, 3], [], [], [], [], [1, 1, 3, 1, 1, 1, 3, 1], [], [], [], [], [1, 1]],
   [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [2, 0, 2, 2, 0, 2], [], [], [], [], [2, 2]],
   [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 0, 3, 0, 1, 3, 1, 0, 3, 0, 1, 3], [], [], [], [], [1, 1, 3, 1, 1, 1, 3, 1], [], [], [], [], [1, 1]],
   [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0], [], [], [], [], [0, 0]],
   [[], [], [8, 6, 3, 0, 8, 3, 8, 6, 8, 8, 6, 3, 0, 8, 3], [], [], [], [9, 7, 4, 1, 9, 4, 9, 7, 9, 9, 7, 4, 1, 9, 4], [3, 3], [], [], [], [4, 4], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [5, 2, 5, 5, 2, 5], [8, 6, 8], [], [], [], [5, 9, 7, 9, 5]],
   [[], [], [6, 2, 6, 2, 6, 6, 6, 2, 6, 2], [], [], [], [7, 5, 3, 0, 7, 5, 3, 0, 7, 3, 7, 3, 7, 5, 7, 5, 7, 7, 7, 5, 3, 0, 7, 5, 3, 0, 7, 3, 7, 3], [6, 2, 2, 6, 2, 6, 6, 6, 2, 2, 6, 2], [], [], [], [3, 3, 3, 3], [2, 2], [], [], [], [], [], [], [], [], [], [], [], [], [], [4, 1, 4, 1, 4, 4, 4, 1, 4, 1, 4, 4], [6, 6], [], [], [], [4, 4, 7, 5, 7, 5, 7, 7, 4, 4], [6, 6]],
   [[], [], [], [], [], [], [5, 4, 2, 0, 5, 2, 5, 4, 5, 5, 4, 2, 0, 5, 2], [], [], [], [], [2, 2], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [3, 1, 3, 3, 1, 3], [], [], [], [], [3, 5, 4, 5, 3]],
   [[], [], [], [], [], [], [5, 4, 2, 0, 5, 4, 2, 0, 5, 2, 5, 2, 5, 4, 5, 4, 5, 5, 5, 4, 2, 0, 5, 4, 2, 0, 5, 2, 5, 2], [], [], [], [], [2, 2, 2, 2], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [3, 1, 3, 1, 3, 3, 3, 1, 3, 1, 3, 3], [], [], [], [], [3, 3, 5, 4, 5, 4, 5, 5, 3, 3]],
   [[], [], [4, 2, 0, 4, 6, 0, 4, 2, 4, 6, 4, 2, 0, 4, 6, 0], [], [], [], [5, 3, 1, 5, 7, 1, 5, 3, 5, 7, 5, 3, 1, 5, 7, 1], [6, 0, 4, 6, 0, 6, 4, 6, 6, 0, 4, 6, 0], [], [], [], [7, 1, 5, 7, 1, 7, 5, 7, 7, 1, 5, 7, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [4, 2, 4, 2, 4, 6, 4, 2, 4, 2], [], [], [], [5, 3, 5, 3, 5, 7, 5, 3, 5, 3], [6, 4, 6], [], [], [], [7, 5, 7], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [4, 2], [], [], [], [5, 3]],
   [[], [], [], [], [], [], [2, 1, 0, 2, 3, 0, 2, 1, 2, 3, 2, 1, 0, 2, 3, 0], [], [], [], [], [3, 0, 2, 3, 0, 3, 2, 3, 3, 0, 2, 3, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [2, 1, 2, 1, 2, 3, 2, 1, 2, 1], [], [], [], [], [3, 2, 3], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [2, 1]],
   [[], [], [1, 1, 1, 1, 1, 1], [], [], [], [2, 0, 2, 0, 2, 2, 2, 0, 2, 0, 2, 2, 2, 0, 2, 0, 2, 2], [1, 1, 1, 1, 1, 1, 1, 1, 1], [], [], [], [2, 2, 2, 2, 2, 2], [1, 1, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 1, 1, 1, 1], [], [], [], [2, 0, 2, 0, 2, 0, 2, 0, 2, 2, 2, 0, 2, 0, 2, 0, 2, 0], [1, 1, 1, 1, 1, 1], [], [], [], [2, 2], [1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1], [], [], [], [2, 0, 2, 0], [1]],
   [[], [], [], [], [], [], [1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1], [], [], [], [], [1, 1, 1, 1, 1, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0], [], [], [], [], [1, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 0, 1, 0]],
   [[], [3, 2, 1, 0, 3, 1, 3, 2, 3, 3, 2, 1, 0, 3, 1], [], [], [], [], [1, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [3, 2, 3]],
   [[], [3, 2, 1, 0, 3, 2, 1, 0, 3, 1, 3, 1, 3, 2, 3, 2, 3, 3, 3, 2, 1, 0, 3, 2, 1, 0, 3, 1, 3, 1], [], [], [], [], [1, 1, 1, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [3, 2, 3, 2, 3, 3]],
   [[], [2, 1, 0, 2, 3, 0, 2, 1, 2, 3, 2, 1, 0, 2, 3, 0], [], [], [], [], [3, 0, 2, 3, 0, 3, 2, 3, 3, 0, 2, 3, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [2, 1, 2, 1, 2, 3, 2, 1, 2, 1], [], [], [], [], [3, 2, 3], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [2, 1]],
   [[], [2, 1, 0, 2, 1, 0, 2, 3, 0, 2, 3, 0, 2, 1, 2, 1, 2, 3, 2, 3, 2, 1, 0, 2, 1, 0, 2, 3, 0, 2, 3, 0], [], [], [], [], [3, 0, 2, 2, 3, 0, 3, 2, 2, 3, 3, 0, 2, 2, 3, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [2, 1, 2, 1, 2, 1, 2, 1, 2, 3, 2, 3, 2, 1, 2, 1, 2, 1, 2, 1], [], [], [], [], [3, 2, 2, 3], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [2, 1, 2, 1]],
   [[], [0, 0, 0, 0, 0, 0], [], [], [], [], [0, 0, 0, 0, 0, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 0, 0, 0, 0], [], [], [], [], [0, 0, 0, 0, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0], [], [], [], [], [0]],
   [[], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [], [], [], [], [0, 0, 0, 0, 0, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [], [], [], [], [0, 0, 0, 0, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 0], [], [], [], [], [0]],
   [[], [], [], [], [], [], [6, 5, 3, 0, 6, 5, 3, 0, 6, 3, 6, 3, 6, 5, 6, 5, 6, 6, 6, 5, 3, 0, 6, 5, 3, 0, 6, 3, 6, 3], [], [], [], [], [3, 3, 3, 3], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [2, 1, 4, 1, 2, 4, 2, 1, 4, 1, 2, 4], [], [], [], [], [2, 2, 4, 2, 6, 5, 6, 5, 6, 6, 2, 2, 4, 2], [], [], [], [], [2, 2]],
   [[], [], [], [], [], [], [1, 0, 1, 1, 0, 1, 1, 0, 1], [], [], [], [], [1, 1, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 0, 1, 0, 1, 1, 0, 1, 0], [], [], [], [], [1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 0]],
   [[], [4, 3, 1, 0, 5, 3, 2, 0, 4, 1, 5, 2, 4, 3, 5, 3, 4, 5, 4, 3, 1, 0, 5, 3, 2, 0, 4, 1, 5, 2], [], [], [], [], [4, 1, 1, 2, 4, 1, 4, 4, 4, 1, 1, 2, 4, 1], [], [], [], [], [1, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [4, 3, 5, 3, 4, 5], [], [], [], [], [4, 4]],
   [[], [1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0], [], [], [], [], [1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0], [], [], [], [], [0, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 1, 1, 1], [], [], [], [], [1, 1]],
   [[], [2, 1, 0, 3, 1, 0, 2, 4, 0, 3, 4, 0, 2, 1, 3, 1, 2, 4, 3, 4, 2, 1, 0, 3, 1, 0, 2, 4, 0, 3, 4, 0], [], [], [], [], [2, 4, 0, 2, 3, 2, 4, 0, 2, 4, 2, 3, 2, 4, 2, 4, 0, 2, 3, 2, 4, 0], [], [], [], [], [2, 2, 2], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [2, 1, 3, 1, 2, 1, 3, 1, 2, 4, 3, 4, 2, 1, 3, 1, 2, 1, 3, 1], [], [], [], [], [2, 2, 4, 2, 3, 2, 4, 2, 2], [], [], [], [], [2], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [2, 1, 3, 1], [], [], [], [], [2]],
   [[], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [], [], [], [], [0, 0, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [], [], [], [], [0, 0, 0, 0, 0, 0, 0], [], [], [], [], [0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 0], [], [], [], [], [0]],
   [[], [], [], [], [], [], [6, 5, 4, 6, 7, 4, 6, 5, 6, 7, 6, 5, 4, 6, 7, 4], [], [], [], [], [7, 4, 6, 7, 4, 7, 6, 7, 7, 4, 6, 7, 4], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 0, 3, 0, 1, 3, 1, 0, 3, 0, 1, 3], [], [], [], [], [1, 1, 3, 1, 6, 5, 6, 5, 6, 7, 6, 5, 1, 1, 3, 1, 6, 5], [], [], [], [], [1, 7, 6, 7, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [6, 5]],
   [[], [], [], [], [], [], [2, 1, 2, 1, 2, 2, 2, 1, 2, 1, 2, 2, 2, 1, 2, 1, 2, 2], [], [], [], [], [2, 2, 2, 2, 2, 2], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0], [], [], [], [], [0, 0, 0, 0, 2, 1, 2, 1, 2, 1, 2, 1, 2, 2, 2, 1, 2, 1, 0, 0, 0, 0, 2, 1, 2, 1], [], [], [], [], [0, 2, 2, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [2, 1, 2, 1]],
   [[], [], [], [], [], [], [16, 12, 8, 0, 16, 8, 16, 12, 16, 16, 12, 8, 0, 16, 8], [], [], [], [13, 1, 13, 13, 1], [8, 8], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [9, 2, 9, 9, 2, 9], [], [], [], [3, 3], [9, 16, 12, 16, 9], [], [], [], [13]],
   [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 0, 0, 0], [], [], [], [], [0, 0, 0, 0, 0, 0], [], [], [], [], [0, 0]],
   [[], [], [], [], [], [], [6, 2, 6, 6, 2, 6, 6, 2, 6], [], [], [], [3, 3, 3], [6, 6, 6], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 0, 0, 0], [], [], [], [], [0, 0, 0, 6, 2, 6, 2, 6, 6, 2, 0, 0, 0, 6, 2], [], [], [], [3, 3, 3, 3], [0, 6, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [6, 2], [], [], [], [3]],
   [[], [10, 6, 4, 0, 10, 4, 10, 6, 10, 10, 6, 4, 0, 10, 4], [], [], [], [7, 1, 7, 7, 1], [4, 4], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [10, 6, 10], [], [], [], [7]],
   [[], [8, 4, 0, 8, 10, 0, 8, 4, 8, 10, 8, 4, 0, 8, 10, 0], [], [], [], [5, 1, 11, 1, 5, 11, 5, 1, 11, 1], [10, 0, 8, 10, 0, 10, 8, 10, 10, 0, 8, 10, 0], [], [], [], [11, 1, 11, 1, 11, 11, 11, 1, 11, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [8, 4, 8, 4, 8, 10, 8, 4, 8, 4], [], [], [], [5, 5, 11, 5, 5], [10, 8, 10], [], [], [], [11, 11], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [8, 4], [], [], [], [5]],
   [[], [0, 0, 0, 0, 0, 0], [], [], [], [1, 1, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0], [], [], [], [1, 1, 1, 1, 1, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 0, 0, 0, 0], [], [], [], [1, 1, 1, 1, 1], [0, 0, 0, 0, 0], [], [], [], [1, 1, 1, 1, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0], [], [], [], [1], [0], [], [], [], [1]],
   [[], [2, 0, 2, 0, 2, 2, 2, 0, 2, 0], [], [], [], [], [2, 0, 0, 2, 0, 2, 2, 2, 0, 0, 2, 0], [], [], [], [], [0, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [2, 2], [], [], [], [], [2, 2]],
   [[], [0, 0, 0, 0, 0, 0], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0], [], [], [], [], [0, 0, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 0, 0, 0, 0], [], [], [], [], [0, 0, 0, 0, 0, 0], [], [], [], [], [0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0], [], [], [], [], [0]],
   [[], [], [], [], [], [], [4, 0, 4, 4, 0, 4, 4, 0, 4], [], [], [], [1, 1, 1], [4, 4, 4], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [4, 0, 4, 0, 4, 4, 0, 4, 0], [], [], [], [1, 1, 1, 1], [4], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [4, 0], [], [], [], [1]],
   [[], [16, 12, 6, 0, 16, 6, 16, 12, 16, 16, 12, 6, 0, 16, 6], [], [], [], [17, 13, 7, 1, 17, 7, 17, 13, 17, 17, 13, 7, 1, 17, 7], [6, 6], [], [], [], [7, 7], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [8, 2, 8, 8, 2, 8], [16, 12, 16], [], [], [], [8, 17, 13, 17, 8]],
   [[], [7, 2, 7, 2, 7, 7, 7, 2, 7, 2], [], [], [], [9, 6, 4, 0, 9, 6, 4, 0, 9, 4, 9, 4, 9, 6, 9, 6, 9, 9, 9, 6, 4, 0, 9, 6, 4, 0, 9, 4, 9, 4], [7, 2, 2, 7, 2, 7, 7, 7, 2, 2, 7, 2], [], [], [], [4, 4, 4, 4], [2, 2], [], [], [], [], [], [], [], [], [], [], [], [], [], [5, 1, 5, 1, 5, 5, 5, 1, 5, 1, 5, 5], [7, 7], [], [], [], [5, 5, 9, 6, 9, 6, 9, 9, 5, 5], [7, 7]],
   [[], [8, 4, 0, 8, 12, 0, 8, 4, 8, 12, 8, 4, 0, 8, 12, 0], [], [], [], [9, 5, 1, 9, 13, 1, 9, 5, 9, 13, 9, 5, 1, 9, 13, 1], [12, 0, 8, 12, 0, 12, 8, 12, 12, 0, 8, 12, 0], [], [], [], [13, 1, 9, 13, 1, 13, 9, 13, 13, 1, 9, 13, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [8, 4, 8, 4, 8, 12, 8, 4, 8, 4], [], [], [], [9, 5, 9, 5, 9, 13, 9, 5, 9, 5], [12, 8, 12], [], [], [], [13, 9, 13], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [8, 4], [], [], [], [9, 5]],
   [[], [1, 1, 1, 1, 1, 1], [], [], [], [3, 0, 3, 0, 3, 3, 3, 0, 3, 0, 3, 3, 3, 0, 3, 0, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1], [], [], [], [3, 3, 3, 3, 3, 3], [1, 1, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 1, 1, 1, 1], [], [], [], [3, 0, 3, 0, 3, 0, 3, 0, 3, 3, 3, 0, 3, 0, 3, 0, 3, 0], [1, 1, 1, 1, 1, 1], [], [], [], [3, 3], [1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1], [], [], [], [3, 0, 3, 0], [1]],
   [[6, 4, 2, 0, 6, 2, 6, 4, 6, 6, 4, 2, 0, 6, 2], [], [], [], [], [2, 2], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [6, 4, 6]],
   [[3, 2, 1, 0, 3, 2, 1, 0, 3, 1, 3, 1, 3, 2, 3, 2, 3, 3, 3, 2, 1, 0, 3, 2, 1, 0, 3, 1, 3, 1], [], [], [], [], [1, 1, 1, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [3, 2, 3, 2, 3, 3]],
   [[4, 2, 0, 4, 6, 0, 4, 2, 4, 6, 4, 2, 0, 4, 6, 0], [], [], [], [], [6, 0, 4, 6, 0, 6, 4, 6, 6, 0, 4, 6, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [4, 2, 4, 2, 4, 6, 4, 2, 4, 2], [], [], [], [], [6, 4, 6], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [4, 2]],
   [[2, 1, 0, 2, 1, 0, 2, 3, 0, 2, 3, 0, 2, 1, 2, 1, 2, 3, 2, 3, 2, 1, 0, 2, 1, 0, 2, 3, 0, 2, 3, 0], [], [], [], [], [3, 0, 2, 2, 3, 0, 3, 2, 2, 3, 3, 0, 2, 2, 3, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [2, 1, 2, 1, 2, 1, 2, 1, 2, 3, 2, 3, 2, 1, 2, 1, 2, 1, 2, 1], [], [], [], [], [3, 2, 2, 3], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [2, 1, 2, 1]],
   [[0, 0, 0, 0, 0, 0], [], [], [], [], [0, 0, 0, 0, 0, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 0, 0, 0, 0], [], [], [], [], [0, 0, 0, 0, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0], [], [], [], [], [0]],
   [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [], [], [], [], [0, 0, 0, 0, 0, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [], [], [], [], [0, 0, 0, 0, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 0], [], [], [], [], [0]],
   [[], [], [], [], [], [], [8, 4, 8, 8, 4, 8, 8, 4, 8], [], [], [], [5, 5, 5], [8, 8, 8], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 0, 3, 0, 1, 3, 1, 0, 3, 0, 1, 3], [], [], [], [], [1, 1, 3, 1, 8, 4, 8, 4, 8, 8, 4, 1, 1, 3, 1, 8, 4], [], [], [], [5, 5, 5, 5], [1, 8, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [8, 4], [], [], [], [5]],
   [[], [], [], [], [], [], [7, 6, 4, 0, 7, 6, 4, 0, 7, 4, 7, 4, 7, 6, 7, 6, 7, 7, 7, 6, 4, 0, 7, 6, 4, 0, 7, 4, 7, 4], [], [], [], [], [4, 4, 4, 4], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [2, 1, 5, 1, 2, 5, 2, 1, 5, 1, 2, 5], [], [], [], [], [2, 2, 5, 2, 7, 6, 7, 6, 7, 7, 2, 2, 5, 2], [], [], [], [], [2, 2]],
   [[], [], [], [], [], [10, 8, 4, 0, 10, 4, 10, 8, 10, 10, 8, 4, 0, 10, 4], [], [], [], [], [4, 4], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [5, 1, 5, 5, 1, 5], [], [], [], [], [5, 10, 8, 10, 5]],
   [[], [], [], [], [], [7, 6, 4, 0, 7, 6, 4, 0, 7, 4, 7, 4, 7, 6, 7, 6, 7, 7, 7, 6, 4, 0, 7, 6, 4, 0, 7, 4, 7, 4], [], [], [], [], [4, 4, 4, 4], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [2, 1, 5, 1, 2, 5, 2, 1, 5, 1, 2, 5], [], [], [], [], [2, 2, 5, 2, 7, 6, 7, 6, 7, 7, 2, 2, 5, 2], [], [], [], [], [2, 2]],
   [[], [], [], [], [], [2, 0, 2, 2, 0, 2, 2, 0, 2], [], [], [], [], [2, 2, 2], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [2, 0, 2, 0, 2, 2, 0, 2, 0], [], [], [], [], [2], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [2, 0]],
   [[], [], [], [], [], [1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1], [], [], [], [], [1, 1, 1, 1, 1, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0], [], [], [], [], [1, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 0, 1, 0]],
   [[], [10, 8, 3, 0, 12, 8, 5, 0, 10, 3, 12, 5, 10, 8, 12, 8, 10, 12, 10, 8, 3, 0, 12, 8, 5, 0, 10, 3, 12, 5], [], [], [], [13, 9, 6, 1, 13, 9, 6, 1, 13, 6, 13, 6, 13, 9, 13, 9, 13, 13, 13, 9, 6, 1, 13, 9, 6, 1, 13, 6, 13, 6], [10, 3, 3, 5, 10, 3, 10, 10, 10, 3, 3, 5, 10, 3], [], [], [], [6, 6, 6, 6], [3, 3], [], [], [], [], [], [], [], [], [], [], [], [], [], [7, 2, 7, 2, 7, 7, 7, 2, 7, 2, 7, 7], [10, 8, 12, 8, 10, 12], [], [], [], [7, 7, 13, 9, 13, 9, 13, 13, 7, 7], [10, 10]],
   [[], [3, 1, 0, 5, 1, 0, 3, 7, 0, 5, 7, 0, 3, 1, 5, 1, 3, 7, 5, 7, 3, 1, 0, 5, 1, 0, 3, 7, 0, 5, 7, 0], [], [], [], [6, 2, 6, 2, 6, 6, 6, 2, 6, 2, 6, 6, 6, 2, 6, 2, 6, 6], [3, 7, 0, 3, 5, 3, 7, 0, 3, 7, 3, 5, 3, 7, 3, 7, 0, 3, 5, 3, 7, 0], [], [], [], [6, 6, 6, 6, 6, 6], [3, 3, 3], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [3, 1, 5, 1, 3, 1, 5, 1, 3, 7, 5, 7, 3, 1, 5, 1, 3, 1, 5, 1], [], [], [], [6, 2, 6, 2, 6, 2, 6, 2, 6, 6, 6, 2, 6, 2, 6, 2, 6, 2], [3, 3, 7, 3, 5, 3, 7, 3, 3], [], [], [], [6, 6], [3], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [3, 1, 5, 1], [], [], [], [6, 2, 6, 2], [3]],
   [[5, 4, 1, 0, 7, 4, 3, 0, 5, 1, 7, 3, 5, 4, 7, 4, 5, 7, 5, 4, 1, 0, 7, 4, 3, 0, 5, 1, 7, 3], [], [], [], [], [5, 1, 1, 3, 5, 1, 5, 5, 5, 1, 1, 3, 5, 1], [], [], [], [], [1, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [5, 4, 7, 4, 5, 7], [], [], [], [], [5, 5]],
   [[1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0], [], [], [], [], [1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0], [], [], [], [], [0, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 1, 1, 1], [], [], [], [], [1, 1]],
   [[2, 1, 0, 4, 1, 0, 2, 5, 0, 4, 5, 0, 2, 1, 4, 1, 2, 5, 4, 5, 2, 1, 0, 4, 1, 0, 2, 5, 0, 4, 5, 0], [], [], [], [], [2, 5, 0, 2, 4, 2, 5, 0, 2, 5, 2, 4, 2, 5, 2, 5, 0, 2, 4, 2, 5, 0], [], [], [], [], [2, 2, 2], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [2, 1, 4, 1, 2, 1, 4, 1, 2, 5, 4, 5, 2, 1, 4, 1, 2, 1, 4, 1], [], [], [], [], [2, 2, 5, 2, 4, 2, 5, 2, 2], [], [], [], [], [2], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [2, 1, 4, 1], [], [], [], [], [2]],
   [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [], [], [], [], [0, 0, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [], [], [], [], [0, 0, 0, 0, 0, 0, 0], [], [], [], [], [0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 0], [], [], [], [], [0]],
   [[], [], [8, 6, 4, 8, 10, 4, 8, 6, 8, 10, 8, 6, 4, 8, 10, 4], [], [], [], [9, 7, 5, 9, 11, 5, 9, 7, 9, 11, 9, 7, 5, 9, 11, 5], [10, 4, 8, 10, 4, 10, 8, 10, 10, 4, 8, 10, 4], [], [], [], [11, 5, 9, 11, 5, 11, 9, 11, 11, 5, 9, 11, 5], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 0, 3, 0, 1, 3, 1, 0, 3, 0, 1, 3], [8, 6, 8, 6, 8, 10, 8, 6, 8, 6], [], [], [], [1, 1, 3, 1, 9, 7, 9, 7, 9, 11, 9, 7, 1, 1, 3, 1, 9, 7], [10, 8, 10], [], [], [], [1, 11, 9, 11, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [8, 6], [], [], [], [9, 7]],
   [[], [], [2, 2, 2, 2, 2, 2], [], [], [], [3, 1, 3, 1, 3, 3, 3, 1, 3, 1, 3, 3, 3, 1, 3, 1, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2], [], [], [], [3, 3, 3, 3, 3, 3], [2, 2, 2], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0], [2, 2, 2, 2, 2], [], [], [], [0, 0, 0, 0, 3, 1, 3, 1, 3, 1, 3, 1, 3, 3, 3, 1, 3, 1, 0, 0, 0, 0, 3, 1, 3, 1], [2, 2, 2, 2, 2, 2], [], [], [], [0, 3, 3, 0], [2], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [2], [], [], [], [3, 1, 3, 1], [2]],
   [[], [12, 8, 4, 12, 14, 4, 12, 8, 12, 14, 12, 8, 4, 12, 14, 4], [], [], [], [9, 5, 15, 5, 9, 15, 9, 5, 15, 5], [14, 4, 12, 14, 4, 14, 12, 14, 14, 4, 12, 14, 4], [], [], [], [15, 5, 15, 5, 15, 15, 15, 5, 15, 5], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 0, 3, 0, 1, 3, 1, 0, 3, 0, 1, 3], [12, 8, 12, 8, 12, 14, 12, 8, 12, 8], [], [], [], [1, 1, 3, 1, 9, 9, 15, 9, 1, 1, 3, 1, 9], [14, 12, 14], [], [], [], [1, 15, 15, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [12, 8], [], [], [], [9]],
   [[], [1, 1, 1, 1, 1, 1], [], [], [], [], [1, 1, 1, 1, 1, 1, 1, 1, 1], [], [], [], [], [1, 1, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1], [], [], [], [0, 0], [1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1], [], [], [], [], [1]],
   [[], [], [8, 6, 4, 8, 9, 4, 8, 6, 8, 9, 8, 6, 4, 8, 9, 4], [], [], [], [7, 5, 10, 5, 7, 10, 7, 5, 10, 5], [9, 4, 8, 9, 4, 9, 8, 9, 9, 4, 8, 9, 4], [], [], [], [10, 5, 10, 5, 10, 10, 10, 5, 10, 5], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 0, 3, 0, 1, 3, 1, 0, 3, 0, 1, 3], [8, 6, 8, 6, 8, 9, 8, 6, 8, 6], [], [], [], [1, 1, 3, 1, 7, 7, 10, 7, 1, 1, 3, 1, 7], [9, 8, 9], [], [], [], [1, 10, 10, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [8, 6], [], [], [], [7]]]

def wit (s g k : ℕ) : ℕ := ((WT.getD s []).getD g []).getD k 0

/-- The automaton started in the state `s`, read on a word of letters. -/
def runFrom (s : ℕ) : (m : ℕ) → (Fin m → ℕ) → ℕ
  | 0, _ => s
  | m + 1, β => tau (runFrom s m (Fin.init β)) (β (Fin.last m))

theorem runFrom_snoc (s : ℕ) {m : ℕ} (β : Fin m → ℕ) (γ : ℕ) :
    runFrom s (m + 1) (Fin.snoc β γ) = tau (runFrom s m β) γ := by
  show tau (runFrom s m (Fin.init (Fin.snoc β γ : Fin (m + 1) → ℕ)))
    ((Fin.snoc β γ : Fin (m + 1) → ℕ) (Fin.last m)) = _
  rw [Fin.init_snoc, Fin.snoc_last]

theorem chk_init_a : ∀ c < 64, tc c EB ∈ tails 0 := by
  decide +kernel

theorem chk_init_b : ∀ t ∈ tails 0, t % 524289 = EB ∧ t / 524289 < 64 := by
  decide +kernel

theorem chk_fwd : ∀ s < 85, ∀ t ∈ tails s, ∀ x < 64,
    gF (t / 524289) (t % 524289) (ecF (t / 524289) x) ≠ 125 →
    tc x (ecF (t / 524289) x) ∈ tails (tau s (gF (t / 524289) (t % 524289) (ecF (t / 524289) x))) := by
  decide +kernel

theorem chk_bwd : ∀ s < 85, ∀ g < 125, ∀ k < (tails (tau s g)).length,
    wit s g k < (tails s).length ∧ (tails (tau s g)).getD k 0 / 524289 < 64 ∧
    gF ((tails s).getD (wit s g k) 0 / 524289) ((tails s).getD (wit s g k) 0 % 524289)
      (ecF ((tails s).getD (wit s g k) 0 / 524289) ((tails (tau s g)).getD k 0 / 524289)) = g ∧
    (tails (tau s g)).getD k 0 % 524289 =
      ecF ((tails s).getD (wit s g k) 0 / 524289) ((tails (tau s g)).getD k 0 / 524289) := by
  decide +kernel

theorem lt_of_mem {s t : ℕ} (h : t ∈ tails s) : s < 85 := by
  by_contra hs
  unfold tails at h
  rw [if_neg hs] at h
  exact absurd h List.not_mem_nil

theorem getD_mem {l : List ℕ} {k : ℕ} (hk : k < l.length) : l.getD k 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ hk]
  exact List.getElem_mem hk

theorem exists_getD {l : List ℕ} {u : ℕ} (h : u ∈ l) : ∃ k < l.length, l.getD k 0 = u := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h
  exact ⟨k, hk, List.getD_eq_getElem _ _ hk⟩

theorem sound : ∀ (m : ℕ) (A : Fin (m + 1) → Row), (∀ i : Fin m, gD A i.castSucc ≠ 125) →
    tl A ∈ tails (runFrom 0 m (Fin.init (gD A))) := by
  intro m
  induction m with
  | zero =>
    intro A _
    rw [tl_one]
    exact chk_init_a (rc (A 0)) (rc_lt _)
  | succ m ih =>
    intro A hA
    obtain ⟨A0, x, rfl⟩ : ∃ (A0 : Fin (m + 1) → Row) (x : Row), A = Fin.snoc A0 x :=
      ⟨Fin.init A, A (Fin.last _), (Fin.snoc_init_self A).symm⟩
    have hP := P_snoc A0 x
    have hA0 : ∀ i : Fin m, gD A0 i.castSucc ≠ 125 := by
      intro i h
      have e := congrFun hP i.castSucc
      rw [Fin.snoc_castSucc] at e
      exact hA i.castSucc (e.trans h)
    have hlast : gF (rc (A0 (Fin.last m))) (upc A0 (Fin.last m))
        (ecF (rc (A0 (Fin.last m))) (rc x)) ≠ 125 := by
      intro h
      have e := congrFun hP (Fin.last m)
      rw [Fin.snoc_last] at e
      exact hA (Fin.last m) (e.trans h)
    have ih' := ih A0 hA0
    rw [hP, runFrom_snoc, tl_snoc]
    have key := chk_fwd _ (lt_of_mem ih') (tl A0) ih' (rc x) (rc_lt x)
    unfold tl at key
    rw [tc_div _ _ (upc_le _ _), tc_mod _ _ (upc_le _ _)] at key
    exact key hlast

theorem complete : ∀ (m : ℕ) (β : Fin m → ℕ) (t : ℕ), t ∈ tails (runFrom 0 m β) →
    ∃ A : Fin (m + 1) → Row, Fin.init (gD A) = β ∧ tl A = t := by
  intro m
  induction m with
  | zero =>
    intro β t ht
    obtain ⟨h1, h2⟩ := chk_init_b t ht
    refine ⟨fun _ => rowOf (t / 524289), ?_, ?_⟩
    · funext i
      exact Fin.elim0 i
    · rw [tl_one, rc_rowOf _ h2]
      unfold tc
      rw [← h1]
      omega
  | succ m ih =>
    intro β u hu
    obtain ⟨β0, γ, rfl⟩ : ∃ (β0 : Fin m → ℕ) (γ : ℕ), β = Fin.snoc β0 γ :=
      ⟨Fin.init β, β (Fin.last _), (Fin.snoc_init_self β).symm⟩
    rw [runFrom_snoc] at hu
    have hs := lt_of_mem hu
    have hγ : γ < 125 := by
      by_contra h
      have : tau (runFrom 0 m β0) γ = 85 := by
        unfold tau
        rw [if_neg (by omega)]
      rw [this] at hu
      exact absurd (lt_of_mem hu) (lt_irrefl _)
    have hs0 : runFrom 0 m β0 < 85 := by
      by_contra h
      have : tau (runFrom 0 m β0) γ = 85 := by
        unfold tau
        rw [if_neg (by omega)]
      rw [this] at hu
      exact absurd (lt_of_mem hu) (lt_irrefl _)
    obtain ⟨k, hk, rfl⟩ := exists_getD hu
    obtain ⟨hw, hx, c1, c2⟩ := chk_bwd _ hs0 γ hγ k hk
    obtain ⟨A0, hP, htl⟩ := ih β0 _ (getD_mem hw)
    set t := (tails (runFrom 0 m β0)).getD (wit (runFrom 0 m β0) γ k) 0 with ht
    set u := (tails (tau (runFrom 0 m β0) γ)).getD k 0 with hu'
    have d1 : t / 524289 = rc (A0 (Fin.last m)) := by
      rw [← htl]
      exact tc_div _ _ (upc_le _ _)
    have d2 : t % 524289 = upc A0 (Fin.last m) := by
      rw [← htl]
      exact tc_mod _ _ (upc_le _ _)
    refine ⟨Fin.snoc A0 (rowOf (u / 524289)), ?_, ?_⟩
    · rw [P_snoc, hP, rc_rowOf _ hx, ← d1, ← d2, c1]
    · rw [tl_snoc, rc_rowOf _ hx, ← d1, ← c2]
      unfold tc
      have := Nat.div_add_mod u 524289
      omega

/-- The letter `g` can end a word that leads to the state `s`. -/
def finOK (s g : ℕ) : Prop := ∃ t ∈ tails s, gF (t / 524289) (t % 524289) EB = g

instance (s g : ℕ) : Decidable (finOK s g) := by
  unfold finOK
  infer_instance

theorem gD_last {m : ℕ} (A : Fin (m + 1) → Row) :
    gD A (Fin.last m) = gF (tl A / 524289) (tl A % 524289) EB := by
  unfold tl gD
  rw [tc_div _ _ (upc_le _ _), tc_mod _ _ (upc_le _ _), dnc_last]

theorem mem_iff (m : ℕ) (w : Fin (m + 1) → Lt) :
    (∃ A : Fin (m + 1) → Row, good A ∧ ∀ s, gD A s = lc (w s)) ↔
      finOK (runFrom 0 m (fun i => lc (w i.castSucc))) (lc (w (Fin.last m))) := by
  constructor
  · rintro ⟨A, hg, hw⟩
    have hinit : Fin.init (gD A) = fun i => lc (w i.castSucc) := by
      funext i
      exact hw i.castSucc
    refine ⟨tl A, ?_, ?_⟩
    · rw [← hinit]
      exact sound m A (fun i => hg i.castSucc)
    · rw [← gD_last, hw]
  · rintro ⟨t, ht, hg⟩
    obtain ⟨A, hP, htl⟩ := complete m _ t ht
    have hw : ∀ s, gD A s = lc (w s) := by
      intro s
      cases s using Fin.lastCases with
      | last =>
        rw [gD_last, htl, hg]
      | cast i =>
        exact congrFun hP i
    refine ⟨A, fun s => ?_, hw⟩
    rw [hw s]
    exact (lc_lt _).ne

/-! ### Counting -/

theorem sum_lt (F : ℕ → ℕ) : ∑ γ : Lt, F (lc γ) = ∑ g ∈ range 125, F g :=
  Finset.sum_nbij' lc ltOf (fun γ _ => Finset.mem_range.mpr (lc_lt γ))
    (fun _ _ => Finset.mem_univ _) (fun γ _ => ltOf_lc γ)
    (fun g hg => lc_ltOf g (Finset.mem_range.mp hg)) (fun _ _ => rfl)

theorem init_cons_eq {m : ℕ} (g : ℕ) (B : Fin (m + 1) → ℕ) :
    Fin.init (Fin.cons g B : Fin (m + 2) → ℕ) = Fin.cons g (Fin.init B) := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · rfl
  · simp only [Fin.init, Fin.cons_succ]
    rw [← Fin.succ_castSucc, Fin.cons_succ]

theorem runFrom_cons : ∀ (m s : ℕ) (g : ℕ) (β : Fin m → ℕ),
    runFrom s (m + 1) (Fin.cons g β) = runFrom (tau s g) m β := by
  intro m
  induction m with
  | zero =>
    intro s g β
    rfl
  | succ m ih =>
    intro s g β
    show tau (runFrom s (m + 1) (Fin.init (Fin.cons g β : Fin (m + 2) → ℕ)))
      ((Fin.cons g β : Fin (m + 2) → ℕ) (Fin.last (m + 1))) = _
    rw [init_cons_eq, ih, Fin.cons_last]
    rfl

/-- The number of words with `m + 1` letters accepted from the state `s`. -/
def acc (s m : ℕ) : ℕ :=
  ∑ w : Fin (m + 1) → Lt,
    if finOK (runFrom s m (fun i => lc (w i.castSucc))) (lc (w (Fin.last m))) then 1 else 0

/-- The number of letters that can end a word leading to the state `s`. -/
def wf (s : ℕ) : ℕ := ∑ g ∈ range 125, if finOK s g then 1 else 0

theorem acc_zero (s : ℕ) : acc s 0 = wf s := by
  unfold acc wf
  rw [← sum_lt (fun g => if finOK s g then 1 else 0)]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) Lt) _ _ (fun B => rfl)

theorem acc_succ (s m : ℕ) : acc s (m + 1) = ∑ g ∈ range 125, acc (tau s g) m := by
  unfold acc
  rw [← sum_lt (fun g => ∑ w : Fin (m + 1) → Lt,
    if finOK (runFrom (tau s g) m (fun i => lc (w i.castSucc))) (lc (w (Fin.last m)))
    then 1 else 0)]
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ => Lt))
    (fun p => if finOK (runFrom s (m + 1) (fun i => lc ((Fin.cons p.1 p.2 : Fin (m + 2) → Lt)
      i.castSucc))) (lc ((Fin.cons p.1 p.2 : Fin (m + 2) → Lt) (Fin.last (m + 1)))) then 1 else 0)
    _ (fun p => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun γ _ => Finset.sum_congr rfl (fun w _ => ?_))
  have e : (fun i : Fin (m + 1) => lc ((Fin.cons γ w : Fin (m + 2) → Lt) i.castSucc)) =
      Fin.cons (lc γ) (fun i : Fin m => lc (w i.castSucc)) := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · rfl
    · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
  simp only
  rw [e, runFrom_cons, Fin.cons_last]

theorem a_succ (m : ℕ) : a (m + 1) = acc 0 m := by
  classical
  unfold a
  rw [img_eq, Finset.card_image_of_injective _ psi_inj, Finset.card_filter]
  unfold acc
  exact Finset.sum_congr rfl fun w _ => if_congr (mem_iff m w) rfl rfl

/-- The vectors `acc s k` for `k ≤ 9`, over the states `s ≤ 85`. -/
def VT : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 0, 2, 0, 2, 0, 0],
   [0, 0, 0, 5, 0, 0, 0, 5, 1, 0, 0, 0, 0, 5, 4, 0, 1, 2, 0, 6, 5, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 4, 10, 4, 0, 0, 4, 4, 2, 2, 0, 4, 0, 0, 7, 6, 4, 4, 0, 0, 5, 0, 5, 4, 0, 6, 5, 0, 0, 8, 10, 0, 0, 4, 4, 2, 2, 5, 0, 0, 0, 4, 4, 0, 11, 0, 0, 7, 6, 8, 10, 5, 6, 5, 0],
   [5, 6, 0, 18, 1, 0, 0, 18, 3, 0, 0, 0, 6, 32, 24, 1, 10, 12, 8, 21, 32, 21, 0, 0, 0, 0, 0, 10, 13, 5, 5, 44, 22, 36, 15, 5, 5, 22, 22, 12, 12, 5, 15, 9, 8, 31, 21, 22, 15, 6, 0, 18, 6, 32, 24, 8, 21, 18, 10, 13, 44, 36, 5, 5, 22, 22, 12, 12, 18, 5, 5, 5, 15, 15, 14, 46, 9, 8, 31, 21, 44, 36, 32, 21, 32, 0],
   [24, 28, 0, 114, 4, 0, 0, 114, 23, 0, 0, 0, 28, 186, 156, 4, 59, 78, 40, 120, 186, 120, 0, 0, 0, 0, 0, 48, 64, 24, 24, 254, 127, 211, 91, 24, 24, 127, 127, 78, 78, 24, 91, 44, 40, 179, 120, 127, 91, 28, 0, 114, 28, 186, 156, 40, 120, 114, 48, 64, 254, 211, 24, 24, 127, 127, 78, 78, 114, 24, 24, 24, 91, 91, 68, 270, 44, 40, 179, 120, 254, 211, 186, 120, 186, 0],
   [142, 169, 0, 671, 27, 0, 0, 671, 141, 0, 0, 0, 169, 1077, 916, 27, 344, 458, 230, 690, 1077, 690, 0, 0, 0, 0, 0, 284, 372, 142, 142, 1466, 733, 1220, 530, 142, 142, 733, 733, 458, 458, 142, 530, 257, 230, 1034, 690, 733, 530, 169, 0, 671, 169, 1077, 916, 230, 690, 671, 284, 372, 1466, 1220, 142, 142, 733, 733, 458, 458, 671, 142, 142, 142, 530, 530, 399, 1564, 257, 230, 1034, 690, 1466, 1220, 1077, 690, 1077, 0],
   [840, 1008, 0, 3911, 168, 0, 0, 3911, 829, 0, 0, 0, 1008, 6263, 5332, 168, 2005, 2666, 1344, 4002, 6263, 4002, 0, 0, 0, 0, 0, 1680, 2184, 840, 840, 8516, 4258, 7084, 3082, 840, 840, 4258, 4258, 2666, 2666, 840, 3082, 1512, 1344, 6007, 4002, 4258, 3082, 1008, 0, 3911, 1008, 6263, 5332, 1344, 4002, 3911, 1680, 2184, 8516, 7084, 840, 840, 4258, 4258, 2666, 2666, 3911, 840, 840, 840, 3082, 3082, 2352, 9089, 1512, 1344, 6007, 4002, 8516, 7084, 6263, 4002, 6263, 0],
   [4919, 5916, 0, 22788, 997, 0, 0, 22788, 4839, 0, 0, 0, 5916, 36482, 31056, 997, 11686, 15528, 7844, 23295, 36482, 23295, 0, 0, 0, 0, 0, 9838, 12763, 4919, 4919, 49592, 24796, 41244, 17949, 4919, 4919, 24796, 24796, 15528, 15528, 4919, 17949, 8841, 7844, 34981, 23295, 24796, 17949, 5916, 0, 22788, 5916, 36482, 31056, 7844, 23295, 22788, 9838, 12763, 49592, 41244, 4919, 4919, 24796, 24796, 15528, 15528, 22788, 4919, 4919, 4919, 17949, 17949, 13760, 52930, 8841, 7844, 34981, 23295, 49592, 41244, 36482, 23295, 36482, 0],
   [28704, 34540, 0, 132804, 5836, 0, 0, 132804, 28211, 0, 0, 0, 34540, 212604, 180972, 5836, 68111, 90486, 45736, 135732, 212604, 135732, 0, 0, 0, 0, 0, 57408, 74440, 28704, 28704, 288986, 144493, 240325, 104593, 28704, 28704, 144493, 144493, 90486, 90486, 28704, 104593, 51572, 45736, 203843, 135732, 144493, 104593, 34540, 0, 132804, 34540, 212604, 180972, 45736, 135732, 132804, 57408, 74440, 288986, 240325, 28704, 28704, 144493, 144493, 90486, 90486, 132804, 28704, 28704, 28704, 104593, 104593, 80276, 308436, 51572, 45736, 203843, 135732, 288986, 240325, 212604, 135732, 212604, 0],
   [167344, 201391, 0, 774017, 34047, 0, 0, 774017, 164433, 0, 0, 0, 201391, 1239111, 1054732, 34047, 396980, 527366, 266594, 791052, 1239111, 791052, 0, 0, 0, 0, 0, 334688, 433938, 167344, 167344, 1684262, 842131, 1400636, 609584, 167344, 167344, 842131, 842131, 527366, 527366, 167344, 609584, 300641, 266594, 1188032, 791052, 842131, 609584, 201391, 0, 774017, 201391, 1239111, 1054732, 266594, 791052, 774017, 334688, 433938, 1684262, 1400636, 167344, 167344, 842131, 842131, 527366, 527366, 774017, 167344, 167344, 167344, 609584, 609584, 467985, 1797616, 300641, 266594, 1188032, 791052, 1684262, 1400636, 1239111, 791052, 1239111, 0]]

def vt (k s : ℕ) : ℕ := (VT.getD k []).getD s 0

theorem chk_tau : ∀ s < 85, ∀ g < 125, TAU / 2 ^ (7 * (125 * s + g)) % 2 ^ 7 < 86 := by
  decide +kernel

theorem tau_lt (s g : ℕ) : tau s g < 86 := by
  unfold tau
  split_ifs with h
  · exact chk_tau s h.1 g h.2
  · norm_num

theorem chk_v0 : ∀ s < 86, vt 0 s = wf s := by
  decide +kernel

theorem chk_vs : ∀ k < 9, ∀ s < 86, vt (k + 1) s = ∑ g ∈ range 125, vt k (tau s g) := by
  decide +kernel

theorem acc_vt : ∀ k ≤ 9, ∀ s < 86, acc s k = vt k s := by
  intro k
  induction k with
  | zero =>
    intro _ s hs
    rw [acc_zero, chk_v0 s hs]
  | succ k ih =>
    intro hk s hs
    rw [acc_succ, chk_vs k (by omega) s hs]
    exact Finset.sum_congr rfl (fun g _ => ih (by omega) _ (tau_lt s g))

/-- The coefficients of the annihilating polynomial. -/
def pc : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => -8
  | 4 => 14
  | 5 => -8
  | 6 => 1
  | _ => 0

theorem chk_ann : ∀ s < 86, ∑ k ∈ range 7, pc k * (vt k s : ℤ) = 0 := by
  decide +kernel

theorem ann : ∀ (m s : ℕ), s < 86 → ∑ k ∈ range 7, pc k * (acc s (m + k) : ℤ) = 0 := by
  intro m
  induction m with
  | zero =>
    intro s hs
    rw [Finset.sum_congr rfl (fun k hk => by
      rw [zero_add, acc_vt k (by have := Finset.mem_range.mp hk; omega) s hs])]
    exact chk_ann s hs
  | succ m ih =>
    intro s hs
    have e : ∀ k, (acc s (m + 1 + k) : ℤ) = ∑ g ∈ range 125, (acc (tau s g) (m + k) : ℤ) := by
      intro k
      rw [show m + 1 + k = (m + k) + 1 by ring, acc_succ]
      push_cast
      rfl
    simp only [e, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero (fun g _ => ih (tau s g) (tau_lt s g))
theorem a_1 : a 1 = 0 :=
  (a_succ 0).trans ((acc_vt 0 (by norm_num) 0 (by norm_num)).trans (by decide))

theorem a_2 : a 2 = 0 :=
  (a_succ 1).trans ((acc_vt 1 (by norm_num) 0 (by norm_num)).trans (by decide))

theorem a_3 : a 3 = 0 :=
  (a_succ 2).trans ((acc_vt 2 (by norm_num) 0 (by norm_num)).trans (by decide))

theorem a_4 : a 4 = 5 :=
  (a_succ 3).trans ((acc_vt 3 (by norm_num) 0 (by norm_num)).trans (by decide))

theorem a_5 : a 5 = 24 :=
  (a_succ 4).trans ((acc_vt 4 (by norm_num) 0 (by norm_num)).trans (by decide))

theorem a_6 : a 6 = 142 :=
  (a_succ 5).trans ((acc_vt 5 (by norm_num) 0 (by norm_num)).trans (by decide))

theorem rec_a (j : ℕ) : (a (j + 7) : ℤ) - 8 * (a (j + 6) : ℤ) + 14 * (a (j + 5) : ℤ) - 8 * (a (j + 4) : ℤ) + (a (j + 3) : ℤ) = 0 := by
  have h := ann j 0 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pc, zero_add, add_zero, zero_mul] at h
  simp only [← a_succ, add_assoc, Nat.reduceAdd] at h
  linear_combination h

theorem rec_q (j : ℕ) : (a (j + 7) : ℚ) - 8 * (a (j + 6) : ℚ) + 14 * (a (j + 5) : ℚ) - 8 * (a (j + 4) : ℚ) + (a (j + 3) : ℚ) = 0 := by
  exact_mod_cast rec_a j

theorem rec_b (j : ℕ) (hj : 3 ≤ j) : (a (j + 4) : ℝ) - 8 * (a (j + 3) : ℝ) + 14 * (a (j + 2) : ℝ) - 8 * (a (j + 1) : ℝ) + (a j : ℝ) = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 3 := ⟨j - 3, by omega⟩
  have h := rec_a i
  simp only [add_assoc, Nat.reduceAdd]
  exact_mod_cast h

open PowerSeries in
theorem gen_fun :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((1 - X) ^ 2 * (1 - 6 * X + X ^ 2)) = X ^ 4 * (5 - 16 * X + 20 * X ^ 2) := by
  set F : ℕ → ℚ := fun n => if n = 0 then (0 : ℚ) else (a n : ℚ) with hF
  have hQ : (C 1 * X ^ 0 - C 8 * X ^ 1 + C 14 * X ^ 2 - C 8 * X ^ 3 + C 1 * X ^ 4 : ℚ⟦X⟧) = ((1 - X) ^ 2 * (1 - 6 * X + X ^ 2)) := by
    simp only [map_one, map_ofNat, pow_zero, pow_one, mul_one, one_mul] <;> ring
  have hN : (C 5 * X ^ 4 - C 16 * X ^ 5 + C 20 * X ^ 6 : ℚ⟦X⟧) = X ^ 4 * (5 - 16 * X + 20 * X ^ 2) := by
    simp only [map_one, map_ofNat, pow_zero, pow_one, mul_one, one_mul] <;> ring
  rw [← hQ, ← hN]
  have key : PowerSeries.mk F * (C 1 * X ^ 0 - C 8 * X ^ 1 + C 14 * X ^ 2 - C 8 * X ^ 3 + C 1 * X ^ 4) =
      C 1 * (PowerSeries.mk F * X ^ 0) - C 8 * (PowerSeries.mk F * X ^ 1) + C 14 * (PowerSeries.mk F * X ^ 2) - C 8 * (PowerSeries.mk F * X ^ 3) + C 1 * (PowerSeries.mk F * X ^ 4) := by
    ring
  rw [key]
  ext k
  simp only [map_sub, map_add, coeff_C_mul_X_pow]
  simp only [coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  by_cases hk : k < 7
  · interval_cases k <;> norm_num [hF, a_1, a_2, a_3, a_4, a_5, a_6]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 7 := ⟨k - 7, by omega⟩
    have hr := rec_q j
    simp only [show 0 ≤ j + 7 by omega,
      show j + 7 - 0 = j + 7 by omega,
      show ¬ (j + 7 = 0) by omega,
      show 1 ≤ j + 7 by omega,
      show j + 7 - 1 = j + 6 by omega,
      show ¬ (j + 6 = 0) by omega,
      show 2 ≤ j + 7 by omega,
      show j + 7 - 2 = j + 5 by omega,
      show ¬ (j + 5 = 0) by omega,
      show 3 ≤ j + 7 by omega,
      show j + 7 - 3 = j + 4 by omega,
      show ¬ (j + 4 = 0) by omega,
      show 4 ≤ j + 7 by omega,
      show j + 7 - 4 = j + 3 by omega,
      show ¬ (j + 3 = 0) by omega,
      show ¬ (j + 7 = 4) by omega,
      show ¬ (j + 7 = 5) by omega,
      show ¬ (j + 7 = 6) by omega,
      if_true, if_false, hF]
    linear_combination hr

/-- The numerator of the closed form. -/
noncomputable def G (n : ℕ) : ℝ :=
  408 + Real.sqrt 2 * ((10041 - 7100 * Real.sqrt 2) * (3 + 2 * Real.sqrt 2) ^ n -
    (3 - 2 * Real.sqrt 2) ^ n * (10041 + 7100 * Real.sqrt 2)) - 72 * (1 + n)

theorem hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem G_rec (j : ℕ) : G (j + 4) = 8 * G (j + 3) - 14 * G (j + 2) + 8 * G (j + 1) - G j := by
  unfold G
  push_cast
  simp only [pow_add]
  generalize (3 + 2 * Real.sqrt 2) ^ j = Y0
  generalize (3 - 2 * Real.sqrt 2) ^ j = Y1
  linear_combination (Y0 * ((160656 : ℝ) * Real.sqrt 2 + (207712 : ℝ) * Real.sqrt 2 ^ 2 + (-66544 : ℝ) * Real.sqrt 2 ^ 3 + (-113600 : ℝ) * Real.sqrt 2 ^ 4) + Y1 * ((-160656 : ℝ) * Real.sqrt 2 + (207712 : ℝ) * Real.sqrt 2 ^ 2 + (66544 : ℝ) * Real.sqrt 2 ^ 3 + (-113600 : ℝ) * Real.sqrt 2 ^ 4)) * hs

theorem G_3 : G 3 = 32 * (a 3 : ℝ) := by
  rw [a_3]
  unfold G
  push_cast
  linear_combination ((-60 : ℝ) + (-350544 : ℝ) * Real.sqrt 2 ^ 2) * hs

theorem G_4 : G 4 = 32 * (a 4 : ℝ) := by
  rw [a_4]
  unfold G
  push_cast
  linear_combination ((56 : ℝ) + (-1593728 : ℝ) * Real.sqrt 2 ^ 2 + (-227200 : ℝ) * Real.sqrt 2 ^ 4) * hs

theorem G_5 : G 5 = 32 * (a 5 : ℝ) := by
  rw [a_5]
  unfold G
  push_cast
  linear_combination ((396 : ℝ) + (-6407712 : ℝ) * Real.sqrt 2 ^ 2 + (-2765376 : ℝ) * Real.sqrt 2 ^ 4) * hs

theorem G_6 : G 6 = 32 * (a 6 : ℝ) := by
  rw [a_6]
  unfold G
  push_cast
  linear_combination ((2320 : ℝ) + (-24102496 : ℝ) * Real.sqrt 2 ^ 2 + (-20922368 : ℝ) * Real.sqrt 2 ^ 4 + (-908800 : ℝ) * Real.sqrt 2 ^ 6) * hs

theorem G_eq : ∀ n, 3 ≤ n → G n = 32 * (a n : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hlt : n < 7
    · interval_cases n <;> first | exact G_3 | exact G_4 | exact G_5 | exact G_6
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 4 := ⟨n - 4, by omega⟩
      rw [G_rec j, ih (j + 3) (by omega) (by omega), ih (j + 2) (by omega) (by omega), ih (j + 1) (by omega) (by omega), ih j (by omega) (by omega)]
      have hr := rec_b j (by omega)
      linear_combination (-(32)) * hr

theorem closed : ∀ n : ℕ, 2 < n → (a n : ℝ) =
      (408 + Real.sqrt 2 * ((10041 - 7100 * Real.sqrt 2) * (3 + 2 * Real.sqrt 2) ^ n -
        (3 - 2 * Real.sqrt 2) ^ n * (10041 + 7100 * Real.sqrt 2)) - 72 * (1 + n)) / 32 := by
  intro n hn
  have h := G_eq n (by omega)
  unfold G at h
  rw [eq_div_iff (by positivity)]
  linear_combination -h


end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a221788.main :=
  ⟨OMA.Helpers.gen_fun, OMA.Helpers.closed⟩
