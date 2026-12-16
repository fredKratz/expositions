import OMAStatements.S_oeis_a221764

/-!
Proof of Barker's g.f. and closed form for A221764.

Arrays of moves. A valid map `m` is the same as an array `dirOf m` giving the move (an index into
the offset tables `offS`, `offT`) of every cell, read by rows (the scan); every move stays inside
the array (`good_dirOf`, `valid_mapD`, `occ_dirOf`, `occ_mapD`). The occupancy of a cell in scan
row `s` only depends on the rows `s - 1`, `s`, `s + 1` of moves (`occD_arr`), through the
arrivals inside the row and the arrivals from its neighbours (`arr`). The row data are packed in
`INFO` and checked against the definitions (`info_ok`). Bad pairs of moves (2-loops and left turns) occur inside a row or between consecutive rows, so they are checked by the flag `rowTurn` and the bit `compat` of the edge codes (`nobad_dirOf`, `nobad_mapD`).

The automaton. For an array with `m + 1` scan rows, a tail is the code of its last row together with
the edge code `u` with the row before it (`EB` if none). The sets of tails reachable with a given
word of occupancy rows are the 25 lists `tails s` of a deterministic automaton (`tau`, state
25 is dead), the subset construction of the nondeterministic step: soundness (`sound`) and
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

open OMA.S_oeis_a221764 Finset

/-! ### Moves, rows and their codes -/

/-- A row of the scan: the move of each of its 3 cells, as an index into `offS`, `offT`. -/
abbrev Row := Fin 3 → Fin 4

/-- A row of an occupancy array, with entries at most 4. -/
abbrev Lt := Fin 3 → Fin 5

/-- Offsets of the moves along the scan (from one row of the scan to the next). -/
def offS : Fin 4 → ℤ := ![0, 0, 1, -1]

/-- Offsets of the moves inside a row of the scan. -/
def offT : Fin 4 → ℤ := ![1, -1, 0, 0]

/-- The offset (row offset, column offset) of a move, as in the statement. -/
def mvp (k : Fin 4) : ℤ × ℤ := (offS k, offT k)

theorem offS_cases : ∀ k : Fin 4, offS k = -1 ∨ offS k = 0 ∨ offS k = 1 := by decide

/-- The index of a move, from its offset. -/
def mcode (p : ℤ × ℤ) : Fin 4 :=
  if p = (0, 1) then 0 else if p = (0, -1) then 1 else if p = (1, 0) then 2 else 3

theorem mvp_mcode : ∀ p ∈ Moves, mvp (mcode p) = p := by decide

theorem mvp_mem : ∀ k : Fin 4, mvp k ∈ Moves := by decide

/-- The index of a cell along the scan. -/
def cS {n : ℕ} (c : Cell n) : Fin n := c.1

/-- The position of a cell inside its row of the scan. -/
def cT {n : ℕ} (c : Cell n) : Fin 3 := c.2

/-- The cell with scan index `s` and position `t`. -/
def mk {n : ℕ} (s : Fin n) (t : Fin 3) : Cell n := (s, t)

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
    (dr c d, dc c d) = ((cS d : ℤ) - cS c, (cT d : ℤ) - cT c) := rfl

theorem sum_cell {n : ℕ} (f : Cell n → ℕ) :
    ∑ c, f c = ∑ s : Fin n, ∑ t : Fin 3, f (mk s t) := by
  rw [Fintype.sum_prod_type]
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
  1439037071727695878875422534750666331147171779612284796272346379368000609199859886651845934949468058941472939988063306425870134488886331375137650208331799841767453509406147481464413431129255889625402715535755409603773049964762889321586656275614064284237070242830024726434209939297056910067539099116154610464141459114903110382512079790506120353927647421898688812733696466481236228267105167872876781847405106091528552740261303246248893889591740512638865442437282898518648818249987946516207537008569722278478001479066520540099029384523683294791352139695084840780203879398167716441682673378410981490760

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

theorem arr_bnd : ∀ r : Row, ∀ t : Fin 3, arr 0 r t ≤ 2 ∧ arr (-1) r t ≤ 1 ∧
    arr 1 r t ≤ 1 := by
  decide +kernel

/-- `compat` on codes: bit `64 c + x`. -/
def COMPATN : ℕ :=
  1044388881413152506657782849892189008283870496040604933355632356986318541533201532499620042525778993418746294623121347164037524382662972114825694977509386556720361400991405509005227664998827761930831127103238815144492204587928415138855853091973233325237532395909802995540424970425675458220920188740612291485241146089554900330135086863043540328019556870502301926979452861275957498169566660659664632618943882152787580365817889947491175516622800749893717599342403147168327470290296539154324647940916459858731119561140265834370255968664524611055300504231649851260976303486526671615500521645603783737382860537500115233702008627959982427496694720814211516616326399575602499397056118787140577926722386177209072067272910153929650049366340218479182449465721380106713519022323543443085009815154572693603188910232812835544607358199001841645250145411246254658706947128574920113512811828528436013716316025446188868281089140562198955401643100687662517802263285043635230290663001842790076337056244787918295312557083006636670177114358500393604855524262725527855975601159591222773750955033407394154319806983752702789080286018840147840923979312037035940412908255884696251193106188073865165364451334305502819736862622316537611453205605603714923713527807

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
  have e1 : (if h : s.val = 0 then 0 else arr (-1) (D ⟨s.val - 1, by omega⟩) t) ≤ 1 := by
    split_ifs
    · omega
    · exact (arr_bnd _ t).2.1
  have e2 : (if h : s.val + 1 < n then arr 1 (D ⟨s.val + 1, h⟩) t else 0) ≤ 1 := by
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

/-- The tails of the 25 live states. -/
def TS : List (List ℕ) :=
  [[524288, 1048577, 1572866, 2097155, 2621444, 3145733, 3670022, 4194311, 4718600, 5242889, 5767178, 6291467, 6815756, 7340045, 7864334, 8388623, 8912912, 9437201, 9961490, 10485779, 11010068, 11534357, 12058646, 12582935, 13107224, 13631513, 14155802, 14680091, 15204380, 15728669, 16252958, 16777247, 17301536, 17825825, 18350114, 18874403, 19398692, 19922981, 20447270, 20971559, 21495848, 22020137, 22544426, 23068715, 23593004, 24117293, 24641582, 25165871, 25690160, 26214449, 26738738, 27263027, 27787316, 28311605, 28835894, 29360183, 29884472, 30408761, 30933050, 31457339, 31981628, 32505917, 33030206, 33554495],
   [8388688, 8912977, 9437266, 10485844, 11010133, 11534422, 12583000, 13107289, 13631578, 15208542, 15732831, 16777312, 17301601, 17825890, 18874468, 19398757, 19923046, 20971624, 21495913, 22020202, 23597166, 24121455],
   [9962067, 12059223, 14156379, 18350691, 20447847, 22545003],
   [14684252, 15208541, 15732830, 23072876, 23597165, 24121454],
   [16257631, 24646255],
   [8912978, 9437267, 11010134, 11534423, 13107290, 13631579, 17301602, 17825891, 19398758, 19923047, 21495914, 22020203],
   [10485852, 11010141, 11534430, 12583008, 13107297, 13631586, 18874476, 19398765, 19923054, 20971632, 21495921, 22020210],
   [12059231, 14156387, 20447855, 22545011],
   [11010142, 11534431, 13107298, 13631587, 19398766, 19923055, 21495922, 22020211],
   [524290, 1048579, 2621446, 3145735, 4718602, 5242891, 8912914, 9437203, 11010070, 11534359, 12059231, 13107226, 13631515, 14156387, 15208542, 15732831, 17301538, 17825827, 19398694, 19922983, 20447855, 21495850, 22020139, 22545011, 23597166, 24121455],
   [6819854, 7344143, 15208478, 15732767, 23597102, 24121391],
   [0, 524289, 1048578, 2097156, 2621445, 3145734, 4194312, 4718601, 5242890, 8388624, 8912913, 9437202, 10485780, 11010069, 11534358, 12582936, 13107225, 13631514, 16777248, 17301537, 17825826, 18874404, 19398693, 19922982, 20971560, 21495849, 22020138],
   [1573379, 3670535, 5767691, 9962003, 12059159, 14156315, 18350627, 20447783, 22544939],
   [8388688, 8912977, 9437266, 10485844, 11010133, 11534422, 12583000, 13107289, 13631578, 16777312, 17301601, 17825890, 18874468, 19398757, 19923046, 20971624, 21495913, 22020202],
   [8388688, 8912977, 9437266, 10485844, 11010133, 11534422, 12059231, 12583000, 13107289, 13631578, 14156387, 16777312, 17301601, 17825890, 18874468, 19398757, 19923046, 20447855, 20971624, 21495913, 22020202, 22545011],
   [524290, 1048579, 2621446, 3145735, 4718602, 5242891, 8912914, 9437203, 11010070, 11534359, 13107226, 13631515, 15208542, 15732831, 17301538, 17825827, 19398694, 19922983, 21495850, 22020139, 23597166, 24121455],
   [0, 524289, 1048578, 2097156, 2621445, 3145734, 4194312, 4718601, 5242890, 8388624, 8912913, 9437202, 10485780, 11010069, 11534358, 12582936, 13107225, 13631514, 14684252, 15208541, 15732830, 16777248, 17301537, 17825826, 18874404, 19398693, 19922982, 20971560, 21495849, 22020138, 23072876, 23597165, 24121454],
   [1573379, 3670535, 5767691, 9962003, 12059159, 14156315, 16257631, 18350627, 20447783, 22544939, 24646255],
   [6295564, 6819853, 7344142, 14684188, 15208477, 15732766, 23072812, 23597101, 24121390],
   [7868943, 16257567, 24646191],
   [15208542, 15732831, 23597166, 24121455],
   [0, 524289, 1048578, 2097156, 2621445, 3145734, 4194312, 4718601, 5242890, 6819854, 7344143, 8388624, 8912913, 9437202, 10485780, 11010069, 11534358, 12582936, 13107225, 13631514, 15208478, 15732767, 16777248, 17301537, 17825826, 18874404, 19398693, 19922982, 20971560, 21495849, 22020138, 23597102, 24121391],
   [524290, 1048579, 2621446, 3145735, 4718602, 5242891, 8388688, 8912914, 8912977, 9437203, 9437266, 10485844, 11010070, 11010133, 11534359, 11534422, 12059231, 12583000, 13107226, 13107289, 13631515, 13631578, 14156387, 15208542, 15732831, 16777312, 17301538, 17301601, 17825827, 17825890, 18874468, 19398694, 19398757, 19922983, 19923046, 20447855, 20971624, 21495850, 21495913, 22020139, 22020202, 22545011, 23597166, 24121455],
   [524290, 1048579, 2621446, 3145735, 4718602, 5242891, 8388688, 8912914, 8912977, 9437203, 9437266, 10485844, 11010070, 11010133, 11534359, 11534422, 12583000, 13107226, 13107289, 13631515, 13631578, 15208542, 15732831, 16777312, 17301538, 17301601, 17825827, 17825890, 18874468, 19398694, 19398757, 19922983, 19923046, 20971624, 21495850, 21495913, 22020139, 22020202, 23597166, 24121455],
   [6819854, 7344143, 14684252, 15208478, 15208541, 15732767, 15732830, 23072876, 23597102, 23597165, 24121391, 24121454]]

/-- The tails of the state `s` (none for the dead state 25). -/
def tails (s : ℕ) : List ℕ := if s < 25 then TS.getD s [] else []

/-- The transitions, packed in base `2 ^ 5`: the state reached from `s` on the letter `g` is the
digit `125 s + g`. -/
def TAU : ℕ :=
  316417550760100785657988079087578735481005010986269564763440665813367901911724148888196691064833164284382477008346429222043254017489716774748467231203913980443262107319430898437523679954421431190244901965116254450786876030060374615652936474891479307656581776127620991241333016248659980420281287230975720732834380321723749457342205133845835223187743601882437315099865494499322369658672097669686654556748870062781492969386586411128561311572040817367810058524506402101083125974344891333878108349568971039469305930606048885569850026115539367261874560441462397696076117582513344920525381033223896653344879575400473172553400839124760235491104998923796062066625693149564876695637258300789117193707973956242304648887954278190346225953090287183461938280612520607307707134960306534113865356417346569300759139786618828880224830005745623108967528870780032920170658266348231939434343808215821232946620056634436691910225717256726928189665756880970257557145243960008566857130574374259286567129929091622586072203990788280774531030626550902723344014162660808831022798939625989524638303430644362891185018162078647686717709550406357312426903945338133156409892639831501698594399461012723868357330279475309009041163906791843786385949897943725608188277069429443150791832299404909149468586322175381489690328481975051606508029651210714383255872084155913918093229882592321430282260017878650272993501179456583168141256247864173790588836926691252011287765880008884356469237714745720920034735858420634936784962561860255172735884379935636883291009511482471934406135879909775077103695819724395787552071732905781320914634560892066132694591758954294050469792688900346388240648593745746411682513596386642159058012061595587397471875064309058713603394713210066256912963672427143315271030082911564405041949255497324404650325465754353433062690433946983718269139440538026203082178716346180815276711540814580113419400693353234391467596921564485777899584589372958782841245140052553880713888986137837564489359049537419883810604178221426987184481766189295001643600983214787907928426924547064301471524522900443984105731060199147771209588261932277072349269059640668094960624810972347151043731172380444009144493364070110344777980634649055638454887550559496593343639529458410639120944973825689091406904752289303179323828256855245808735161408878685640283095531261671049317557736011435239643731994404355242068766906315612210934184896706322794758099173810338636066372593269969437449655298922519146655652042167116306793234395744866430142237864924413293051914427451628448461591437884263427524567087712457116611383279706083077121449408028437107454132118962535455496871766762968230708898181351319271608346941865226255288511041250262781541805767225616046021938767991552121982700177208084781129712712070465288231527301149376989494452262295067760648188721075779790676312268028951631281726240359635475511608898294419463958336731940848812081617470793767943965749869660603296402747358248053606439582919261322496013636494347746591943496718738927768209039262267170239169893844082504313643360278040439052276927434515605409266543547375174437581226622684191177394919231222616942548883418415883054122855338950340981068716088019458624213611441427935294442358102528178909528669923286459970685334783622263154764506663426258254729463863485912615005345261447910852304669280027188431240668245960077386367646089089643455306550350599355275349842588400840483499133043566130117911885253841126428086700212909260563289527995143521225180811606760910974898952763358176130431447060701811394439625840095730877941358072677864156688575017773865908058530531641757989140686038138321280109110795037479688668796140338211045885896236392815490342996369156910985368681066891827828671885646881580978896553909792584180656736712565500521545334342628293134636621837367685382858077247856564847707838104382147813108316067597827039245352217334228005810446873962100648269949925796759132595928567973289762054151286534950013425287937349231160760680490172956969251726805941824034052598180625359865243547413104352093480131490193930709015853160984927335784688437084140206886793190256158092515070182482882667042237634711891221571966547306365921155936134455184304377197583109781630340414258052495575913354546875614810617360050727998077080665660612927340135213667196075710432182955102990573495520671913384019793140460577833417886160698757486044236879263230858829228514564193549695794227602906867951489997695474566735971606602920599659082491477098223283994959696134775664138235684553799521691292199308564690086062946456616594918982661345289132387921364604368426473620998678521255080611879597799007715638787615614447015996856815372162365836088948057954027126762953185331029944362031639224516488212787971076450088

/-- The transition of the automaton (25 is the dead state). -/
def tau (s g : ℕ) : ℕ := if s < 25 ∧ g < 125 then TAU / 2 ^ (5 * (125 * s + g)) % 2 ^ 5 else 25

/-- The witnesses of the backward check: for the state `s`, the letter `g` and the `k`-th tail of
`tau s g`, the index of a tail of `s` it comes from. -/
def WT : List (List (List ℕ)) :=
  [[[42, 42, 42, 42, 42, 42, 42, 42], [], [], [], [], [40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40], [40, 40, 40, 40], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34], [], [], [], [], [32, 32, 32, 32, 32, 32, 32, 32, 32, 34, 34, 32, 32, 32, 32, 32, 32, 32, 32, 32, 34, 34], [32, 32, 32, 32, 32, 32], [], [], [], [32, 32, 32, 32, 32, 32], [32, 32]],
   [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [19, 19, 19, 19, 19, 19, 19, 19], [21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [], [], [], [17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 17, 10, 10, 17, 21, 21, 10, 10, 10, 10, 17, 10, 10, 17, 21, 21], [], [], [], [], [10, 10, 10, 10, 10, 10], [], [], [], [], [], [], [], [], [], [], [], [], [], [13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [], [], [], [], [11, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 11, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13], [11, 11, 11, 11, 11, 11], [], [], [], [11, 11, 11, 11, 11, 11], [11, 11]],
   [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [4, 4, 4, 4, 4, 4, 5, 4, 4, 4, 5, 4, 4, 4, 4, 4, 4, 5, 4, 4, 4, 5], [4, 4, 4, 4, 4, 4], [], [], [], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3], [], [], [], [3, 3, 3, 3, 3, 3], [3, 3]],
   [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [], [], [], [], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 2, 2, 2, 2, 2, 2, 5, 5], [], [], [], [], [2, 2, 2, 2, 2, 2]],
   [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0]],
   [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [11, 11, 11, 11, 11, 11, 11, 11], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [], [], [], [], [7, 7, 7, 7]],
   [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [11, 11, 11, 11, 11, 11, 11, 11], [], [], [], [], [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [9, 9, 9, 9]],
   [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 3], [2, 2, 2, 2, 2, 2], [], [], [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
   [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [7, 7, 7, 7, 7, 7, 7, 7]],
   [[], [22, 22, 22, 22, 22, 22, 22, 22], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [], [], [], [23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [15, 15, 15, 15, 15, 15, 20, 15, 20, 15, 20, 20, 15, 20, 15, 20, 23, 20, 15, 20, 15, 20, 23, 17, 17, 20, 15, 20, 15, 20, 20, 15, 20, 15, 20, 23, 20, 15, 20, 15, 20, 23, 17, 17], [20, 20, 20, 20, 20, 20], [], [], [], [10, 10, 10, 10, 10, 10, 10, 10, 10, 15, 15, 10, 10, 10, 10, 10, 10, 10, 10, 10, 15, 15, 10, 10, 10, 10, 10, 10, 10, 10, 10, 15, 15], [10, 10, 10, 10, 10, 10, 10, 10, 10]],
   [[], [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [], [], [], [], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 3, 3, 3, 3, 3, 3, 5, 5], [], [], [], [], [3, 3, 3, 3, 3, 3]],
   [[26, 26, 26, 26, 26, 26, 26, 26], [], [], [], [], [24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24], [24, 24, 24, 24], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [], [], [], [], [18, 18, 18, 18, 18, 18, 18, 18, 18, 20, 20, 18, 18, 18, 18, 18, 18, 18, 18, 18, 20, 20], [18, 18, 18, 18, 18, 18], [], [], [], [18, 18, 18, 18, 18, 18], [18, 18]],
   [[8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [7, 7, 7, 7, 7, 7, 8, 7, 7, 7, 8, 7, 7, 7, 7, 7, 7, 8, 7, 7, 7, 8], [7, 7, 7, 7, 7, 7], [], [], [], [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4, 4, 4, 4], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6], [], [], [], [6, 6, 6, 6, 6, 6], [6, 6]],
   [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [17, 17, 17, 17, 17, 17, 17, 17], [], [], [], [], [15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [15, 15, 15, 15], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [], [], [], [], [9, 9, 9, 9, 9, 9, 9, 9, 9, 11, 11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 11, 11], [9, 9, 9, 9, 9, 9], [], [], [], [9, 9, 9, 9, 9, 9], [9, 9]],
   [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [20, 20, 20, 20, 20, 20, 20, 20], [], [], [], [], [18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [17, 17, 17, 17, 17, 17, 18, 17, 17, 17, 18, 17, 17, 17, 17, 17, 17, 18, 17, 17, 17, 18], [17, 17, 17, 17, 17, 17], [], [], [], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6], [], [], [], [], [], [], [], [], [], [], [], [], [13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [], [], [], [], [11, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 11, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13], [11, 11, 11, 11, 11, 11], [], [], [], [11, 11, 11, 11, 11, 11], [11, 11]],
   [[], [19, 19, 19, 19, 19, 19, 19, 19], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [], [], [], [], [13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 15, 15, 13, 13, 13, 13, 13, 13, 15, 15], [], [], [], [], [13, 13, 13, 13, 13, 13]],
   [[29, 29, 29, 29, 29, 29, 29, 29], [], [], [], [], [27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [27, 27, 27, 27], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [], [], [], [], [20, 20, 20, 20, 20, 20, 21, 20, 21, 20, 21, 21, 20, 21, 20, 21, 21, 20, 21, 20, 21, 23, 23, 21, 20, 21, 20, 21, 21, 20, 21, 20, 21, 21, 20, 21, 20, 21, 23, 23], [21, 21, 21, 21, 21, 21], [], [], [], [20, 20, 21, 20, 21, 20, 21, 21, 20, 21, 20, 21], [21, 21]],
   [[9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [8, 8, 8, 8, 8, 8, 9, 8, 8, 8, 9, 8, 8, 8, 8, 8, 8, 9, 8, 8, 8, 9], [8, 8, 8, 8, 8, 8], [], [], [], [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4, 4, 4, 4], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [7, 7, 7, 7, 7, 7], [], [], [], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7], [6, 6, 6, 6, 6, 6, 7, 6, 6, 6, 7], [], [], [], [6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6]],
   [[8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [], [], [], [], [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 8, 8, 5, 5, 5, 5, 5, 5, 8, 8], [], [], [], [], [5, 5, 5, 5, 5, 5]],
   [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [], [], [], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 2], [], [], [], [1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1]],
   [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [], [], [], [], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3], [], [], [], [], [1, 1, 1, 1, 1, 1]],
   [[30, 30, 30, 30, 30, 30, 30, 30], [32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [], [], [], [28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28], [21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 28, 21, 21, 28, 32, 32, 21, 21, 21, 21, 28, 21, 21, 28, 32, 32], [], [], [], [], [21, 21, 21, 21, 21, 21], [], [], [], [], [], [], [], [], [], [], [], [], [], [24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24], [], [], [], [], [22, 22, 22, 22, 22, 22, 22, 22, 22, 24, 24, 22, 22, 22, 22, 22, 22, 22, 22, 22, 24, 24], [22, 22, 22, 22, 22, 22], [], [], [], [22, 22, 22, 22, 22, 22], [22, 22]],
   [[], [39, 39, 39, 39, 39, 39, 39, 39], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [40, 40, 40, 40, 40, 40, 40, 40], [28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28], [], [], [], [36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36], [24, 24, 24, 24, 24, 24, 35, 24, 35, 24, 35, 35, 24, 35, 24, 35, 36, 35, 24, 35, 24, 35, 36, 28, 28, 35, 24, 35, 24, 35, 35, 24, 35, 24, 35, 36, 35, 24, 35, 24, 35, 36, 28, 28], [35, 35, 35, 35, 35, 35], [], [], [], [16, 16, 16, 16, 16, 16, 16, 16, 16, 24, 24, 16, 16, 16, 16, 16, 16, 16, 16, 16, 24, 24, 16, 16, 16, 16, 16, 16, 16, 16, 16, 24, 24], [16, 16, 16, 16, 16, 16, 16, 16, 16], [], [], [], [], [], [], [], [], [], [], [], [], [29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29], [], [], [], [], [25, 25, 25, 25, 25, 25, 25, 25, 25, 29, 29, 25, 25, 25, 25, 25, 25, 25, 25, 25, 29, 29], [25, 25, 25, 25, 25, 25], [], [], [], [25, 25, 25, 25, 25, 25], [25, 25]],
   [[], [36, 36, 36, 36, 36, 36, 36, 36], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [37, 37, 37, 37, 37, 37, 37, 37], [26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26], [], [], [], [33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33], [22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 33, 22, 22, 33, 26, 26, 22, 22, 22, 22, 33, 22, 22, 33, 26, 26], [], [], [], [], [22, 22, 22, 22, 22, 22], [], [], [], [], [], [], [], [], [], [], [], [], [], [27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [], [], [], [], [23, 23, 23, 23, 23, 23, 23, 23, 23, 27, 27, 23, 23, 23, 23, 23, 23, 23, 23, 23, 27, 27], [23, 23, 23, 23, 23, 23], [], [], [], [23, 23, 23, 23, 23, 23], [23, 23]],
   [[], [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [], [], [], [], [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 10, 10, 5, 5, 5, 5, 5, 5, 10, 10], [], [], [], [], [5, 5, 5, 5, 5, 5], [], [], [], [], [], [], [], [], [], [], [], [], [], [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [], [], [], [], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 11, 11, 6, 6, 6, 6, 6, 6, 11, 11], [], [], [], [], [6, 6, 6, 6, 6, 6]]]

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

theorem chk_fwd : ∀ s < 25, ∀ t ∈ tails s, ∀ x < 64,
    gF (t / 524289) (t % 524289) (ecF (t / 524289) x) ≠ 125 →
    tc x (ecF (t / 524289) x) ∈ tails (tau s (gF (t / 524289) (t % 524289) (ecF (t / 524289) x))) := by
  decide +kernel

theorem chk_bwd : ∀ s < 25, ∀ g < 125, ∀ k < (tails (tau s g)).length,
    wit s g k < (tails s).length ∧ (tails (tau s g)).getD k 0 / 524289 < 64 ∧
    gF ((tails s).getD (wit s g k) 0 / 524289) ((tails s).getD (wit s g k) 0 % 524289)
      (ecF ((tails s).getD (wit s g k) 0 / 524289) ((tails (tau s g)).getD k 0 / 524289)) = g ∧
    (tails (tau s g)).getD k 0 % 524289 =
      ecF ((tails s).getD (wit s g k) 0 / 524289) ((tails (tau s g)).getD k 0 / 524289) := by
  decide +kernel

theorem lt_of_mem {s t : ℕ} (h : t ∈ tails s) : s < 25 := by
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
      have : tau (runFrom 0 m β0) γ = 25 := by
        unfold tau
        rw [if_neg (by omega)]
      rw [this] at hu
      exact absurd (lt_of_mem hu) (lt_irrefl _)
    have hs0 : runFrom 0 m β0 < 25 := by
      by_contra h
      have : tau (runFrom 0 m β0) γ = 25 := by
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

/-- The vectors `acc s k` for `k ≤ 7`, over the states `s ≤ 25`. -/
def VT : List (List ℕ) :=
  [[0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0],
   [3, 3, 5, 0, 4, 0, 1, 3, 0, 3, 0, 3, 5, 3, 5, 0, 3, 7, 0, 4, 0, 3, 5, 3, 0, 0],
   [16, 16, 31, 0, 22, 0, 4, 19, 0, 19, 0, 16, 31, 16, 31, 0, 16, 41, 0, 22, 0, 16, 31, 16, 0, 0],
   [92, 92, 182, 0, 126, 0, 23, 113, 0, 113, 0, 92, 182, 92, 182, 0, 92, 239, 0, 126, 0, 92, 182, 92, 0, 0],
   [536, 536, 1061, 0, 731, 0, 136, 661, 0, 661, 0, 536, 1061, 536, 1061, 0, 536, 1392, 0, 731, 0, 536, 1061, 536, 0, 0],
   [3125, 3125, 6183, 0, 4256, 0, 797, 3855, 0, 3855, 0, 3125, 6183, 3125, 6183, 0, 3125, 8111, 0, 4256, 0, 3125, 6183, 3125, 0, 0],
   [18216, 18216, 36035, 0, 24800, 0, 4652, 22471, 0, 22471, 0, 18216, 36035, 18216, 36035, 0, 18216, 47271, 0, 24800, 0, 18216, 36035, 18216, 0, 0],
   [106174, 106174, 210024, 0, 144538, 0, 27123, 130973, 0, 130973, 0, 106174, 210024, 106174, 210024, 0, 106174, 275511, 0, 144538, 0, 106174, 210024, 106174, 0, 0]]

def vt (k s : ℕ) : ℕ := (VT.getD k []).getD s 0

theorem chk_tau : ∀ s < 25, ∀ g < 125, TAU / 2 ^ (5 * (125 * s + g)) % 2 ^ 5 < 26 := by
  decide +kernel

theorem tau_lt (s g : ℕ) : tau s g < 26 := by
  unfold tau
  split_ifs with h
  · exact chk_tau s h.1 g h.2
  · norm_num

theorem chk_v0 : ∀ s < 26, vt 0 s = wf s := by
  decide +kernel

theorem chk_vs : ∀ k < 7, ∀ s < 26, vt (k + 1) s = ∑ g ∈ range 125, vt k (tau s g) := by
  decide +kernel

theorem acc_vt : ∀ k ≤ 7, ∀ s < 26, acc s k = vt k s := by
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
  | 0 => 1
  | 1 => -8
  | 2 => 14
  | 3 => -8
  | 4 => 1
  | _ => 0

theorem chk_ann : ∀ s < 26, ∑ k ∈ range 5, pc k * (vt k s : ℤ) = 0 := by
  decide +kernel

theorem ann : ∀ (m s : ℕ), s < 26 → ∑ k ∈ range 5, pc k * (acc s (m + k) : ℤ) = 0 := by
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

theorem a_2 : a 2 = 3 :=
  (a_succ 1).trans ((acc_vt 1 (by norm_num) 0 (by norm_num)).trans (by decide))

theorem a_3 : a 3 = 16 :=
  (a_succ 2).trans ((acc_vt 2 (by norm_num) 0 (by norm_num)).trans (by decide))

theorem a_4 : a 4 = 92 :=
  (a_succ 3).trans ((acc_vt 3 (by norm_num) 0 (by norm_num)).trans (by decide))

theorem rec_a (j : ℕ) : (a (j + 5) : ℤ) - 8 * (a (j + 4) : ℤ) + 14 * (a (j + 3) : ℤ) - 8 * (a (j + 2) : ℤ) + (a (j + 1) : ℤ) = 0 := by
  have h := ann j 0 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pc, zero_add, add_zero, zero_mul] at h
  simp only [← a_succ, add_assoc, Nat.reduceAdd] at h
  linear_combination h

theorem rec_q (j : ℕ) : (a (j + 5) : ℚ) - 8 * (a (j + 4) : ℚ) + 14 * (a (j + 3) : ℚ) - 8 * (a (j + 2) : ℚ) + (a (j + 1) : ℚ) = 0 := by
  exact_mod_cast rec_a j

theorem rec_b (j : ℕ) (hj : 1 ≤ j) : (a (j + 4) : ℝ) - 8 * (a (j + 3) : ℝ) + 14 * (a (j + 2) : ℝ) - 8 * (a (j + 1) : ℝ) + (a j : ℝ) = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h := rec_a i
  simp only [add_assoc, Nat.reduceAdd]
  exact_mod_cast h

open PowerSeries in
theorem gen_fun :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((1 - X) ^ 2 * (1 - 6 * X + X ^ 2)) = X ^ 2 * (3 - 8 * X + 6 * X ^ 2) := by
  set F : ℕ → ℚ := fun n => if n = 0 then (0 : ℚ) else (a n : ℚ) with hF
  have hQ : (C 1 * X ^ 0 - C 8 * X ^ 1 + C 14 * X ^ 2 - C 8 * X ^ 3 + C 1 * X ^ 4 : ℚ⟦X⟧) = ((1 - X) ^ 2 * (1 - 6 * X + X ^ 2)) := by
    simp only [map_one, map_ofNat, pow_zero, pow_one, mul_one, one_mul] <;> ring
  have hN : (C 3 * X ^ 2 - C 8 * X ^ 3 + C 6 * X ^ 4 : ℚ⟦X⟧) = X ^ 2 * (3 - 8 * X + 6 * X ^ 2) := by
    simp only [map_one, map_ofNat, pow_zero, pow_one, mul_one, one_mul] <;> ring
  rw [← hQ, ← hN]
  have key : PowerSeries.mk F * (C 1 * X ^ 0 - C 8 * X ^ 1 + C 14 * X ^ 2 - C 8 * X ^ 3 + C 1 * X ^ 4) =
      C 1 * (PowerSeries.mk F * X ^ 0) - C 8 * (PowerSeries.mk F * X ^ 1) + C 14 * (PowerSeries.mk F * X ^ 2) - C 8 * (PowerSeries.mk F * X ^ 3) + C 1 * (PowerSeries.mk F * X ^ 4) := by
    ring
  rw [key]
  ext k
  simp only [map_sub, map_add, coeff_C_mul_X_pow]
  simp only [coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  by_cases hk : k < 5
  · interval_cases k <;> norm_num [hF, a_1, a_2, a_3, a_4]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
    have hr := rec_q j
    simp only [show 0 ≤ j + 5 by omega,
      show j + 5 - 0 = j + 5 by omega,
      show ¬ (j + 5 = 0) by omega,
      show 1 ≤ j + 5 by omega,
      show j + 5 - 1 = j + 4 by omega,
      show ¬ (j + 4 = 0) by omega,
      show 2 ≤ j + 5 by omega,
      show j + 5 - 2 = j + 3 by omega,
      show ¬ (j + 3 = 0) by omega,
      show 3 ≤ j + 5 by omega,
      show j + 5 - 3 = j + 2 by omega,
      show ¬ (j + 2 = 0) by omega,
      show 4 ≤ j + 5 by omega,
      show j + 5 - 4 = j + 1 by omega,
      show ¬ (j + 1 = 0) by omega,
      show ¬ (j + 5 = 2) by omega,
      show ¬ (j + 5 = 3) by omega,
      show ¬ (j + 5 = 4) by omega,
      if_true, if_false, hF]
    linear_combination hr

/-- The numerator of the closed form. -/
noncomputable def G (n : ℕ) : ℝ :=
  40 + Real.sqrt 2 * ((81 - 56 * Real.sqrt 2) * (3 + 2 * Real.sqrt 2) ^ n -
    (3 - 2 * Real.sqrt 2) ^ n * (81 + 56 * Real.sqrt 2)) - 8 * (1 + n)

theorem hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem G_rec (j : ℕ) : G (j + 4) = 8 * G (j + 3) - 14 * G (j + 2) + 8 * G (j + 1) - G j := by
  unfold G
  push_cast
  simp only [pow_add]
  generalize (3 + 2 * Real.sqrt 2) ^ j = Y0
  generalize (3 - 2 * Real.sqrt 2) ^ j = Y1
  linear_combination (Y0 * ((1296 : ℝ) * Real.sqrt 2 + (1696 : ℝ) * Real.sqrt 2 ^ 2 + (-496 : ℝ) * Real.sqrt 2 ^ 3 + (-896 : ℝ) * Real.sqrt 2 ^ 4) + Y1 * ((-1296 : ℝ) * Real.sqrt 2 + (1696 : ℝ) * Real.sqrt 2 ^ 2 + (496 : ℝ) * Real.sqrt 2 ^ 3 + (-896 : ℝ) * Real.sqrt 2 ^ 4)) * hs

theorem G_1 : G 1 = 32 * (a 1 : ℝ) := by
  rw [a_1]
  unfold G
  push_cast
  linear_combination ((-12 : ℝ)) * hs

theorem G_2 : G 2 = 32 * (a 2 : ℝ) := by
  rw [a_2]
  unfold G
  push_cast
  linear_combination ((40 : ℝ) + (-448 : ℝ) * Real.sqrt 2 ^ 2) * hs

theorem G_3 : G 3 = 32 * (a 3 : ℝ) := by
  rw [a_3]
  unfold G
  push_cast
  linear_combination ((252 : ℝ) + (-2736 : ℝ) * Real.sqrt 2 ^ 2) * hs

theorem G_4 : G 4 = 32 * (a 4 : ℝ) := by
  rw [a_4]
  unfold G
  push_cast
  linear_combination ((1472 : ℝ) + (-12224 : ℝ) * Real.sqrt 2 ^ 2 + (-1792 : ℝ) * Real.sqrt 2 ^ 4) * hs

theorem G_eq : ∀ n, 1 ≤ n → G n = 32 * (a n : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hlt : n < 5
    · interval_cases n <;> first | exact G_1 | exact G_2 | exact G_3 | exact G_4
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 4 := ⟨n - 4, by omega⟩
      rw [G_rec j, ih (j + 3) (by omega) (by omega), ih (j + 2) (by omega) (by omega), ih (j + 1) (by omega) (by omega), ih j (by omega) (by omega)]
      have hr := rec_b j (by omega)
      linear_combination (-(32)) * hr

theorem closed : ∀ n : ℕ, 1 ≤ n → (a n : ℝ) =
      (40 + Real.sqrt 2 * ((81 - 56 * Real.sqrt 2) * (3 + 2 * Real.sqrt 2) ^ n -
        (3 - 2 * Real.sqrt 2) ^ n * (81 + 56 * Real.sqrt 2)) - 8 * (1 + n)) / 32 := by
  intro n hn
  have h := G_eq n (by omega)
  unfold G at h
  rw [eq_div_iff (by positivity)]
  linear_combination -h


end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a221764.main :=
  ⟨OMA.Helpers.gen_fun, OMA.Helpers.closed⟩
