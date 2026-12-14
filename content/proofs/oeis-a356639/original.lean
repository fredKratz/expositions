import OMAStatements.S_oeis_a356639
import Mathlib

open OMA.S_oeis_a356639

theorem AW_sInf (a s x : ℕ) (hax : a < x) (hp : (s + x ^ 2).Prime)
    (hmin : ∀ y, a < y → y < x → ¬ (s + y ^ 2).Prime) :
    sInf {y : ℕ | a < y ∧ (s + y ^ 2).Prime} = x := by
  have hmem : x ∈ {y : ℕ | a < y ∧ (s + y ^ 2).Prime} := ⟨hax, hp⟩
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨x, hmem⟩
  rintro y ⟨hy1, hy2⟩
  by_contra h
  exact hmin y hy1 (by omega) hy2

def AWchk (s : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | y, d :: ds => (decide (1 < d) && decide (d < s + y ^ 2) && (s + y ^ 2) % d == 0) && AWchk s (y + 1) ds

theorem AWchk_spec (s : ℕ) (ds : List ℕ) : ∀ y, AWchk s y ds = true →
    ∀ t, y ≤ t → t < y + ds.length → ¬ (s + t ^ 2).Prime := by
  induction ds with
  | nil => intro y _ t h1 h2; simp at h2; omega
  | cons d ds ih =>
    intro y h t h1 h2
    simp only [AWchk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨hd1, hd2⟩, hd3⟩, hrest⟩ := h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
    · intro hp
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd3) with h' | h' <;> omega
    · exact ih (y + 1) hrest t (by omega) (by simp at h2; omega)

theorem AW_step (a s x : ℕ) (ds : List ℕ) (hx : x = a + 1 + ds.length) (hp : (s + x ^ 2).Prime)
    (hc : AWchk s (a + 1) ds = true) : step (a, s) = (x, s + x ^ 2) := by
  have hmin : ∀ y, a < y → y < x → ¬ (s + y ^ 2).Prime :=
    fun y h1 h2 => AWchk_spec s ds (a + 1) hc y (by omega) (by omega)
  have e := AW_sInf a s x (by omega) hp hmin
  simp only [step, e]

def AWL : List ℕ := [1, 2, 6, 24, 36, 42, 48, 66, 78, 126, 138, 144, 162, 210, 264, 276, 288, 294, 336, 390, 420, 462, 498, 504, 510, 534, 540, 570, 618, 630, 642, 660, 690, 702, 744, 780, 840, 882, 906, 984, 1002, 1008, 1020, 1044, 1050, 1086, 1140, 1176, 1188, 1278, 1290, 1308, 1320, 1470, 1770, 1806, 1860, 1914]

set_option maxRecDepth 20000 in
theorem AW_st : st 0 = (1, 1) ∧ st 1 = (2, 5) ∧ st 2 = (6, 41) ∧ st 3 = (24, 617) ∧ st 4 = (36, 1913) ∧ st 5 = (42, 3677) ∧ st 6 = (48, 5981) ∧ st 7 = (66, 10337) ∧ st 8 = (78, 16421) ∧ st 9 = (126, 32297) ∧ st 10 = (138, 51341) ∧ st 11 = (144, 72077) ∧ st 12 = (162, 98321) ∧ st 13 = (210, 142421) ∧ st 14 = (264, 212117) ∧ st 15 = (276, 288293) ∧ st 16 = (288, 371237) ∧ st 17 = (294, 457673) ∧ st 18 = (336, 570569) ∧ st 19 = (390, 722669) ∧ st 20 = (420, 899069) ∧ st 21 = (462, 1112513) ∧ st 22 = (498, 1360517) ∧ st 23 = (504, 1614533) ∧ st 24 = (510, 1874633) ∧ st 25 = (534, 2159789) ∧ st 26 = (540, 2451389) ∧ st 27 = (570, 2776289) ∧ st 28 = (618, 3158213) ∧ st 29 = (630, 3555113) ∧ st 30 = (642, 3967277) ∧ st 31 = (660, 4402877) ∧ st 32 = (690, 4878977) ∧ st 33 = (702, 5371781) ∧ st 34 = (744, 5925317) ∧ st 35 = (780, 6533717) ∧ st 36 = (840, 7239317) ∧ st 37 = (882, 8017241) ∧ st 38 = (906, 8838077) ∧ st 39 = (984, 9806333) ∧ st 40 = (1002, 10810337) ∧ st 41 = (1008, 11826401) ∧ st 42 = (1020, 12866801) ∧ st 43 = (1044, 13956737) ∧ st 44 = (1050, 15059237) ∧ st 45 = (1086, 16238633) ∧ st 46 = (1140, 17538233) ∧ st 47 = (1176, 18921209) ∧ st 48 = (1188, 20332553) ∧ st 49 = (1278, 21965837) ∧ st 50 = (1290, 23629937) ∧ st 51 = (1308, 25340801) ∧ st 52 = (1320, 27083201) ∧ st 53 = (1470, 29244101) ∧ st 54 = (1770, 32377001) ∧ st 55 = (1806, 35638637) ∧ st 56 = (1860, 39098237) ∧ st 57 = (1914, 42761633) := by
  have h0 : st 0 = (1, 1) := rfl
  have h1 : st 1 = (2, 5) := by
    rw [show st 1 = step (st 0) from rfl, h0]
    exact AW_step 1 1 2 [] rfl (by norm_num) (by decide +kernel)
  have h2 : st 2 = (6, 41) := by
    rw [show st 2 = step (st 1) from rfl, h1]
    exact AW_step 2 5 6 [2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h3 : st 3 = (24, 617) := by
    rw [show st 3 = step (st 2) from rfl, h2]
    exact AW_step 6 41 24 [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h4 : st 4 = (36, 1913) := by
    rw [show st 4 = step (st 3) from rfl, h3]
    exact AW_step 24 617 36 [2, 3, 2, 3, 2, 37, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h5 : st 5 = (42, 3677) := by
    rw [show st 5 = step (st 4) from rfl, h4]
    exact AW_step 36 1913 42 [2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h6 : st 6 = (48, 5981) := by
    rw [show st 6 = step (st 5) from rfl, h5]
    exact AW_step 42 3677 48 [2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h7 : st 7 = (66, 10337) := by
    rw [show st 7 = step (st 6) from rfl, h6]
    exact AW_step 48 5981 66 [2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h8 : st 8 = (78, 16421) := by
    rw [show st 8 = step (st 7) from rfl, h7]
    exact AW_step 66 10337 78 [2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h9 : st 9 = (126, 32297) := by
    rw [show st 9 = step (st 8) from rfl, h8]
    exact AW_step 78 16421 126 [2, 3, 2, 3, 2, 17, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 31, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 23, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h10 : st 10 = (138, 51341) := by
    rw [show st 10 = step (st 9) from rfl, h9]
    exact AW_step 126 32297 138 [2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h11 : st 11 = (144, 72077) := by
    rw [show st 11 = step (st 10) from rfl, h10]
    exact AW_step 138 51341 144 [2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h12 : st 12 = (162, 98321) := by
    rw [show st 12 = step (st 11) from rfl, h11]
    exact AW_step 144 72077 162 [2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 67, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h13 : st 13 = (210, 142421) := by
    rw [show st 13 = step (st 12) from rfl, h12]
    exact AW_step 162 98321 210 [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 37, 2, 3, 2, 3, 2, 23, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h14 : st 14 = (264, 212117) := by
    rw [show st 14 = step (st 13) from rfl, h13]
    exact AW_step 210 142421 264 [2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 269, 2, 3, 2, 3, 2, 139, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h15 : st 15 = (276, 288293) := by
    rw [show st 15 = step (st 14) from rfl, h14]
    exact AW_step 264 212117 276 [2, 3, 2, 3, 2, 421, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h16 : st 16 = (288, 371237) := by
    rw [show st 16 = step (st 15) from rfl, h15]
    exact AW_step 276 288293 288 [2, 3, 2, 3, 2, 37, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h17 : st 17 = (294, 457673) := by
    rw [show st 17 = step (st 16) from rfl, h16]
    exact AW_step 288 371237 294 [2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h18 : st 18 = (336, 570569) := by
    rw [show st 18 = step (st 17) from rfl, h17]
    exact AW_step 294 457673 336 [2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 41, 2, 3, 2, 3, 2, 383, 2, 3, 2, 3, 2, 17, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h19 : st 19 = (390, 722669) := by
    rw [show st 19 = step (st 18) from rfl, h18]
    exact AW_step 336 570569 390 [2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 113, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 19, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h20 : st 20 = (420, 899069) := by
    rw [show st 20 = step (st 19) from rfl, h19]
    exact AW_step 390 722669 420 [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h21 : st 21 = (462, 1112513) := by
    rw [show st 21 = step (st 20) from rfl, h20]
    exact AW_step 420 899069 462 [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 23, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h22 : st 22 = (498, 1360517) := by
    rw [show st 22 = step (st 21) from rfl, h21]
    exact AW_step 462 1112513 498 [2, 3, 2, 3, 2, 1033, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 907, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h23 : st 23 = (504, 1614533) := by
    rw [show st 23 = step (st 22) from rfl, h22]
    exact AW_step 498 1360517 504 [2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h24 : st 24 = (510, 1874633) := by
    rw [show st 24 = step (st 23) from rfl, h23]
    exact AW_step 504 1614533 510 [2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h25 : st 25 = (534, 2159789) := by
    rw [show st 25 = step (st 24) from rfl, h24]
    exact AW_step 510 1874633 534 [2, 3, 2, 3, 2, 607, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h26 : st 26 = (540, 2451389) := by
    rw [show st 26 = step (st 25) from rfl, h25]
    exact AW_step 534 2159789 540 [2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h27 : st 27 = (570, 2776289) := by
    rw [show st 27 = step (st 26) from rfl, h26]
    exact AW_step 540 2451389 570 [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 37, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h28 : st 28 = (618, 3158213) := by
    rw [show st 28 = step (st 27) from rfl, h27]
    exact AW_step 570 2776289 618 [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 17, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h29 : st 29 = (630, 3555113) := by
    rw [show st 29 = step (st 28) from rfl, h28]
    exact AW_step 618 3158213 630 [2, 3, 2, 3, 2, 23, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h30 : st 30 = (642, 3967277) := by
    rw [show st 30 = step (st 29) from rfl, h29]
    exact AW_step 630 3555113 642 [2, 3, 2, 3, 2, 47, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h31 : st 31 = (660, 4402877) := by
    rw [show st 31 = step (st 30) from rfl, h30]
    exact AW_step 642 3967277 660 [2, 3, 2, 3, 2, 23, 2, 3, 2, 3, 2, 17, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h32 : st 32 = (690, 4878977) := by
    rw [show st 32 = step (st 31) from rfl, h31]
    exact AW_step 660 4402877 690 [2, 3, 2, 3, 2, 157, 2, 3, 2, 3, 2, 59, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h33 : st 33 = (702, 5371781) := by
    rw [show st 33 = step (st 32) from rfl, h32]
    exact AW_step 690 4878977 702 [2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h34 : st 34 = (744, 5925317) := by
    rw [show st 34 = step (st 33) from rfl, h33]
    exact AW_step 702 5371781 744 [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 271, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h35 : st 35 = (780, 6533717) := by
    rw [show st 35 = step (st 34) from rfl, h34]
    exact AW_step 744 5925317 780 [2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 23, 2, 3, 2, 3, 2, 67, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h36 : st 36 = (840, 7239317) := by
    rw [show st 36 = step (st 35) from rfl, h35]
    exact AW_step 780 6533717 840 [2, 3, 2, 3, 2, 67, 2, 3, 2, 3, 2, 23, 2, 3, 2, 3, 2, 2267, 2, 3, 2, 3, 2, 113, 2, 3, 2, 3, 2, 1867, 2, 3, 2, 3, 2, 53, 2, 3, 2, 3, 2, 67, 2, 3, 2, 3, 2, 613, 2, 3, 2, 3, 2, 179, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h37 : st 37 = (882, 8017241) := by
    rw [show st 37 = step (st 36) from rfl, h36]
    exact AW_step 840 7239317 882 [2, 3, 2, 3, 2, 23, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 257, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 107, 2, 3, 2, 3, 2, 661, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h38 : st 38 = (906, 8838077) := by
    rw [show st 38 = step (st 37) from rfl, h37]
    exact AW_step 882 8017241 906 [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 701, 2, 3, 2, 3, 2, 193, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h39 : st 39 = (984, 9806333) := by
    rw [show st 39 = step (st 38) from rfl, h38]
    exact AW_step 906 8838077 984 [2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 17, 2, 3, 2, 3, 2, 19, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 461, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 631, 2, 3, 2, 3, 2, 71, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h40 : st 40 = (1002, 10810337) := by
    rw [show st 40 = step (st 39) from rfl, h39]
    exact AW_step 984 9806333 1002 [2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 17, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h41 : st 41 = (1008, 11826401) := by
    rw [show st 41 = step (st 40) from rfl, h40]
    exact AW_step 1002 10810337 1008 [2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h42 : st 42 = (1020, 12866801) := by
    rw [show st 42 = step (st 41) from rfl, h41]
    exact AW_step 1008 11826401 1020 [2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h43 : st 43 = (1044, 13956737) := by
    rw [show st 43 = step (st 42) from rfl, h42]
    exact AW_step 1020 12866801 1044 [2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h44 : st 44 = (1050, 15059237) := by
    rw [show st 44 = step (st 43) from rfl, h43]
    exact AW_step 1044 13956737 1050 [2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h45 : st 45 = (1086, 16238633) := by
    rw [show st 45 = step (st 44) from rfl, h44]
    exact AW_step 1050 15059237 1086 [2, 3, 2, 3, 2, 29, 2, 3, 2, 3, 2, 373, 2, 3, 2, 3, 2, 17, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 73, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h46 : st 46 = (1140, 17538233) := by
    rw [show st 46 = step (st 45) from rfl, h45]
    exact AW_step 1086 16238633 1140 [2, 3, 2, 3, 2, 521, 2, 3, 2, 3, 2, 181, 2, 3, 2, 3, 2, 29, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 43, 2, 3, 2, 3, 2, 89, 2, 3, 2, 3, 2, 41, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h47 : st 47 = (1176, 18921209) := by
    rw [show st 47 = step (st 46) from rfl, h46]
    exact AW_step 1140 17538233 1176 [2, 3, 2, 3, 2, 101, 2, 3, 2, 3, 2, 149, 2, 3, 2, 3, 2, 17, 2, 3, 2, 3, 2, 67, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h48 : st 48 = (1188, 20332553) := by
    rw [show st 48 = step (st 47) from rfl, h47]
    exact AW_step 1176 18921209 1188 [2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h49 : st 49 = (1278, 21965837) := by
    rw [show st 49 = step (st 48) from rfl, h48]
    exact AW_step 1188 20332553 1278 [2, 3, 2, 3, 2, 787, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 17, 2, 3, 2, 3, 2, 653, 2, 3, 2, 3, 2, 683, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 17, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 347, 2, 3, 2, 3, 2, 43, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h50 : st 50 = (1290, 23629937) := by
    rw [show st 50 = step (st 49) from rfl, h49]
    exact AW_step 1278 21965837 1290 [2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h51 : st 51 = (1308, 25340801) := by
    rw [show st 51 = step (st 50) from rfl, h50]
    exact AW_step 1290 23629937 1308 [2, 3, 2, 3, 2, 89, 2, 3, 2, 3, 2, 331, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h52 : st 52 = (1320, 27083201) := by
    rw [show st 52 = step (st 51) from rfl, h51]
    exact AW_step 1308 25340801 1320 [2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h53 : st 53 = (1470, 29244101) := by
    rw [show st 53 = step (st 52) from rfl, h52]
    exact AW_step 1320 27083201 1470 [2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 47, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 17, 2, 3, 2, 3, 2, 17, 2, 3, 2, 3, 2, 53, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 83, 2, 3, 2, 3, 2, 23, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 109, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h54 : st 54 = (1770, 32377001) := by
    rw [show st 54 = step (st 53) from rfl, h53]
    exact AW_step 1470 29244101 1770 [2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 83, 2, 3, 2, 3, 2, 47, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 131, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5119, 2, 3, 2, 3, 2, 17, 2, 3, 2, 3, 2, 47, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 101, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 163, 2, 3, 2, 3, 2, 1109, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 31, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 557, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 37, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h55 : st 55 = (1806, 35638637) := by
    rw [show st 55 = step (st 54) from rfl, h54]
    exact AW_step 1770 32377001 1806 [2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 439, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h56 : st 56 = (1860, 39098237) := by
    rw [show st 56 = step (st 55) from rfl, h55]
    exact AW_step 1806 35638637 1860 [2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 23, 2, 3, 2, 3, 2, 3467, 2, 3, 2, 3, 2, 733, 2, 3, 2, 3, 2, 101, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 83, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  have h57 : st 57 = (1914, 42761633) := by
    rw [show st 57 = step (st 56) from rfl, h56]
    exact AW_step 1860 39098237 1914 [2, 3, 2, 3, 2, 3299, 2, 3, 2, 3, 2, 3853, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 167, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 3533, 2, 3, 2, 3, 2] rfl (by norm_num) (by decide +kernel)
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57⟩

theorem AW_vals : ∀ k, 1 ≤ k → k ≤ 58 → A137326 k = AWL.getD (k - 1) 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57⟩ := AW_st
  intro k hk1 hk2
  unfold A137326
  interval_cases k <;> simp [AWL, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a356639.main) := by
  rintro ⟨⟨c, -, -, hc⟩, -⟩
  have h58 := hc 58 (by norm_num)
  have hS1 : S A137326 58 = S (fun k => AWL.getD (k - 1) 0) 58 := by
    unfold S
    congr 1
    · apply Finset.prod_congr rfl
      intro k hk
      simp only [Finset.mem_Icc] at hk
      rw [AW_vals k hk.1 hk.2]
    · apply Finset.prod_congr rfl
      intro k hk
      simp only [Finset.mem_Icc] at hk
      rw [AW_vals k (by omega) hk.2, AW_vals (k - 1) (by omega) (by omega)]
  have hS2 : S (fun k => AWL.getD (k - 1) 0) 58 = (938737473163766987636999001987589197553291848209850206305504872550000000000 : ℚ) / 9 := by
    unfold S AWL
    decide +kernel
  have hS := hS1.trans hS2
  rw [hS] at h58
  have h9 : (9 * c 58 : ℚ) = 938737473163766987636999001987589197553291848209850206305504872550000000000 := by
    rw [← h58]
    ring
  have h9' : 9 * c 58 = 938737473163766987636999001987589197553291848209850206305504872550000000000 := by exact_mod_cast h9
  omega

