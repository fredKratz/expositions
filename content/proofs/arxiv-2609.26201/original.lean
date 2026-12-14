import OMAStatements.S_arxiv_2609_26201
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Fintype.Card

-- Problem: Maximal Filters in the Lattice of Partitions of an Infinite Set (Open Problem 5.6)
-- Source: https://arxiv.org/abs/2609.26201
-- Credit: @a118800c

namespace OMA.Proof_arxiv_2609_26201

open Classical Set Filter OMA.S_arxiv_2609_26201

section Katetov

def orbRel {α : Type*} (h : α → α) (x y : α) : Prop :=
  ∃ m n : ℕ, h^[m] x = h^[n] y

lemma orbRel_refl {α : Type*} (h : α → α) (x : α) : orbRel h x x :=
  ⟨0, 0, rfl⟩

lemma orbRel_symm {α : Type*} {h : α → α} {x y : α} (H : orbRel h x y) : orbRel h y x := by
  rcases H with ⟨m, n, hmn⟩
  exact ⟨n, m, hmn.symm⟩

lemma orbRel_trans {α : Type*} {h : α → α} {x y z : α}
    (H1 : orbRel h x y) (H2 : orbRel h y z) : orbRel h x z := by
  rcases H1 with ⟨m1, n1, e1⟩
  rcases H2 with ⟨m2, n2, e2⟩
  refine ⟨m2 + m1, n1 + n2, ?_⟩
  rw [Function.iterate_add_apply, e1, ← Function.iterate_add_apply, Nat.add_comm m2 n1,
    Function.iterate_add_apply, e2, ← Function.iterate_add_apply]

def orbSetoid {α : Type*} (h : α → α) : Setoid α where
  r := orbRel h
  iseqv := ⟨orbRel_refl h, orbRel_symm, orbRel_trans⟩

lemma orbRel_apply {α : Type*} (h : α → α) (x : α) : orbRel h (h x) x :=
  ⟨0, 1, rfl⟩

noncomputable def compBase {α : Type*} (h : α → α) (c : Quotient (orbSetoid h)) : α :=
  Classical.choose (Quotient.exists_rep c)

lemma compBase_mk_rel {α : Type*} (h : α → α) (x : α) :
    orbRel h x (compBase h (Quotient.mk (orbSetoid h) x)) := by
  have hrep := Classical.choose_spec (Quotient.exists_rep (Quotient.mk (orbSetoid h) x))
  exact Quotient.exact hrep.symm

lemma compBase_apply_eq {α : Type*} (h : α → α) (x : α) :
    compBase h (Quotient.mk (orbSetoid h) (h x)) = compBase h (Quotient.mk (orbSetoid h) x) := by
  congr 1
  exact Quotient.sound (orbRel_apply h x)

lemma iterate_period_mul {α : Type*} (h : α → α) (c0 : α) {L : ℕ}
    (hL : h^[L] c0 = c0) : ∀ q : ℕ, h^[q * L] c0 = c0
  | 0 => by simp
  | q + 1 => by
      rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply,
        iterate_period_mul h c0 hL q, hL]

lemma iterate_mod_period {α : Type*} (h : α → α) (c0 : α) {L : ℕ}
    (hL : h^[L] c0 = c0) (n : ℕ) : h^[n] c0 = h^[n % L] c0 := by
  conv_lhs => rw [← Nat.div_add_mod n L]
  rw [Nat.add_comm, Function.iterate_add_apply]
  congr 1
  rw [Nat.mul_comm]
  exact iterate_period_mul h c0 hL (n / L)

def cycColNat (L j : ℕ) : ZMod 3 :=
  if j = L - 1 then 2 else if j % 2 = 0 then 0 else 1

lemma cycColNat_step {L j : ℕ} (hL2 : 2 ≤ L) (hj : j < L) :
    cycColNat L ((j + 1) % L) ≠ cycColNat L j := by
  by_cases hlast : j = L - 1
  · have hmod : (j + 1) % L = 0 := by
      have hj1 : j + 1 = L := by omega
      rw [hj1, Nat.mod_self]
    rw [hmod]
    unfold cycColNat
    rw [if_pos hlast]
    have h0 : (0 : ℕ) ≠ L - 1 := by omega
    rw [if_neg h0, if_pos rfl]
    decide
  · have hj1lt : j + 1 < L := by omega
    rw [Nat.mod_eq_of_lt hj1lt]
    by_cases hnext : j + 1 = L - 1
    · unfold cycColNat
      rw [if_pos hnext, if_neg hlast]
      split_ifs <;> decide
    · unfold cycColNat
      rw [if_neg hnext, if_neg hlast]
      by_cases heven : j % 2 = 0
      · have hodd : (j + 1) % 2 ≠ 0 := by omega
        rw [if_pos heven, if_neg hodd]
        decide
      · have heven2 : (j + 1) % 2 = 0 := by omega
        rw [if_neg heven, if_pos heven2]
        decide

def IsPeriodicOrbit {α : Type*} (h : α → α) (r : α) : Prop :=
  ∃ m : ℕ, ∃ k : ℕ, 0 < k ∧ h^[m + k] r = h^[m] r

noncomputable def perC0 {α : Type*} (h : α → α) (r : α) (hper : IsPeriodicOrbit h r) : α :=
  h^[Classical.choose hper] r

lemma perC0_exists_period {α : Type*} (h : α → α) (r : α) (hper : IsPeriodicOrbit h r) :
    ∃ k : ℕ, 0 < k ∧ h^[k] (perC0 h r hper) = perC0 h r hper := by
  rcases Classical.choose_spec hper with ⟨k, hkpos, hmk⟩
  refine ⟨k, hkpos, ?_⟩
  dsimp [perC0]
  rw [← Function.iterate_add_apply, Nat.add_comm, hmk]

noncomputable def perLen {α : Type*} (h : α → α) (r : α) (hper : IsPeriodicOrbit h r) : ℕ :=
  Nat.find (perC0_exists_period h r hper)

lemma perLen_spec {α : Type*} (h : α → α) (r : α) (hper : IsPeriodicOrbit h r) :
    0 < perLen h r hper ∧ h^[perLen h r hper] (perC0 h r hper) = perC0 h r hper :=
  Nat.find_spec (perC0_exists_period h r hper)

lemma perLen_min {α : Type*} (h : α → α) (r : α) (hper : IsPeriodicOrbit h r)
    {k : ℕ} (hk : k < perLen h r hper) :
    ¬ (0 < k ∧ h^[k] (perC0 h r hper) = perC0 h r hper) :=
  Nat.find_min (perC0_exists_period h r hper) hk

def perCyc {α : Type*} (h : α → α) (r : α) (hper : IsPeriodicOrbit h r) : Set α :=
  {y | ∃ j : ℕ, j < perLen h r hper ∧ h^[j] (perC0 h r hper) = y}

lemma perCyc_inj {α : Type*} (h : α → α) (r : α) (hper : IsPeriodicOrbit h r)
    {i j : ℕ} (hi : i < perLen h r hper) (hj : j < perLen h r hper)
    (hij : h^[i] (perC0 h r hper) = h^[j] (perC0 h r hper)) : i = j := by
  have hL_spec := perLen_spec h r hper
  by_contra hij_ne
  rcases lt_or_gt_of_ne hij_ne with hlt | hgt
  · have hkpos : 0 < perLen h r hper - j + i := by omega
    have hklt : perLen h r hper - j + i < perLen h r hper := by omega
    have hkeq : h^[perLen h r hper - j + i] (perC0 h r hper) = perC0 h r hper := by
      rw [Function.iterate_add_apply, hij, ← Function.iterate_add_apply]
      have hsum : perLen h r hper - j + j = perLen h r hper := by omega
      rw [hsum, hL_spec.2]
    exact perLen_min h r hper hklt ⟨hkpos, hkeq⟩
  · have hkpos : 0 < perLen h r hper - i + j := by omega
    have hklt : perLen h r hper - i + j < perLen h r hper := by omega
    have hkeq : h^[perLen h r hper - i + j] (perC0 h r hper) = perC0 h r hper := by
      rw [Function.iterate_add_apply, ← hij, ← Function.iterate_add_apply]
      have hsum : perLen h r hper - i + i = perLen h r hper := by omega
      rw [hsum, hL_spec.2]
    exact perLen_min h r hper hklt ⟨hkpos, hkeq⟩

lemma per_exists_enter {α : Type*} (h : α → α) (r x : α)
    (hper : IsPeriodicOrbit h r) (hrel : orbRel h x r) :
    ∃ t : ℕ, h^[t] x ∈ perCyc h r hper := by
  have hL_spec := perLen_spec h r hper
  rcases hrel with ⟨m, n, hmn⟩
  refine ⟨Classical.choose hper + m, n % perLen h r hper, Nat.mod_lt n hL_spec.1, ?_⟩
  have h1 : h^[Classical.choose hper + m] x = h^[n] (perC0 h r hper) := by
    dsimp [perC0]
    rw [Function.iterate_add_apply, hmn, ← Function.iterate_add_apply,
      Nat.add_comm (Classical.choose hper) n, Function.iterate_add_apply]
  rw [h1, iterate_mod_period h (perC0 h r hper) hL_spec.2 n]

noncomputable def perColor {α : Type*} (h : α → α) (r x : α)
    (hper : IsPeriodicOrbit h r) (hrel : orbRel h x r) : ZMod 3 :=
  let tx := Nat.find (per_exists_enter h r x hper hrel)
  let hwx : ∃ j : ℕ, j < perLen h r hper ∧ h^[j] (perC0 h r hper) = h^[tx] x :=
    Nat.find_spec (per_exists_enter h r x hper hrel)
  let idx := Nat.find hwx
  cycColNat (perLen h r hper) idx + (tx : ZMod 3)

noncomputable def aperColor {α : Type*} (h : α → α) (r x : α)
    (hrel : orbRel h x r) : ZMod 3 :=
  let hrel' : ∃ m : ℕ, ∃ n : ℕ, h^[m] x = h^[n] r := hrel
  let m : ℕ := Classical.choose hrel'
  let n : ℕ := Classical.choose (Classical.choose_spec hrel')
  (m : ZMod 3) - (n : ZMod 3)

noncomputable def katetovColorAux {α : Type*} (h : α → α) (r x : α)
    (hrel : orbRel h x r) : ZMod 3 :=
  if hper : IsPeriodicOrbit h r then perColor h r x hper hrel else aperColor h r x hrel

lemma katetovColorAux_congr {α : Type*} (h : α → α) {r1 r2 x : α} (hr : r1 = r2)
    (h1 : orbRel h x r1) (h2 : orbRel h x r2) :
    katetovColorAux h r1 x h1 = katetovColorAux h r2 x h2 := by
  subst hr
  rfl

lemma perColor_step {α : Type*} (h : α → α) (r x : α) (hper : IsPeriodicOrbit h r)
    (hrel : orbRel h x r) (hrel_hx : orbRel h (h x) r) (hne : h x ≠ x) :
    perColor h r (h x) hper hrel_hx ≠ perColor h r x hper hrel := by
  unfold perColor
  have hL_spec := perLen_spec h r hper
  let hex_x := per_exists_enter h r x hper hrel
  let hex_hx := per_exists_enter h r (h x) hper hrel_hx
  let tx : ℕ := Nat.find hex_x
  let thx : ℕ := Nat.find hex_hx
  let hwx : ∃ j : ℕ, j < perLen h r hper ∧ h^[j] (perC0 h r hper) = h^[tx] x :=
    Nat.find_spec hex_x
  let hwhx : ∃ j : ℕ, j < perLen h r hper ∧ h^[j] (perC0 h r hper) = h^[thx] (h x) :=
    Nat.find_spec hex_hx
  let idxx : ℕ := Nat.find hwx
  let idxhx : ℕ := Nat.find hwhx
  change cycColNat (perLen h r hper) idxhx + (thx : ZMod 3) ≠
      cycColNat (perLen h r hper) idxx + (tx : ZMod 3)
  by_cases htx0 : tx = 0
  · have hx_cyc : x ∈ perCyc h r hper := by
      have hwx' : h^[tx] x ∈ perCyc h r hper := hwx
      simpa [htx0] using hwx'
    have hhx_cyc : h x ∈ perCyc h r hper := by
      rcases hx_cyc with ⟨j, hjL, rfl⟩
      refine ⟨(j + 1) % perLen h r hper, Nat.mod_lt _ hL_spec.1, ?_⟩
      rw [← iterate_mod_period h (perC0 h r hper) hL_spec.2 (j + 1),
        Function.iterate_succ_apply']
    have hthx0 : thx = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' hex_hx hhx_cyc)
    have hL2 : 2 ≤ perLen h r hper := by
      by_contra hL1
      have hLeq1 : perLen h r hper = 1 := by omega
      rcases hx_cyc with ⟨j, hjL, hj_eq⟩
      have hj0 : j = 0 := by omega
      have hxc0 : x = perC0 h r hper := by simpa [hj0] using hj_eq.symm
      have hc0fix : h (perC0 h r hper) = perC0 h r hper := by simpa [hLeq1] using hL_spec.2
      exact hne (by rw [hxc0, hc0fix])
    have h_idxx : idxx < perLen h r hper ∧ h^[idxx] (perC0 h r hper) = h^[tx] x :=
      Nat.find_spec hwx
    have h_idxhx : idxhx < perLen h r hper ∧ h^[idxhx] (perC0 h r hper) = h^[thx] (h x) :=
      Nat.find_spec hwhx
    have h_rel_idx : idxhx = (idxx + 1) % perLen h r hper := by
      apply perCyc_inj h r hper h_idxhx.1 (Nat.mod_lt _ hL_spec.1)
      rw [h_idxhx.2, hthx0, ← iterate_mod_period h (perC0 h r hper) hL_spec.2 (idxx + 1),
        Function.iterate_succ_apply', h_idxx.2, htx0]
      rfl
    intro heq
    have heq' : cycColNat (perLen h r hper) ((idxx + 1) % perLen h r hper) =
        cycColNat (perLen h r hper) idxx := by
      have h1 : (thx : ZMod 3) = 0 := by rw [hthx0]; rfl
      have h2 : (tx : ZMod 3) = 0 := by rw [htx0]; rfl
      rw [h1, h2, add_zero, add_zero, h_rel_idx] at heq
      exact heq
    exact cycColNat_step hL2 h_idxx.1 heq'
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero htx0
    have hk_in : h^[k] (h x) ∈ perCyc h r hper := by
      have heq : h^[k] (h x) = h^[tx] x := by
        rw [hk, Function.iterate_succ_apply]
      rw [heq]
      exact hwx
    have hthx_le : thx ≤ k := Nat.find_min' hex_hx hk_in
    have hk_le_thx : k ≤ thx := by
      by_contra hlt
      have hlt_tx : thx + 1 < tx := by omega
      have h_in2 : h^[thx + 1] x ∈ perCyc h r hper := by
        have heq2 : h^[thx + 1] x = h^[thx] (h x) := Function.iterate_succ_apply h thx x
        rw [heq2]
        exact hwhx
      exact Nat.find_min hex_x hlt_tx h_in2
    have hthx_eq : thx = k := le_antisymm hthx_le hk_le_thx
    have hw_eq : h^[thx] (h x) = h^[tx] x := by
      rw [hthx_eq, hk, Function.iterate_succ_apply]
    have hidx_eq : idxhx = idxx := by
      have hs1 : idxhx < perLen h r hper ∧ h^[idxhx] (perC0 h r hper) = h^[thx] (h x) :=
        Nat.find_spec hwhx
      have hs2 : idxx < perLen h r hper ∧ h^[idxx] (perC0 h r hper) = h^[tx] x :=
        Nat.find_spec hwx
      exact perCyc_inj h r hper hs1.1 hs2.1 (by rw [hs1.2, hw_eq, hs2.2])
    intro heq
    have h1 : (thx : ZMod 3) = (k : ZMod 3) := by rw [hthx_eq]
    have h2 : (tx : ZMod 3) = (k : ZMod 3) + 1 := by
      rw [hk, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
    rw [hidx_eq, h1, h2] at heq
    have hcancel : (k : ZMod 3) = (k : ZMod 3) + 1 := add_left_cancel heq
    have hzero : (1 : ZMod 3) = 0 := by
      calc
        (1 : ZMod 3) = ((k : ZMod 3) + 1) - (k : ZMod 3) := by rw [add_sub_cancel_left]
        _ = (k : ZMod 3) - (k : ZMod 3) := by rw [← hcancel]
        _ = 0 := sub_self _
    exact absurd hzero (by decide)

lemma aperColor_step {α : Type*} (h : α → α) (r x : α) (hnper : ¬ IsPeriodicOrbit h r)
    (hrel : orbRel h x r) (hrel_hx : orbRel h (h x) r) :
    aperColor h r (h x) hrel_hx ≠ aperColor h r x hrel := by
  unfold aperColor
  have r_inj : Function.Injective (fun n : ℕ => h^[n] r) := by
    intro a b hab
    dsimp only [] at hab
    by_contra hab_ne
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    ·refine hnper ⟨a, b - a, by omega, ?_⟩
     rw [show a + (b - a) = b by omega]
     exact hab.symm
    · refine hnper ⟨b, a - b, by omega, ?_⟩
      rw [show b + (a - b) = a by omega]
      exact hab
  let hrel' : ∃ m : ℕ, ∃ n : ℕ, h^[m] x = h^[n] r := hrel
  let hrel_hx' : ∃ m : ℕ, ∃ n : ℕ, h^[m] (h x) = h^[n] r := hrel_hx
  let mx : ℕ := Classical.choose hrel'
  let nx : ℕ := Classical.choose (Classical.choose_spec hrel')
  have h_mx_nx : h^[mx] x = h^[nx] r := Classical.choose_spec (Classical.choose_spec hrel')
  let mhx : ℕ := Classical.choose hrel_hx'
  let nhx : ℕ := Classical.choose (Classical.choose_spec hrel_hx')
  have h_mhx_nhx : h^[mhx] (h x) = h^[nhx] r :=
    Classical.choose_spec (Classical.choose_spec hrel_hx')
  change (mhx : ZMod 3) - (nhx : ZMod 3) ≠ (mx : ZMod 3) - (nx : ZMod 3)
  have h_rel_eq : mhx + nx + 1 = mx + nhx := by
    have h1 : mhx + 1 + nx = mx + nhx := by
      apply r_inj
      dsimp only []
      calc
        h^[mhx + 1 + nx] r = h^[mhx + 1] (h^[nx] r) := by rw [Function.iterate_add_apply]
        _ = h^[mhx + 1] (h^[mx] x) := by rw [h_mx_nx]
        _ = h^[mx] (h^[mhx + 1] x) := by
            rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
        _ = h^[mx] (h^[mhx] (h x)) := by rw [Function.iterate_succ_apply]
        _ = h^[mx] (h^[nhx] r) := by rw [h_mhx_nhx]
        _ = h^[mx + nhx] r := by rw [← Function.iterate_add_apply]
    omega
  have hcast : ((mhx : ZMod 3) + (nx : ZMod 3)) + 1 = (mx : ZMod 3) + (nhx : ZMod 3) := by
    have hc : (((mhx + nx + 1 : ℕ) : ZMod 3)) = (((mx + nhx : ℕ) : ZMod 3)) :=
      congrArg Nat.cast h_rel_eq
    simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hc
  intro heq
  have hadd : (mhx : ZMod 3) + (nx : ZMod 3) = (mx : ZMod 3) + (nhx : ZMod 3) :=
    sub_eq_sub_iff_add_eq_add.mp heq
  rw [hadd] at hcast
  have hzero : (1 : ZMod 3) = 0 := by
    calc
      (1 : ZMod 3) = (((mx : ZMod 3) + (nhx : ZMod 3)) + 1) - ((mx : ZMod 3) + (nhx : ZMod 3)) := by
          rw [add_sub_cancel_left]
      _ = ((mx : ZMod 3) + (nhx : ZMod 3)) - ((mx : ZMod 3) + (nhx : ZMod 3)) := by
          rw [hcast]
      _ = 0 := sub_self _
  exact absurd hzero (by decide)

lemma katetovColorAux_step {α : Type*} (h : α → α) (r x : α)
    (hrel : orbRel h x r) (hrel_hx : orbRel h (h x) r) (hne : h x ≠ x) :
    katetovColorAux h r (h x) hrel_hx ≠ katetovColorAux h r x hrel := by
  unfold katetovColorAux
  by_cases hper : IsPeriodicOrbit h r
  · rw [dif_pos hper, dif_pos hper]
    exact perColor_step h r x hper hrel hrel_hx hne
  · rw [dif_neg hper, dif_neg hper]
    exact aperColor_step h r x hper hrel hrel_hx

noncomputable def katetovColor {α : Type*} (h : α → α) (x : α) : ZMod 3 :=
  katetovColorAux h (compBase h (Quotient.mk (orbSetoid h) x)) x (compBase_mk_rel h x)

lemma katetovColor_ne_of_ne {α : Type*} (h : α → α) {x : α} (hne : h x ≠ x) :
    katetovColor h (h x) ≠ katetovColor h x := by
  unfold katetovColor
  have hbase : compBase h (Quotient.mk (orbSetoid h) (h x)) =
      compBase h (Quotient.mk (orbSetoid h) x) := compBase_apply_eq h x
  have hrel_hx : orbRel h (h x) (compBase h (Quotient.mk (orbSetoid h) x)) := by
    rw [← hbase]
    exact compBase_mk_rel h (h x)
  rw [katetovColorAux_congr h hbase (compBase_mk_rel h (h x)) hrel_hx]
  exact katetovColorAux_step h _ x (compBase_mk_rel h x) hrel_hx hne

lemma zmod3_cases : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by
  decide

lemma ultrafilter_fixed_mem {α : Type*} (q : Ultrafilter α) (h : α → α)
    (hq : ∀ B : Set α, B ∈ q → h ⁻¹' B ∈ q) :
    {x : α | h x = x} ∈ q := by
  let S : ZMod 3 → Set α := fun k => {x : α | h x ≠ x ∧ katetovColor h x = k}
  have hS_not_mem : ∀ k : ZMod 3, S k ∉ q := by
    intro k hk
    have hpre : h ⁻¹' (S k) ∈ q := hq (S k) hk
    have hne : (S k ∩ h ⁻¹' (S k)).Nonempty :=
      Filter.nonempty_of_mem (Filter.inter_mem hk hpre)
    rcases hne with ⟨x, hx1, hx2⟩
    exact katetovColor_ne_of_ne h hx1.1 (hx2.2.trans hx1.2.symm)
  have hcover : {x : α | h x ≠ x} ⊆ S 0 ∪ S 1 ∪ S 2 := by
    intro x hx
    rcases zmod3_cases (katetovColor h x) with h0 | h1 | h2
    · exact Or.inl (Or.inl ⟨hx, h0⟩)
    · exact Or.inl (Or.inr ⟨hx, h1⟩)
    · exact Or.inr ⟨hx, h2⟩
  have hunion_not_mem : S 0 ∪ S 1 ∪ S 2 ∉ q := by
    rw [Ultrafilter.union_mem_iff, Ultrafilter.union_mem_iff]
    rintro ((h0 | h1) | h2)
    · exact hS_not_mem 0 h0
    · exact hS_not_mem 1 h1
    · exact hS_not_mem 2 h2
  have hmov_not_mem : {x : α | h x ≠ x} ∉ q :=
    fun hmem => hunion_not_mem (Filter.mem_of_superset hmem hcover)
  have hcompl : ({x : α | h x ≠ x}ᶜ : Set α) ∈ q :=
    Ultrafilter.compl_mem_iff_notMem.mpr hmov_not_mem
  refine Filter.mem_of_superset hcompl ?_
  intro x hx
  by_contra hne
  exact hx hne

end Katetov

section Partitions

lemma isSaturated_compl {X : Type} {P : Setoid X} {A : Set X} (hA : IsSaturated P A) :
    IsSaturated P Aᶜ := by
  intro x y hxy
  exact not_congr (hA x y hxy)

lemma isSaturated_preimage_mk {X : Type} (P : Setoid X) (A : Set (Quotient P)) :
    IsSaturated P (Quotient.mk P ⁻¹' A) := by
  intro x y hxy
  simp only [Set.mem_preimage, Quotient.eq.mpr hxy]

lemma isSaturated_class {X : Type} (P : Setoid X) (x : X) :
    IsSaturated P {z : X | P.r x z} := by
  intro a b hab
  exact ⟨fun hxa => P.iseqv.trans hxa hab, fun hxb => P.iseqv.trans hxb (P.iseqv.symm hab)⟩

lemma oneBlock_rel_iff {X : Type} (A : Set X) (x y : X) :
    (oneBlock A).r x y ↔ x = y ∨ (x ∈ A ∧ y ∈ A) := by
  unfold oneBlock
  change (if x ∈ A then (none : Option X) else some x) =
      (if y ∈ A then (none : Option X) else some y) ↔ _
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
  · simp [hx, hy]
  · simp only [hx, hy, ↓reduceIte, reduceCtorEq]
    refine ⟨fun h => False.elim h, ?_⟩
    rintro (rfl | ⟨_, hy'⟩)
    · exact hy hx
    · exact hy'
  · simp only [hx, hy, ↓reduceIte, reduceCtorEq]
    refine ⟨fun h => False.elim h, ?_⟩
    rintro (rfl | ⟨hx', _⟩)
    · exact hx hy
    · exact hx'
  · simp [hx, hy]

lemma mem_filter_of_class_mem {X : Type} {F : Set (Setoid X)} {u : Ultrafilter X}
    (hF : IsParfilter F) (hu : HasHeart F u) {Q : Setoid X} {y0 : X}
    (hy0 : {z : X | Q.r y0 z} ∈ u.toFilter) : Q ∈ F := by
  have hone : oneBlock {z : X | Q.r y0 z} ∈ F := (hu.2 _).mp hy0
  have hle : oneBlock {z : X | Q.r y0 z} ≤ Q := by
    intro a b hab
    rw [oneBlock_rel_iff] at hab
    rcases hab with rfl | ⟨ha, hb⟩
    · exact Q.iseqv.refl a
    · exact Q.iseqv.trans (Q.iseqv.symm ha) hb
  exact hF.2.2.1 _ Q hone hle

lemma mem_filter_of_refine_on_mem {X : Type} {F : Set (Setoid X)} {u : Ultrafilter X}
    (hF : IsParfilter F) (hu : HasHeart F u) {P Q : Setoid X} (hP : P ∈ F)
    {U : Set X} (hU : U ∈ u.toFilter)
    (href : ∀ x ∈ U, ∀ y ∈ U, P.r x y → Q.r x y) : Q ∈ F := by
  have hone : oneBlock U ∈ F := (hu.2 U).mp hU
  have hinf : P ⊓ oneBlock U ∈ F := hF.2.2.2 P (oneBlock U) hP hone
  have hle : P ⊓ oneBlock U ≤ Q := by
    intro x y hxy
    rcases hxy with ⟨hPxy, hOxy⟩
    rw [oneBlock_rel_iff] at hOxy
    rcases hOxy with rfl | ⟨hxU, hyU⟩
    · exact Q.iseqv.refl x
    · exact href x hxU y hyU hPxy
  exact hF.2.2.1 _ Q hinf hle

lemma finite_biUnion_not_mem {X ι : Type*} (u : Ultrafilter X) (s : Finset ι)
    (f : ι → Set X) (hf : ∀ i ∈ s, f i ∉ u.toFilter) :
    (⋃ i ∈ s, f i) ∉ u.toFilter := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert a s ha ih =>
      simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
      rw [show (⋃ i ∈ s, f i) = ⋃ i, ⋃ (_ : i ∈ s), f i from rfl] at ih
      intro hmem
      rcases (Ultrafilter.union_mem_iff.mp hmem) with hfa | hfs
      · exact hf a (Finset.mem_insert_self a s) hfa
      · exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) hfs

lemma no_principal_vs_nonprincipal {X : Type} {u : Ultrafilter X} {P Q : Setoid X}
    (hfib : partitionFiber P u = partitionFiber Q u)
    {x0 : X} (hx0 : {z : X | P.r x0 z} ∈ u.toFilter)
    (hQ_nonprinc : ∀ y : X, {z : X | Q.r y z} ∉ u.toFilter) : False := by
  let C : Set X := {z : X | P.r x0 z}
  let Dset : Set (Quotient Q) := {d | ∃ z ∈ C, Quotient.mk Q z = d}
  have hD_inf : Dset.Infinite := by
    intro hD_fin
    let s : Finset (Quotient Q) := hD_fin.toFinset
    let cell : Quotient Q → Set X := fun d => Quotient.mk Q ⁻¹' {d}
    have hcell_not : ∀ d ∈ s, cell d ∉ u.toFilter := by
      intro d _
      rcases Quotient.exists_rep d with ⟨y, rfl⟩
      have heq : cell (Quotient.mk Q y) = {z : X | Q.r y z} := by
        ext z
        change Quotient.mk Q z = Quotient.mk Q y ↔ Q.r y z
        exact ⟨fun h => Q.iseqv.symm (Quotient.exact h),
          fun h => Quotient.sound (Q.iseqv.symm h)⟩
      rw [heq]
      exact hQ_nonprinc y
    have hsub : C ⊆ ⋃ d ∈ s, cell d := by
      intro z hz
      have hzd : Quotient.mk Q z ∈ s := hD_fin.mem_toFinset.mpr ⟨z, hz, rfl⟩
      exact Set.mem_biUnion hzd rfl
    exact finite_biUnion_not_mem u s cell hcell_not (Filter.mem_of_superset hx0 hsub)
  have _ : Infinite Dset := hD_inf.to_subtype
  let emb : ℕ ↪ Dset := Infinite.natEmbedding Dset
  let pick : ℕ → X := fun n => Classical.choose (emb n).2
  have hpick_spec : ∀ n : ℕ, pick n ∈ C ∧ Quotient.mk Q (pick n) = (emb n).1 :=
    fun n => Classical.choose_spec (emb n).2
  have hpick_not_Q : ∀ m n : ℕ, m ≠ n → ¬ Q.r (pick m) (pick n) := by
    intro m n hmn hQr
    have hmk : Quotient.mk Q (pick m) = Quotient.mk Q (pick n) := Quotient.sound hQr
    rw [(hpick_spec m).2, (hpick_spec n).2] at hmk
    exact hmn (emb.injective (Subtype.ext hmk))
  let w0 : Ultrafilter ℕ := Ultrafilter.of (Filter.cofinite : Filter ℕ)
  have hw0_le : (w0 : Filter ℕ) ≤ Filter.cofinite := Ultrafilter.of_le Filter.cofinite
  let e0 : ℕ → X := fun n => pick (2 * n)
  let e1 : ℕ → X := fun n => pick (2 * n + 1)
  have he0_inj : Function.Injective e0 := by
    intro a b hab
    by_contra hab_ne
    have hQr : Q.r (e0 a) (e0 b) := hab ▸ Q.iseqv.refl (e0 a)
    exact hpick_not_Q (2 * a) (2 * b) (by omega) hQr
  have he1_inj : Function.Injective e1 := by
    intro a b hab
    by_contra hab_ne
    have hQr : Q.r (e1 a) (e1 b) := hab ▸ Q.iseqv.refl (e1 a)
    exact hpick_not_Q (2 * a + 1) (2 * b + 1) (by omega) hQr
  let v0 : Ultrafilter X := Ultrafilter.map e0 w0
  let v1 : Ultrafilter X := Ultrafilter.map e1 w0
  have hv_free : ∀ (e : ℕ → X), Function.Injective e → IsFree (Ultrafilter.map e w0) := by
    intro e he x hx_mem
    have hpre_fin : (e ⁻¹' ({x} : Set X)).Finite :=
      (Set.finite_singleton x).preimage he.injOn
    have hcompl_cof : (e ⁻¹' ({x} : Set X))ᶜ ∈ (Filter.cofinite : Filter ℕ) := by
      rw [Filter.mem_cofinite, compl_compl]
      exact hpre_fin
    have hcompl_w0 : (e ⁻¹' ({x} : Set X))ᶜ ∈ (w0 : Filter ℕ) := hw0_le hcompl_cof
    have hpre_w0 : e ⁻¹' ({x} : Set X) ∈ (w0 : Filter ℕ) := hx_mem
    exact Filter.empty_notMem (w0 : Filter ℕ)
      (by simpa using Filter.inter_mem hpre_w0 hcompl_w0)
  have hv_in_P : ∀ (e : ℕ → X), Function.Injective e → (∀ n, e n ∈ C) →
      Ultrafilter.map e w0 ∈ partitionFiber P u := by
    intro e he heC
    refine ⟨hv_free e he, ?_⟩
    intro A hAsat
    have hC_w : C ∈ (Ultrafilter.map e w0).toFilter := by
      change e ⁻¹' C ∈ (w0 : Filter ℕ)
      have huniv : e ⁻¹' C = Set.univ := Set.eq_univ_of_forall heC
      rw [huniv]
      exact Filter.univ_mem
    by_cases hx0A : x0 ∈ A
    · have hCA : C ⊆ A := fun z hz => (hAsat x0 z hz).mp hx0A
      exact ⟨fun _ => Filter.mem_of_superset hC_w hCA,
        fun _ => Filter.mem_of_superset hx0 hCA⟩
    · have hCAc : C ⊆ Aᶜ := fun z hz hzA => hx0A ((hAsat x0 z hz).mpr hzA)
      have hAc_u : Aᶜ ∈ u.toFilter := Filter.mem_of_superset hx0 hCAc
      have hAc_w : Aᶜ ∈ (Ultrafilter.map e w0).toFilter := Filter.mem_of_superset hC_w hCAc
      have hnAu : A ∉ u.toFilter := Ultrafilter.compl_mem_iff_notMem.mp hAc_u
      have hnAw : A ∉ (Ultrafilter.map e w0).toFilter :=
        Ultrafilter.compl_mem_iff_notMem.mp hAc_w
      exact ⟨fun h => absurd h hnAu, fun h => absurd h hnAw⟩
  have hv0_Q : v0 ∈ partitionFiber Q u := by
    rw [← hfib]
    exact hv_in_P e0 he0_inj (fun n => (hpick_spec (2 * n)).1)
  have hv1_Q : v1 ∈ partitionFiber Q u := by
    rw [← hfib]
    exact hv_in_P e1 he1_inj (fun n => (hpick_spec (2 * n + 1)).1)
  let S0 : Set X := {z : X | ∃ k : ℕ, Q.r z (e0 k)}
  have hS0_sat : IsSaturated Q S0 := by
    intro a b hab
    exact ⟨fun ⟨k, hk⟩ => ⟨k, Q.iseqv.trans (Q.iseqv.symm hab) hk⟩,
      fun ⟨k, hk⟩ => ⟨k, Q.iseqv.trans hab hk⟩⟩
  have hS0_v0 : S0 ∈ v0.toFilter := by
    change e0 ⁻¹' S0 ∈ (w0 : Filter ℕ)
    have huniv : e0 ⁻¹' S0 = Set.univ :=
      Set.eq_univ_of_forall (fun n => ⟨n, Q.iseqv.refl (e0 n)⟩)
    rw [huniv]
    exact Filter.univ_mem
  have hS0_not_v1 : S0 ∉ v1.toFilter := by
    change e1 ⁻¹' S0 ∉ (w0 : Filter ℕ)
    have hempty : e1 ⁻¹' S0 = ∅ := by
      ext n
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      rintro ⟨k, hk⟩
      exact hpick_not_Q (2 * n + 1) (2 * k) (by omega) hk
    rw [hempty]
    exact Filter.empty_notMem _
  have hS0_u : S0 ∈ u.toFilter := (hv0_Q.2 S0 hS0_sat).mpr hS0_v0
  exact hS0_not_v1 ((hv1_Q.2 S0 hS0_sat).mp hS0_u)

lemma containment_criterion {X : Type} {u : Ultrafilter X} {P Q : Setoid X}
    (hP_nonprinc : ∀ x : X, {z : X | P.r x z} ∉ u.toFilter)
    (hsub : partitionFiber P u ⊆ partitionFiber Q u)
    {B : Set (Quotient Q)} (hB : Quotient.mk Q ⁻¹' B ∈ u.toFilter) :
    ∃ A : Set (Quotient P),
      Quotient.mk P ⁻¹' A ∈ u.toFilter ∧ Quotient.mk P ⁻¹' A ⊆ Quotient.mk Q ⁻¹' B := by
  by_contra h_none
  have h_forall : ∀ A : Set (Quotient P),
      Quotient.mk P ⁻¹' A ∈ u.toFilter → ¬ (Quotient.mk P ⁻¹' A ⊆ Quotient.mk Q ⁻¹' B) :=
    fun A hAu hsubAB => h_none ⟨A, hAu, hsubAB⟩
  let SP : Set (Set X) := {S : Set X | IsSaturated P S ∧ S ∈ u.toFilter}
  let genSet : Set (Set X) := insert (Quotient.mk Q ⁻¹' B)ᶜ SP
  have h_neBot : (Filter.generate genSet).NeBot := by
    rw [Filter.generate_neBot_iff]
    intro t ht htf
    let tP : Set (Set X) := t ∩ SP
    have htP_fin : tP.Finite := htf.inter_of_left SP
    have htP_mem_u : (⋂₀ tP) ∈ u.toFilter := by
      rw [Set.sInter_eq_biInter]
      exact (Filter.biInter_mem htP_fin).mpr (fun S hS => hS.2.2)
    have htP_sat : IsSaturated P (⋂₀ tP) := by
      intro x y hxy
      simp only [Set.mem_sInter]
      exact forall_congr' (fun S => imp_congr_right (fun hS => hS.2.1 x y hxy))
    let A0 : Set (Quotient P) := Quotient.mk P '' (⋂₀ tP)
    have hpre_eq : Quotient.mk P ⁻¹' A0 = ⋂₀ tP := by
      ext z
      simp only [Set.mem_preimage, A0, Set.mem_image]
      refine ⟨?_, fun hz => ⟨z, hz, rfl⟩⟩
      rintro ⟨w, hw, hwz⟩
      exact (htP_sat w z (Quotient.exact hwz)).mp hw
    have hA0_u : Quotient.mk P ⁻¹' A0 ∈ u.toFilter := by rwa [hpre_eq]
    have hnot_sub : ¬ (Quotient.mk P ⁻¹' A0 ⊆ Quotient.mk Q ⁻¹' B) := h_forall A0 hA0_u
    rw [Set.not_subset] at hnot_sub
    rcases hnot_sub with ⟨z, hzA0, hznotB⟩
    refine ⟨z, ?_⟩
    rw [Set.mem_sInter]
    intro S hSt
    rcases ht hSt with rfl | hSSP
    · exact hznotB
    · rw [hpre_eq] at hzA0
      exact Set.mem_sInter.mp hzA0 S ⟨hSt, hSSP⟩
  let v : Ultrafilter X := @Ultrafilter.of X (Filter.generate genSet) h_neBot
  have hv_le : (v : Filter X) ≤ Filter.generate genSet :=
    @Ultrafilter.of_le X (Filter.generate genSet) h_neBot
  have hv_mem_gen : ∀ S ∈ genSet, S ∈ v.toFilter :=
    fun S hS => hv_le (Filter.mem_generate_of_mem hS)
  have hv_free : IsFree v := by
    intro x hx_v
    have hcls_sat : IsSaturated P {z : X | P.r x z} := isSaturated_class P x
    have hcls_compl_sat : IsSaturated P {z : X | P.r x z}ᶜ := isSaturated_compl hcls_sat
    have hcls_compl_u : {z : X | P.r x z}ᶜ ∈ u.toFilter :=
      Ultrafilter.compl_mem_iff_notMem.mpr (hP_nonprinc x)
    have hcls_compl_v : {z : X | P.r x z}ᶜ ∈ v.toFilter :=
      hv_mem_gen _ (Or.inr ⟨hcls_compl_sat, hcls_compl_u⟩)
    have hx_in_cls : ({x} : Set X) ⊆ {z : X | P.r x z} :=
      fun z hz => by rw [Set.mem_singleton_iff.mp hz]; exact P.iseqv.refl x
    have hcls_v : {z : X | P.r x z} ∈ v.toFilter := Filter.mem_of_superset hx_v hx_in_cls
    exact Filter.empty_notMem v.toFilter (by simpa using Filter.inter_mem hcls_v hcls_compl_v)
  have hv_P : v ∈ partitionFiber P u := by
    refine ⟨hv_free, ?_⟩
    intro A hAsat
    by_cases hAu : A ∈ u.toFilter
    · exact ⟨fun _ => hv_mem_gen A (Or.inr ⟨hAsat, hAu⟩), fun _ => hAu⟩
    · have hAc_u : Aᶜ ∈ u.toFilter := Ultrafilter.compl_mem_iff_notMem.mpr hAu
      have hAc_v : Aᶜ ∈ v.toFilter :=
        hv_mem_gen Aᶜ (Or.inr ⟨isSaturated_compl hAsat, hAc_u⟩)
      have hnAv : A ∉ v.toFilter := Ultrafilter.compl_mem_iff_notMem.mp hAc_v
      exact ⟨fun h => absurd h hAu, fun h => absurd h hnAv⟩
  have hv_Q : v ∈ partitionFiber Q u := hsub hv_P
  have hB_sat : IsSaturated Q (Quotient.mk Q ⁻¹' B) := isSaturated_preimage_mk Q B
  have hB_v : Quotient.mk Q ⁻¹' B ∈ v.toFilter := (hv_Q.2 _ hB_sat).mp hB
  have hBc_v : (Quotient.mk Q ⁻¹' B)ᶜ ∈ v.toFilter := hv_mem_gen _ (Or.inl rfl)
  exact Filter.empty_notMem v.toFilter (by simpa using Filter.inter_mem hB_v hBc_v)

end Partitions

theorem main_proof :
    ∀ (X : Type) [Infinite X] (F : Set (Setoid X)) (u : Ultrafilter X),
      IsTypeTwo F → HasHeart F u →
        ∀ P Q : Setoid X, P ∈ F → partitionFiber P u = partitionFiber Q u → Q ∈ F := by
  intro X _ F u hType hHeart P Q hPF hfib
  by_cases hQ_princ : ∃ y0 : X, {z : X | Q.r y0 z} ∈ u.toFilter
  · rcases hQ_princ with ⟨y0, hy0⟩
    exact mem_filter_of_class_mem hType.1 hHeart hy0
  · have hQ_np : ∀ y0 : X, {z : X | Q.r y0 z} ∉ u.toFilter := fun y0 hy0 => hQ_princ ⟨y0, hy0⟩
    by_cases hP_princ : ∃ x0 : X, {z : X | P.r x0 z} ∈ u.toFilter
    · rcases hP_princ with ⟨x0, hx0⟩
      exact False.elim (no_principal_vs_nonprincipal hfib hx0 hQ_np)
    · have hP_np : ∀ x0 : X, {z : X | P.r x0 z} ∉ u.toFilter := fun x0 hx0 => hP_princ ⟨x0, hx0⟩
      let f : X → Quotient P := Quotient.mk P
      let g : X → Quotient Q := Quotient.mk Q
      let p : Ultrafilter (Quotient P) := Ultrafilter.map f u
      let q : Ultrafilter (Quotient Q) := Ultrafilter.map g u
      let MP : Set (Quotient P) :=
        {c | ∃ x1 x2 : X, f x1 = c ∧ f x2 = c ∧ ¬ Q.r x1 x2}
      by_cases hMP : MP ∈ (p : Filter (Quotient P))
      · exfalso
        let tau : Quotient Q → Quotient P :=
          fun d => f (Classical.choose (Quotient.exists_rep d))
        have htau_spec : ∀ d : Quotient Q, ∃ x : X, g x = d ∧ f x = tau d := by
          intro d
          refine ⟨Classical.choose (Quotient.exists_rep d),
            Classical.choose_spec (Quotient.exists_rep d), rfl⟩
        let sig1 : Quotient P → Quotient Q := fun c =>
          if hc : c ∈ MP then g (Classical.choose hc)
          else g (Classical.choose (Quotient.exists_rep c))
        let sig2 : Quotient P → Quotient Q := fun c =>
          if hc : c ∈ MP then g (Classical.choose (Classical.choose_spec hc))
          else g (Classical.choose (Quotient.exists_rep c))
        have hsig1_spec : ∀ c : Quotient P, ∃ x : X, f x = c ∧ g x = sig1 c := by
          intro c
          by_cases hc : c ∈ MP
          · refine ⟨Classical.choose hc, (Classical.choose_spec (Classical.choose_spec hc)).1, ?_⟩
            simp [sig1, hc]
          · refine ⟨Classical.choose (Quotient.exists_rep c),
              Classical.choose_spec (Quotient.exists_rep c), ?_⟩
            simp [sig1, hc]
        have hsig2_spec : ∀ c : Quotient P, ∃ x : X, f x = c ∧ g x = sig2 c := by
          intro c
          by_cases hc : c ∈ MP
          · refine ⟨Classical.choose (Classical.choose_spec hc),
              (Classical.choose_spec (Classical.choose_spec hc)).2.1, ?_⟩
            simp [sig2, hc]
          · refine ⟨Classical.choose (Quotient.exists_rep c),
              Classical.choose_spec (Quotient.exists_rep c), ?_⟩
            simp [sig2, hc]
        have hsig_ne : ∀ c ∈ MP, sig1 c ≠ sig2 c := by
          intro c hc heq
          simp only [sig1, sig2, dif_pos hc] at heq
          have hQr : Q.r (Classical.choose hc) (Classical.choose (Classical.choose_spec hc)) :=
            Quotient.exact heq
          exact (Classical.choose_spec (Classical.choose_spec hc)).2.2 hQr
        have htau_pull : ∀ A : Set (Quotient P),
            A ∈ (p : Filter (Quotient P)) → tau ⁻¹' A ∈ (q : Filter (Quotient Q)) := by
          intro A hAp
          have hA_u : f ⁻¹' A ∈ u.toFilter := hAp
          obtain ⟨B, hBu, hsub⟩ :=
            containment_criterion hQ_np hfib.symm.subset hA_u
          have hB_q : B ∈ (q : Filter (Quotient Q)) := hBu
          refine Filter.mem_of_superset hB_q ?_
          intro d hdB
          rcases htau_spec d with ⟨x, hgx, hfx⟩
          have hxB : x ∈ g ⁻¹' B := by simpa [Set.mem_preimage, hgx] using hdB
          have hxA : x ∈ f ⁻¹' A := hsub hxB
          simpa [Set.mem_preimage, hfx] using hxA
        have hsig1_pull : ∀ B : Set (Quotient Q),
            B ∈ (q : Filter (Quotient Q)) → sig1 ⁻¹' B ∈ (p : Filter (Quotient P)) := by
          intro B hBq
          have hB_u : g ⁻¹' B ∈ u.toFilter := hBq
          obtain ⟨A, hAu, hsub⟩ :=
            containment_criterion hP_np hfib.subset hB_u
          have hA_p : A ∈ (p : Filter (Quotient P)) := hAu
          refine Filter.mem_of_superset hA_p ?_
          intro c hcA
          rcases hsig1_spec c with ⟨x, hfx, hgx⟩
          have hxA : x ∈ f ⁻¹' A := by simpa [Set.mem_preimage, hfx] using hcA
          have hxB : x ∈ g ⁻¹' B := hsub hxA
          simpa [Set.mem_preimage, hgx] using hxB
        have hsig2_pull : ∀ B : Set (Quotient Q),
            B ∈ (q : Filter (Quotient Q)) → sig2 ⁻¹' B ∈ (p : Filter (Quotient P)) := by
          intro B hBq
          have hB_u : g ⁻¹' B ∈ u.toFilter := hBq
          obtain ⟨A, hAu, hsub⟩ :=
            containment_criterion hP_np hfib.subset hB_u
          have hA_p : A ∈ (p : Filter (Quotient P)) := hAu
          refine Filter.mem_of_superset hA_p ?_
          intro c hcA
          rcases hsig2_spec c with ⟨x, hfx, hgx⟩
          have hxA : x ∈ f ⁻¹' A := by simpa [Set.mem_preimage, hfx] using hcA
          have hxB : x ∈ g ⁻¹' B := hsub hxA
          simpa [Set.mem_preimage, hgx] using hxB
        have hfix1 : {d : Quotient Q | sig1 (tau d) = d} ∈ (q : Filter (Quotient Q)) :=
          ultrafilter_fixed_mem q (fun d => sig1 (tau d)) (fun B hB => htau_pull _ (hsig1_pull B hB))
        have hfix2 : {d : Quotient Q | sig2 (tau d) = d} ∈ (q : Filter (Quotient Q)) :=
          ultrafilter_fixed_mem q (fun d => sig2 (tau d)) (fun B hB => htau_pull _ (hsig2_pull B hB))
        have hMP_q : tau ⁻¹' MP ∈ (q : Filter (Quotient Q)) := htau_pull MP hMP
        have hinter :
            ({d : Quotient Q | sig1 (tau d) = d} ∩
             {d : Quotient Q | sig2 (tau d) = d} ∩
             (tau ⁻¹' MP)).Nonempty :=
          Filter.nonempty_of_mem (Filter.inter_mem (Filter.inter_mem hfix1 hfix2) hMP_q)
        rcases hinter with ⟨d, ⟨hd1, hd2⟩, hdMP⟩
        exact hsig_ne (tau d) hdMP (hd1.trans hd2.symm)
      · have hMPc : MPᶜ ∈ (p : Filter (Quotient P)) :=
          Ultrafilter.compl_mem_iff_notMem.mpr hMP
        have hU_mem : f ⁻¹' MPᶜ ∈ u.toFilter := hMPc
        refine mem_filter_of_refine_on_mem hType.1 hHeart hPF hU_mem ?_
        intro x hxU y _ hPxy
        by_contra hnotQ
        have hfx_MP : f x ∈ MP := ⟨x, y, rfl, (Quotient.sound hPxy).symm, hnotQ⟩
        exact hxU hfx_MP

end OMA.Proof_arxiv_2609_26201

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_26201.main :=
  OMA.Proof_arxiv_2609_26201.main_proof
