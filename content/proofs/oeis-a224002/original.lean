import OMAStatements.S_oeis_a224002
import Mathlib

/-!
# OEIS A224002: proof of Barker's g.f. and recurrence

The arrays are read column by column by a finite automaton whose state is the last column
together with three entries of the two columns before it. The array conditions of the statement
are shown to be local conditions on four consecutive columns (`good_iff`; the unimodal
antidiagonals through `uni_iff_nv`), so a(n) is the number of accepted paths of n steps from the
zero state (`a_eq`). The level vectors of the automaton are tabulated up to level 14 and checked
by the kernel; the recurrence of order 9 holds at every live state at level 5 and lifts to every
later level. Controls: a(1) = 81, a(2) = 793, a(3) = 2980, ..., a(14) = 2665051 (`hv1` .. `hv14`),
the entry's first listed terms.
-/

namespace A224002E

open Finset

/-- One transfer step on weight vectors: `W f N w s = ∑ k < N, w (f s k)`. -/
def W (f : ℕ → ℕ → ℕ) (N : ℕ) (w : ℕ → ℕ) (s : ℕ) : ℕ := ∑ k ∈ range N, w (f s k)

theorem sum_sem {α : Type*} [Fintype α] {N : ℕ} (e : α ≃ Fin N)
    (sem : ∀ n : ℕ, (Fin (n + 1) → α) → ℕ) (f : ℕ → ℕ → ℕ) (ι : ℕ → ℕ)
    (h0 : ∀ x : Fin 1 → α, sem 0 x = ι (e (x 0)))
    (hs : ∀ n (x : Fin (n + 2) → α), sem (n + 1) x = f (sem n (Fin.init x)) (e (x (Fin.last _)))) :
    ∀ n (w : ℕ → ℕ), ∑ x : Fin (n + 1) → α, w (sem n x) = ∑ k ∈ range N, (W f N)^[n] w (ι k) := by
  intro n
  induction n with
  | zero =>
    intro w
    rw [← (Equiv.funUnique (Fin 1) α).symm.sum_comp]
    simp only [Function.iterate_zero, id]
    rw [← Fin.sum_univ_eq_sum_range (fun k => w (ι k)), ← e.sum_comp]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [h0]; rfl
  | succ n ih =>
    intro w
    rw [← (Fin.snocEquiv (fun _ => α)).sum_comp, Fintype.sum_prod_type_right]
    have : ∀ y : Fin (n + 1) → α, ∑ c : α, w (sem (n + 1) ((Fin.snocEquiv fun _ => α) (c, y)))
        = W f N w (sem n y) := by
      intro y
      unfold W
      rw [← Fin.sum_univ_eq_sum_range (fun k => w (f (sem n y) k)), ← e.sum_comp]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hs, show ((Fin.snocEquiv fun _ => α) (c, y)) = Fin.snoc y c from
        funext fun i => Fin.snocEquiv_apply _ _ i, Fin.init_snoc, Fin.snoc_last]
    simp_rw [this]
    rw [ih, Function.iterate_succ_apply]

/-- Packed table lookup: field `s` of width `B` bits of the number `V`. -/
def pk (B V s : ℕ) : ℕ := V / 2 ^ (B * s) % 2 ^ B

theorem list_sum_filter (l : List ℕ) (w : ℕ → ℕ) (d : ℕ) (hd : w d = 0) :
    ((l.filter (fun t => t != d)).map w).sum = (l.map w).sum := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    by_cases h : t = d
    · subst h; simp [List.filter_cons, hd, ih]
    · simp [List.filter_cons, h, ih]

theorem sum_range_list (N : ℕ) (g : ℕ → ℕ) : ∑ k ∈ range N, g k = ((List.range N).map g).sum := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]; simp

/-- The transfer step on a live state, through its list of live successors. -/
theorem W_list (f : ℕ → ℕ → ℕ) (N d : ℕ) (w : ℕ → ℕ) (hd : w d = 0) (s : ℕ) (L : List ℕ)
    (hL : ((List.range N).map (f s)).filter (fun t => t != d) = L) :
    W f N w s = (L.map w).sum := by
  unfold W
  rw [← hL, list_sum_filter _ _ _ hd, List.map_map, sum_range_list]
  rfl

theorem iter_dead (f : ℕ → ℕ → ℕ) (N d : ℕ) (hfd : ∀ k < N, f d k = d) (w : ℕ → ℕ) (hw : w d = 0) :
    ∀ j, (W f N)^[j] w d = 0 := by
  intro j
  induction j with
  | zero => exact hw
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    unfold W
    exact Finset.sum_eq_zero fun k hk => by rw [hfd k (Finset.mem_range.mp hk)]; exact ih

section
variable (f : ℕ → ℕ → ℕ) (N d : ℕ) (D : List (ℕ × List ℕ))
  (hD : ∀ p ∈ D, ((List.range N).map (f p.1)).filter (fun t => t != d) = p.2)
  (hcl : ∀ p ∈ D, ∀ t ∈ p.2, t ∈ D.map Prod.fst)
  (hfd : ∀ k < N, f d k = d)

include hD hcl hfd in
theorem iter_table (w : ℕ → ℕ) (hw : w d = 0) (T : ℕ → ℕ → ℕ) (h0 : ∀ p ∈ D, w p.1 = T 0 p.1)
    (J : ℕ) (hT : ∀ j < J, ∀ p ∈ D, (p.2.map (T j)).sum = T (j + 1) p.1) :
    ∀ j ≤ J, ∀ p ∈ D, (W f N)^[j] w p.1 = T j p.1 := by
  intro j
  induction j with
  | zero => intro _ p hp; exact h0 p hp
  | succ j ih =>
    intro hj p hp
    rw [Function.iterate_succ_apply', W_list f N d _ (iter_dead f N d hfd w hw j) p.1 p.2 (hD p hp),
      ← hT j (by omega) p hp]
    congr 1
    apply List.map_congr_left
    intro t ht
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (hcl p hp t ht)
    exact ih (by omega) q hq

/-- A nonnegative linear combination `∑ c * V (m + i) s` over a list of pairs `(c, i)`. -/
def lin (V : ℕ → ℕ → ℕ) (P : List (ℕ × ℕ)) (m s : ℕ) : ℕ := (P.map fun p => p.1 * V (m + p.2) s).sum

theorem lin_succ (w : ℕ → ℕ) (P : List (ℕ × ℕ)) (m s : ℕ) :
    lin (fun j => (W f N)^[j] w) P (m + 1) s
      = ∑ k ∈ range N, lin (fun j => (W f N)^[j] w) P m (f s k) := by
  induction P with
  | nil => simp [lin]
  | cons p P ih =>
    simp only [lin, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Finset.sum_add_distrib, ← Finset.mul_sum,
      show m + 1 + p.2 = (m + p.2) + 1 by omega, Function.iterate_succ_apply']
    rfl

include hD hcl hfd in
theorem rec_lift (w : ℕ → ℕ) (hw : w d = 0) (P Q : List (ℕ × ℕ)) (m0 : ℕ)
    (hbase : ∀ p ∈ D, lin (fun j => (W f N)^[j] w) P m0 p.1 = lin (fun j => (W f N)^[j] w) Q m0 p.1) :
    ∀ m, m0 ≤ m → ∀ p ∈ D,
      lin (fun j => (W f N)^[j] w) P m p.1 = lin (fun j => (W f N)^[j] w) Q m p.1 := by
  have hlin0 : ∀ (P : List (ℕ × ℕ)) m, lin (fun j => (W f N)^[j] w) P m d = 0 := by
    intro P m
    unfold lin
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
    dsimp only
    rw [iter_dead f N d hfd w hw, mul_zero]
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact hbase
  | succ m _ ih =>
    intro p hp
    rw [lin_succ, lin_succ]
    have e1 := W_list f N d (lin (fun j => (W f N)^[j] w) P m) (hlin0 P m) p.1 p.2 (hD p hp)
    have e2 := W_list f N d (lin (fun j => (W f N)^[j] w) Q m) (hlin0 Q m) p.1 p.2 (hD p hp)
    change W f N (lin (fun j => (W f N)^[j] w) P m) p.1 = W f N (lin (fun j => (W f N)^[j] w) Q m) p.1
    rw [e1, e2]
    congr 1
    apply List.map_congr_left
    intro t ht
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (hcl p hp t ht)
    exact ih q hq
end

theorem lin_sum (V : ℕ → ℕ → ℕ) (ι : ℕ → ℕ) (N : ℕ) (P : List (ℕ × ℕ)) (m : ℕ) :
    (P.map fun p => p.1 * ∑ k ∈ range N, V (m + p.2) (ι k)).sum
      = ∑ k ∈ range N, lin V P m (ι k) := by
  induction P with
  | nil => simp [lin]
  | cons p P ih =>
    simp only [lin, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Finset.sum_add_distrib, Finset.mul_sum]

end A224002E

namespace A224002P

open Finset A224002E OMA.S_oeis_a224002

/-- A column of the array. -/
abbrev Clm := Fin 4 → Fin 3
abbrev Col := Fin 3 × Fin 3 × Fin 3 × Fin 3
/-- Automaton state: the entry of row 3 three columns back, the entries of rows 2 and 3 two
columns back, and the last column. -/
abbrev St := Option (Fin 3 × Fin 3 × Fin 3 × Col)

def encC (c : Col) : ℕ := c.1.val + 3 * c.2.1.val + 9 * c.2.2.1.val + 27 * c.2.2.2.val

def enc : St → ℕ
  | none => 2187
  | some (p, q2, q3, c) => encC c + 81 * (p.val + 3 * q2.val + 9 * q3.val)

def decC (k : ℕ) : Col :=
  (⟨k % 3, Nat.mod_lt _ (by norm_num)⟩, ⟨k / 3 % 3, Nat.mod_lt _ (by norm_num)⟩,
    ⟨k / 9 % 3, Nat.mod_lt _ (by norm_num)⟩, ⟨k / 27 % 3, Nat.mod_lt _ (by norm_num)⟩)

def dec (s : ℕ) : St :=
  if s < 2187 then
    some (⟨s / 81 % 3, Nat.mod_lt _ (by norm_num)⟩, ⟨s / 243 % 3, Nat.mod_lt _ (by norm_num)⟩,
      ⟨s / 729 % 3, Nat.mod_lt _ (by norm_num)⟩, decC s)
  else none

set_option maxRecDepth 100000 in
theorem dec_enc : ∀ t : St, dec (enc t) = t := by decide +kernel

set_option maxRecDepth 100000 in
theorem enc_lt : ∀ t : Fin 3 × Fin 3 × Fin 3 × Col, enc (some t) < 2187 := by decide +kernel

theorem dec_zero : dec 0 = some (0, 0, 0, (0, 0, 0, 0)) := by decide

def tup (c : Clm) : Col := (c 0, c 1, c 2, c 3)

/-- The conditions that a new column `d` adds, in terms of the state: rows and diagonals
nondecreasing between the last column `c` and `d`, and no cell of an antidiagonal ending in `d`
smaller than both an earlier and a later cell. -/
def WinS (p q2 q3 : Fin 3) (c d : Col) : Prop :=
  (c.1 ≤ d.1 ∧ c.2.1 ≤ d.2.1 ∧ c.2.2.1 ≤ d.2.2.1 ∧ c.2.2.2 ≤ d.2.2.2) ∧
    (c.1 ≤ d.2.1 ∧ c.2.1 ≤ d.2.2.1 ∧ c.2.2.1 ≤ d.2.2.2) ∧
    ¬ (c.2.2.1 < q3 ∧ c.2.2.1 < d.2.1) ∧
    ¬ (c.2.1 < q2 ∧ c.2.1 < d.1) ∧
    ¬ (q2 < p ∧ q2 < d.1) ∧
    ¬ (c.2.1 < p ∧ c.2.1 < d.1)

instance (p q2 q3 : Fin 3) (c d : Col) : Decidable (WinS p q2 q3 c d) :=
  inferInstanceAs (Decidable (
    (c.1 ≤ d.1 ∧ c.2.1 ≤ d.2.1 ∧ c.2.2.1 ≤ d.2.2.1 ∧ c.2.2.2 ≤ d.2.2.2) ∧
    (c.1 ≤ d.2.1 ∧ c.2.1 ≤ d.2.2.1 ∧ c.2.2.1 ≤ d.2.2.2) ∧
    ¬ (c.2.2.1 < q3 ∧ c.2.2.1 < d.2.1) ∧
    ¬ (c.2.1 < q2 ∧ c.2.1 < d.1) ∧
    ¬ (q2 < p ∧ q2 < d.1) ∧
    ¬ (c.2.1 < p ∧ c.2.1 < d.1)))

/-- The same conditions on four consecutive columns `a`, `b`, `c`, `d`. -/
def Win (a b c d : Clm) : Prop := WinS (a 3) (b 2) (b 3) (tup c) (tup d)

theorem win_iff (a b c d : Clm) : Win a b c d ↔
    ((c 0 ≤ d 0 ∧ c 1 ≤ d 1 ∧ c 2 ≤ d 2 ∧ c 3 ≤ d 3) ∧ (c 0 ≤ d 1 ∧ c 1 ≤ d 2 ∧ c 2 ≤ d 3) ∧
      ¬ (c 2 < b 3 ∧ c 2 < d 1) ∧ ¬ (c 1 < b 2 ∧ c 1 < d 0) ∧
      ¬ (b 2 < a 3 ∧ b 2 < d 0) ∧ ¬ (c 1 < a 3 ∧ c 1 < d 0)) := Iff.rfl

def step : St → Col → St
  | none, _ => none
  | some (p, q2, q3, c), d => if WinS p q2 q3 c d then some (q3, c.2.2.1, c.2.2.2, d) else none

def f (s k : ℕ) : ℕ := enc (step (dec s) (decC k))
def ι (k : ℕ) : ℕ := f 0 k
def acc (s : ℕ) : ℕ := if s < 2187 then 1 else 0

theorem W_zero (w : ℕ → ℕ) : W f 81 w 0 = ∑ k ∈ range 81, w (ι k) := rfl

def e : Clm ≃ Fin 81 := finFunctionFinEquiv

theorem e_val (c : Clm) : (e c : ℕ) = (c 0).val + 3 * (c 1).val + 9 * (c 2).val + 27 * (c 3).val := by
  unfold e
  rw [finFunctionFinEquiv_apply, Fin.sum_univ_four]
  have h0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have h1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have h2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [h0, h1, h2, h3]
  ring

theorem decC_e (c : Clm) : decC (e c) = tup c := by
  rw [e_val]
  have h0 := (c 0).isLt
  have h1 := (c 1).isLt
  have h2 := (c 2).isLt
  have h3 := (c 3).isLt
  simp only [decC, tup, Prod.mk.injEq, Fin.ext_iff]
  omega

/-! The columns, padded on the left by three zero columns: `pad x (j + 3) = x j`. -/

def pad {L : ℕ} (x : Fin L → Clm) (m : ℕ) : Clm :=
  if h : 3 ≤ m ∧ m < L + 3 then x ⟨m - 3, by omega⟩ else fun _ => 0

theorem pad_at {L : ℕ} (x : Fin L → Clm) (j : Fin L) (m : ℕ) (h : m = j.val + 3) : pad x m = x j := by
  subst h
  unfold pad
  rw [dif_pos ⟨by omega, by have := j.isLt; omega⟩]
  exact congrArg x (Fin.ext (by show j.val + 3 - 3 = j.val; omega))

theorem pad_nat {L : ℕ} (x : Fin L → Clm) (k : ℕ) (hk : k < L) : pad x (k + 3) = x ⟨k, hk⟩ :=
  pad_at x ⟨k, hk⟩ (k + 3) rfl

theorem pad_low {L : ℕ} (x : Fin L → Clm) (m : ℕ) (h : m < 3) : pad x m = fun _ => 0 := by
  unfold pad
  rw [dif_neg (by omega)]

theorem pad_init {L : ℕ} (x : Fin (L + 1) → Clm) (m : ℕ) (h : m < L + 3) :
    pad (Fin.init x) m = pad x m := by
  unfold pad
  by_cases h3 : 3 ≤ m
  · rw [dif_pos ⟨h3, h⟩, dif_pos ⟨h3, by omega⟩]
    rfl
  · rw [dif_neg (by omega), dif_neg (by omega)]

/-- The local form of the array conditions: every column, with the three (padded) columns before
it, satisfies `Win`. -/
def GoodP {L : ℕ} (x : Fin L → Clm) : Prop :=
  ∀ k, k < L → Win (pad x k) (pad x (k + 1)) (pad x (k + 2)) (pad x (k + 3))

theorem GoodP_snoc {L : ℕ} (x : Fin (L + 1) → Clm) :
    GoodP x ↔ GoodP (Fin.init x) ∧ Win (pad x L) (pad x (L + 1)) (pad x (L + 2)) (pad x (L + 3)) := by
  constructor
  · intro H
    refine ⟨fun k hk => ?_, H L (by omega)⟩
    rw [pad_init x k (by omega), pad_init x (k + 1) (by omega), pad_init x (k + 2) (by omega),
      pad_init x (k + 3) (by omega)]
    exact H k (by omega)
  · rintro ⟨H, Hl⟩ k hk
    by_cases hkL : k < L
    · have h := H k hkL
      rw [pad_init x k (by omega), pad_init x (k + 1) (by omega), pad_init x (k + 2) (by omega),
        pad_init x (k + 3) (by omega)] at h
      exact h
    · obtain rfl : k = L := by omega
      exact Hl

/-! Unimodal antidiagonals: the definition of the statement against "no cell is smaller than
both an earlier and a later cell of its antidiagonal". -/

def NV {L : ℕ} (x : Fin L → Clm) : Prop :=
  ∀ (j1 j2 j3 : Fin L) (i1 i2 i3 : Fin 4), (i1 : ℕ) + j1 = i2 + j2 → (i2 : ℕ) + j2 = i3 + j3 →
    (j1 : ℕ) < j2 → (j2 : ℕ) < j3 → ¬ (x j2 i2 < x j1 i1 ∧ x j2 i2 < x j3 i3)

theorem uni_iff_nv {L : ℕ} (x : Fin L → Clm) : AntidiagonalsUnimodal x ↔ NV x := by
  constructor
  · rintro H j1 j2 j3 i1 i2 i3 h12 h23 hlt1 hlt2 ⟨ha, hb⟩
    obtain ⟨m, hm⟩ := H ((i2 : ℕ) + j2)
    by_cases hc : (j2 : ℕ) ≤ m
    · exact absurd ((hm j1 j2 i1 i2 h12 rfl hlt1.le).1 hc) (not_le.mpr ha)
    · exact absurd ((hm j2 j3 i2 i3 rfl h23.symm hlt2.le).2 (by omega)) (not_le.mpr hb)
  · intro H d
    by_cases hS : ∃ (j : Fin L) (i : Fin 4), (i : ℕ) + j = d
    · obtain ⟨j0, i0, h0⟩ := hS
      obtain ⟨⟨jm, im⟩, hmem, hmax⟩ := Finset.exists_max_image
        (Finset.univ.filter fun c : Fin L × Fin 4 => (c.2 : ℕ) + c.1 = d) (fun c => x c.1 c.2)
        ⟨(j0, i0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
      have hmd : (im : ℕ) + jm = d := (Finset.mem_filter.mp hmem).2
      have hmax' : ∀ (j : Fin L) (i : Fin 4), (i : ℕ) + j = d → x j i ≤ x jm im := fun j i h =>
        hmax (j, i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      refine ⟨(jm : ℕ), fun j j' i i' h h' hjj => ⟨fun hle => ?_, fun hge => ?_⟩⟩
      · by_contra hcon
        rw [not_le] at hcon
        have hne1 : (j : ℕ) ≠ j' := by
          intro heq
          have hj : j = j' := Fin.ext heq
          have hi : i = i' := Fin.ext (by omega)
          subst hj
          subst hi
          exact lt_irrefl _ hcon
        have hne2 : (j' : ℕ) ≠ jm := by
          intro heq
          have hj : j' = jm := Fin.ext heq
          have hi : i' = im := Fin.ext (by omega)
          subst hj
          subst hi
          exact absurd (hmax' j i h) (not_le.mpr hcon)
        exact H j j' jm i i' im (by omega) (by omega) (by omega) (by omega)
          ⟨hcon, lt_of_lt_of_le hcon (hmax' j i h)⟩
      · by_contra hcon
        rw [not_le] at hcon
        have hne1 : (j : ℕ) ≠ j' := by
          intro heq
          have hj : j = j' := Fin.ext heq
          have hi : i = i' := Fin.ext (by omega)
          subst hj
          subst hi
          exact lt_irrefl _ hcon
        have hne2 : (jm : ℕ) ≠ j := by
          intro heq
          have hj : jm = j := Fin.ext heq
          have hi : im = i := Fin.ext (by omega)
          subst hj
          subst hi
          exact absurd (hmax' j' i' h') (not_le.mpr hcon)
        exact H jm j j' im i i' (by omega) (by omega) (by omega) (by omega)
          ⟨lt_of_lt_of_le hcon (hmax' j' i' h'), hcon⟩
    · exact ⟨0, fun j j' i i' h _ _ => absurd ⟨j, i, h⟩ hS⟩

/-- The array conditions of the statement are the local conditions of the automaton. -/
theorem good_iff {L : ℕ} (x : Fin L → Clm) :
    (RowsDiagsNondecreasing x ∧ AntidiagonalsUnimodal x) ↔ GoodP x := by
  rw [uni_iff_nv]
  constructor
  · rintro ⟨hA, hN⟩ k hk
    have hd : pad x (k + 3) = x ⟨k, hk⟩ := pad_nat x k hk
    have hc : ∀ h1 : 1 ≤ k, pad x (k + 2) = x ⟨k - 1, by omega⟩ := fun h1 => by
      have h := pad_nat x (k - 1) (by omega)
      rwa [show k - 1 + 3 = k + 2 by omega] at h
    have hb : ∀ h2 : 2 ≤ k, pad x (k + 1) = x ⟨k - 2, by omega⟩ := fun h2 => by
      have h := pad_nat x (k - 2) (by omega)
      rwa [show k - 2 + 3 = k + 1 by omega] at h
    have ha : ∀ h3 : 3 ≤ k, pad x k = x ⟨k - 3, by omega⟩ := fun h3 => by
      have h := pad_nat x (k - 3) (by omega)
      rwa [show k - 3 + 3 = k by omega] at h
    have hblk : ∀ i i' : Fin 4, ((i' : ℕ) = i ∨ (i' : ℕ) = i + 1) →
        pad x (k + 2) i ≤ pad x (k + 3) i' := by
      intro i i' hi
      by_cases h1 : 1 ≤ k
      · rw [hc h1, hd]
        have hadj := hA ⟨k - 1, by omega⟩ ⟨k, hk⟩ (by show k = k - 1 + 1; omega)
        rcases hi with hi | hi
        · obtain rfl : i' = i := Fin.ext hi
          exact hadj.1 _
        · exact hadj.2 i i' hi
      · rw [pad_low x (k + 2) (by omega)]
        exact Fin.zero_le _
    have t12 : ∀ i1 i2 i3 : Fin 4, (i1 : ℕ) = i2 + 1 → (i2 : ℕ) = i3 + 1 →
        ¬ (pad x (k + 2) i2 < pad x (k + 1) i1 ∧ pad x (k + 2) i2 < pad x (k + 3) i3) := by
      intro i1 i2 i3 e1 e2
      by_cases h2 : 2 ≤ k
      · rw [hc (by omega), hb h2, hd]
        exact hN ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩ ⟨k, hk⟩ i1 i2 i3
          (by show (i1 : ℕ) + (k - 2) = i2 + (k - 1); omega)
          (by show (i2 : ℕ) + (k - 1) = i3 + k; omega)
          (by show k - 2 < k - 1; omega) (by show k - 1 < k; omega)
      · rintro ⟨h, -⟩
        rw [pad_low x (k + 1) (by omega)] at h
        exact Fin.not_lt_zero _ h
    have t3 : ¬ (pad x (k + 1) 2 < pad x k 3 ∧ pad x (k + 1) 2 < pad x (k + 3) 0) := by
      by_cases h3 : 3 ≤ k
      · rw [hb (by omega), ha h3, hd]
        exact hN ⟨k - 3, by omega⟩ ⟨k - 2, by omega⟩ ⟨k, hk⟩ 3 2 0
          (by show 3 + (k - 3) = 2 + (k - 2); omega)
          (by show 2 + (k - 2) = 0 + k; omega)
          (by show k - 3 < k - 2; omega) (by show k - 2 < k; omega)
      · rintro ⟨h, -⟩
        rw [pad_low x k (by omega)] at h
        exact Fin.not_lt_zero _ h
    have t4 : ¬ (pad x (k + 2) 1 < pad x k 3 ∧ pad x (k + 2) 1 < pad x (k + 3) 0) := by
      by_cases h3 : 3 ≤ k
      · rw [hc (by omega), ha h3, hd]
        exact hN ⟨k - 3, by omega⟩ ⟨k - 1, by omega⟩ ⟨k, hk⟩ 3 1 0
          (by show 3 + (k - 3) = 1 + (k - 1); omega)
          (by show 1 + (k - 1) = 0 + k; omega)
          (by show k - 3 < k - 1; omega) (by show k - 1 < k; omega)
      · rintro ⟨h, -⟩
        rw [pad_low x k (by omega)] at h
        exact Fin.not_lt_zero _ h
    rw [win_iff]
    exact ⟨⟨hblk 0 0 (Or.inl rfl), hblk 1 1 (Or.inl rfl), hblk 2 2 (Or.inl rfl), hblk 3 3 (Or.inl rfl)⟩,
      ⟨hblk 0 1 (Or.inr rfl), hblk 1 2 (Or.inr rfl), hblk 2 3 (Or.inr rfl)⟩,
      t12 3 2 1 rfl rfl, t12 2 1 0 rfl rfl, t3, t4⟩
  · intro H
    constructor
    · intro j j' hjj
      have hw := (win_iff _ _ _ _).mp (H j' j'.isLt)
      rw [pad_at x j' ((j' : ℕ) + 3) rfl, pad_at x j ((j' : ℕ) + 2) (by omega)] at hw
      obtain ⟨⟨h00, h11, h22, h33⟩, ⟨h01, h12, h23⟩, -⟩ := hw
      refine ⟨fun i => ?_, fun i i' hi => ?_⟩
      · have hb := i.isLt
        have hcs : (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (i : ℕ) = 2 ∨ (i : ℕ) = 3 := by omega
        rcases hcs with h | h | h | h
        · obtain rfl : i = 0 := Fin.ext h
          exact h00
        · obtain rfl : i = 1 := Fin.ext h
          exact h11
        · obtain rfl : i = 2 := Fin.ext h
          exact h22
        · obtain rfl : i = 3 := Fin.ext h
          exact h33
      · have hb := i.isLt
        have hb' := i'.isLt
        have hcs : ((i : ℕ) = 0 ∧ (i' : ℕ) = 1) ∨ ((i : ℕ) = 1 ∧ (i' : ℕ) = 2) ∨
            ((i : ℕ) = 2 ∧ (i' : ℕ) = 3) := by omega
        rcases hcs with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
        · obtain rfl : i = 0 := Fin.ext h
          obtain rfl : i' = 1 := Fin.ext h'
          exact h01
        · obtain rfl : i = 1 := Fin.ext h
          obtain rfl : i' = 2 := Fin.ext h'
          exact h12
        · obtain rfl : i = 2 := Fin.ext h
          obtain rfl : i' = 3 := Fin.ext h'
          exact h23
    · intro j1 j2 j3 i1 i2 i3 e12 e23 l12 l23
      have hw := (win_iff _ _ _ _).mp (H j3 j3.isLt)
      rw [pad_at x j3 ((j3 : ℕ) + 3) rfl] at hw
      obtain ⟨-, -, t1, t2, t3, t4⟩ := hw
      have b1 := i1.isLt
      have b2 := i2.isLt
      have b3 := i3.isLt
      have hcs : ((i1 : ℕ) = 3 ∧ (i2 : ℕ) = 2 ∧ (i3 : ℕ) = 1) ∨
          ((i1 : ℕ) = 2 ∧ (i2 : ℕ) = 1 ∧ (i3 : ℕ) = 0) ∨
          ((i1 : ℕ) = 3 ∧ (i2 : ℕ) = 2 ∧ (i3 : ℕ) = 0) ∨
          ((i1 : ℕ) = 3 ∧ (i2 : ℕ) = 1 ∧ (i3 : ℕ) = 0) := by omega
      rcases hcs with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · have p2 : (j3 : ℕ) + 2 = j2 + 3 := by omega
        have p1 : (j3 : ℕ) + 1 = j1 + 3 := by omega
        obtain rfl : i1 = 3 := Fin.ext h1
        obtain rfl : i2 = 2 := Fin.ext h2
        obtain rfl : i3 = 1 := Fin.ext h3
        rw [pad_at x j2 _ p2, pad_at x j1 _ p1] at t1
        exact t1
      · have p2 : (j3 : ℕ) + 2 = j2 + 3 := by omega
        have p1 : (j3 : ℕ) + 1 = j1 + 3 := by omega
        obtain rfl : i1 = 2 := Fin.ext h1
        obtain rfl : i2 = 1 := Fin.ext h2
        obtain rfl : i3 = 0 := Fin.ext h3
        rw [pad_at x j2 _ p2, pad_at x j1 _ p1] at t2
        exact t2
      · have p2 : (j3 : ℕ) + 1 = j2 + 3 := by omega
        have p1 : (j3 : ℕ) = j1 + 3 := by omega
        obtain rfl : i1 = 3 := Fin.ext h1
        obtain rfl : i2 = 2 := Fin.ext h2
        obtain rfl : i3 = 0 := Fin.ext h3
        rw [pad_at x j2 _ p2, pad_at x j1 _ p1] at t3
        exact t3
      · have p2 : (j3 : ℕ) + 2 = j2 + 3 := by omega
        have p1 : (j3 : ℕ) = j1 + 3 := by omega
        obtain rfl : i1 = 3 := Fin.ext h1
        obtain rfl : i2 = 1 := Fin.ext h2
        obtain rfl : i3 = 0 := Fin.ext h3
        rw [pad_at x j2 _ p2, pad_at x j1 _ p1] at t4
        exact t4

/-! The state of the automaton after reading the columns of `x`. -/

open Classical in
noncomputable def semS {n : ℕ} (x : Fin (n + 1) → Clm) : St :=
  if GoodP x then
    some ((pad x (n + 1)) 3, (pad x (n + 2)) 2, (pad x (n + 2)) 3, tup (pad x (n + 3)))
  else none

noncomputable def sem (n : ℕ) (x : Fin (n + 1) → Clm) : ℕ := enc (semS x)

open Classical in
theorem semS_succ {n : ℕ} (x : Fin (n + 2) → Clm) :
    semS x = step (semS (Fin.init x)) (tup (x (Fin.last _))) := by
  have hl : x (Fin.last _) = pad x (n + 4) := (pad_at x (Fin.last _) (n + 4) rfl).symm
  have hsn := GoodP_snoc x
  unfold semS
  rw [pad_init x (n + 1) (by omega), pad_init x (n + 2) (by omega), pad_init x (n + 3) (by omega), hl]
  by_cases hy : GoodP (Fin.init x)
  · rw [if_pos hy]
    simp only [step]
    by_cases h1 : GoodP x
    · rw [if_pos h1]
      split_ifs with h2
      · rfl
      · exact absurd (hsn.mp h1).2 h2
    · rw [if_neg h1]
      split_ifs with h2
      · exact absurd (hsn.mpr ⟨hy, h2⟩) h1
      · rfl
  · rw [if_neg hy, if_neg (fun h => hy (hsn.mp h).1)]
    rfl

theorem sem_succ (n : ℕ) (x : Fin (n + 2) → Clm) :
    sem (n + 1) x = f (sem n (Fin.init x)) (e (x (Fin.last _))) := by
  unfold sem f
  rw [dec_enc, decC_e, semS_succ]

open Classical in
theorem semS_zero (x : Fin 1 → Clm) : semS x = step (some (0, 0, 0, (0, 0, 0, 0))) (tup (x 0)) := by
  have h0 : pad x 3 = x 0 := pad_at x 0 3 rfl
  have hg : GoodP x ↔ Win (pad x 0) (pad x 1) (pad x 2) (pad x 3) :=
    ⟨fun H => H 0 (by norm_num), fun H k hk => by
      obtain rfl : k = 0 := by omega
      exact H⟩
  rw [pad_low x 0 (by norm_num), pad_low x 1 (by norm_num), pad_low x 2 (by norm_num), h0] at hg
  show (if GoodP x then some ((pad x 1) 3, (pad x 2) 2, (pad x 2) 3, tup (pad x 3)) else none) = _
  rw [pad_low x 1 (by norm_num), pad_low x 2 (by norm_num), h0]
  simp only [step]
  by_cases h1 : GoodP x
  · rw [if_pos h1]
    split_ifs with h2
    · rfl
    · exact absurd (hg.mp h1) h2
  · rw [if_neg h1]
    split_ifs with h2
    · exact absurd (hg.mpr h2) h1
    · rfl

theorem sem_zero (x : Fin 1 → Clm) : sem 0 x = ι (e (x 0)) := by
  unfold sem ι f
  rw [decC_e, dec_zero, semS_zero]

open Classical in
theorem acc_sem (n : ℕ) (x : Fin (n + 1) → Clm) :
    acc (sem n x) = @ite _ (RowsDiagsNondecreasing x ∧ AntidiagonalsUnimodal x)
      (Classical.propDecidable _) 1 0 := by
  unfold acc sem semS
  by_cases h : GoodP x
  · rw [if_pos h, if_pos ((good_iff x).mpr h), if_pos (enc_lt _)]
  · rw [if_neg h, if_neg (fun hg => h ((good_iff x).mp hg))]
    decide

/-- a(n + 1) is the number of accepted paths of n + 1 steps from the zero state. -/
theorem a_eq (n : ℕ) : a (n + 1) = (W f 81)^[n + 1] acc 0 := by
  classical
  unfold a
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    Function.iterate_succ_apply', W_zero, ← sum_sem e sem f ι sem_zero sem_succ n acc]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [acc_sem]
  try congr 1

theorem a_it (k : ℕ) (hk : 1 ≤ k) : (W f 81)^[k] acc 0 = a k := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  exact (a_eq n).symm

/-! Kernel tables: the live states with their live successors, and packed level vectors. -/

def B : ℕ := 23

def D : List (ℕ × List ℕ) := [(0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80]), (1, [4, 5, 7, 8, 13, 14, 16, 17, 22, 23, 25, 26, 31, 32, 34, 35, 40, 41, 43, 44, 49, 50, 52, 53, 58, 59, 61, 62, 67, 68, 70, 71, 76, 77, 79, 80]), (2, [8, 17, 26, 35, 44, 53, 62, 71, 80]), (3, [12, 13, 14, 15, 16, 17, 21, 22, 23, 24, 25, 26, 39, 40, 41, 42, 43, 44, 48, 49, 50, 51, 52, 53, 66, 67, 68, 69, 70, 71, 75, 76, 77, 78, 79, 80]), (4, [13, 14, 16, 17, 22, 23, 25, 26, 40, 41, 43, 44, 49, 50, 52, 53, 67, 68, 70, 71, 76, 77, 79, 80]), (5, [17, 26, 44, 53, 71, 80]), (6, [24, 25, 26, 51, 52, 53, 78, 79, 80]), (7, [25, 26, 52, 53, 79, 80]), (8, [26, 53, 80]), (9, [279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323]), (10, [283, 284, 286, 287, 292, 293, 295, 296, 310, 311, 313, 314, 319, 320, 322, 323]), (11, [287, 296, 314, 323]), (12, [282, 283, 284, 285, 286, 287, 291, 292, 293, 294, 295, 296, 309, 310, 311, 312, 313, 314, 318, 319, 320, 321, 322, 323]), (13, [283, 284, 286, 287, 292, 293, 295, 296, 310, 311, 313, 314, 319, 320, 322, 323]), (14, [287, 296, 314, 323]), (15, [294, 295, 296, 321, 322, 323]), (16, [295, 296, 322, 323]), (17, [296, 323]), (18, [558, 559, 560, 561, 562, 563, 564, 565, 566]), (19, [562, 563, 565, 566]), (20, [566]), (21, [561, 562, 563, 564, 565, 566]), (22, [562, 563, 565, 566]), (23, [566]), (24, [564, 565, 566]), (25, [565, 566]), (26, [566]), (27, [756, 757, 758, 759, 760, 761, 762, 763, 764, 765, 766, 767, 768, 769, 770, 771, 772, 773, 774, 775, 776, 777, 778, 779, 780, 781, 782, 783, 784, 785, 786, 787, 788, 789, 790, 791, 792, 793, 794, 795, 796, 797, 798, 799, 800, 801, 802, 803, 804, 805, 806, 807, 808, 809]), (28, [760, 761, 763, 764, 769, 770, 772, 773, 778, 779, 781, 782, 787, 788, 790, 791, 796, 797, 799, 800, 805, 806, 808, 809]), (29, [764, 773, 782, 791, 800, 809]), (30, [768, 769, 770, 771, 772, 773, 777, 778, 779, 780, 781, 782, 795, 796, 797, 798, 799, 800, 804, 805, 806, 807, 808, 809]), (31, [769, 770, 772, 773, 778, 779, 781, 782, 796, 797, 799, 800, 805, 806, 808, 809]), (32, [773, 782, 800, 809]), (33, [780, 781, 782, 807, 808, 809]), (34, [781, 782, 808, 809]), (35, [782, 809]), (36, [1008, 1009, 1010, 1011, 1012, 1013, 1014, 1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022, 1023, 1024, 1025, 1035, 1036, 1037, 1038, 1039, 1040, 1041, 1042, 1043, 1044, 1045, 1046, 1047, 1048, 1049, 1050, 1051, 1052]), (37, [1012, 1013, 1015, 1016, 1021, 1022, 1024, 1025, 1039, 1040, 1042, 1043, 1048, 1049, 1051, 1052]), (38, [1016, 1025, 1043, 1052]), (39, [1011, 1012, 1013, 1014, 1015, 1016, 1020, 1021, 1022, 1023, 1024, 1025, 1038, 1039, 1040, 1041, 1042, 1043, 1047, 1048, 1049, 1050, 1051, 1052]), (40, [1012, 1013, 1015, 1016, 1021, 1022, 1024, 1025, 1039, 1040, 1042, 1043, 1048, 1049, 1051, 1052]), (41, [1016, 1025, 1043, 1052]), (42, [1023, 1024, 1025, 1050, 1051, 1052]), (43, [1024, 1025, 1051, 1052]), (44, [1025, 1052]), (45, [1287, 1288, 1289, 1290, 1291, 1292, 1293, 1294, 1295]), (46, [1291, 1292, 1294, 1295]), (47, [1295]), (48, [1290, 1291, 1292, 1293, 1294, 1295]), (49, [1291, 1292, 1294, 1295]), (50, [1295]), (51, [1293, 1294, 1295]), (52, [1294, 1295]), (53, [1295]), (54, [1512, 1513, 1514, 1515, 1516, 1517, 1518, 1519, 1520, 1521, 1522, 1523, 1524, 1525, 1526, 1527, 1528, 1529, 1530, 1531, 1532, 1533, 1534, 1535, 1536, 1537, 1538]), (55, [1516, 1517, 1519, 1520, 1525, 1526, 1528, 1529, 1534, 1535, 1537, 1538]), (56, [1520, 1529, 1538]), (57, [1524, 1525, 1526, 1527, 1528, 1529, 1533, 1534, 1535, 1536, 1537, 1538]), (58, [1525, 1526, 1528, 1529, 1534, 1535, 1537, 1538]), (59, [1529, 1538]), (60, [1536, 1537, 1538]), (61, [1537, 1538]), (62, [1538]), (63, [1764, 1765, 1766, 1767, 1768, 1769, 1770, 1771, 1772, 1773, 1774, 1775, 1776, 1777, 1778, 1779, 1780, 1781]), (64, [1768, 1769, 1771, 1772, 1777, 1778, 1780, 1781]), (65, [1772, 1781]), (66, [1767, 1768, 1769, 1770, 1771, 1772, 1776, 1777, 1778, 1779, 1780, 1781]), (67, [1768, 1769, 1771, 1772, 1777, 1778, 1780, 1781]), (68, [1772, 1781]), (69, [1779, 1780, 1781]), (70, [1780, 1781]), (71, [1781]), (72, [2016, 2017, 2018, 2019, 2020, 2021, 2022, 2023, 2024]), (73, [2020, 2021, 2023, 2024]), (74, [2024]), (75, [2019, 2020, 2021, 2022, 2023, 2024]), (76, [2020, 2021, 2023, 2024]), (77, [2024]), (78, [2022, 2023, 2024]), (79, [2023, 2024]), (80, [2024]), (279, [1008, 1011, 1014, 1017, 1020, 1023, 1035, 1038, 1041, 1044, 1047, 1050]), (280, []), (281, []), (282, [1011, 1012, 1013, 1014, 1015, 1016, 1020, 1021, 1022, 1023, 1024, 1025, 1038, 1039, 1040, 1041, 1042, 1043, 1047, 1048, 1049, 1050, 1051, 1052]), (283, [1012, 1013, 1015, 1016, 1021, 1022, 1024, 1025, 1039, 1040, 1042, 1043, 1048, 1049, 1051, 1052]), (284, [1016, 1025, 1043, 1052]), (285, [1023, 1024, 1025, 1050, 1051, 1052]), (286, [1024, 1025, 1051, 1052]), (287, [1025, 1052]), (288, [1287, 1290, 1293]), (289, []), (290, []), (291, [1290, 1291, 1292, 1293, 1294, 1295]), (292, [1291, 1292, 1294, 1295]), (293, [1295]), (294, [1293, 1294, 1295]), (295, [1294, 1295]), (296, [1295]), (306, [1764, 1767, 1770, 1773, 1776, 1779]), (307, []), (308, []), (309, [1767, 1768, 1769, 1770, 1771, 1772, 1776, 1777, 1778, 1779, 1780, 1781]), (310, [1768, 1769, 1771, 1772, 1777, 1778, 1780, 1781]), (311, [1772, 1781]), (312, [1779, 1780, 1781]), (313, [1780, 1781]), (314, [1781]), (315, [2016, 2019, 2022]), (316, []), (317, []), (318, [2019, 2020, 2021, 2022, 2023, 2024]), (319, [2020, 2021, 2023, 2024]), (320, [2024]), (321, [2022, 2023, 2024]), (322, [2023, 2024]), (323, [2024]), (558, [2016, 2019, 2022]), (559, []), (560, []), (561, [2019, 2020, 2022, 2023]), (562, [2020, 2023]), (563, []), (564, [2022, 2023, 2024]), (565, [2023, 2024]), (566, [2024]), (756, [837, 838, 839, 846, 847, 848, 855, 856, 857, 864, 865, 866, 873, 874, 875, 882, 883, 884]), (757, []), (758, []), (759, []), (760, []), (761, []), (762, []), (763, []), (764, []), (765, [1089, 1090, 1091, 1092, 1093, 1094, 1095, 1096, 1097, 1098, 1099, 1100, 1101, 1102, 1103, 1104, 1105, 1106, 1116, 1117, 1118, 1119, 1120, 1121, 1122, 1123, 1124, 1125, 1126, 1127, 1128, 1129, 1130, 1131, 1132, 1133]), (766, [1093, 1094, 1096, 1097, 1102, 1103, 1105, 1106, 1120, 1121, 1123, 1124, 1129, 1130, 1132, 1133]), (767, [1097, 1106, 1124, 1133]), (768, [1092, 1093, 1094, 1095, 1096, 1097, 1101, 1102, 1103, 1104, 1105, 1106, 1119, 1120, 1121, 1122, 1123, 1124, 1128, 1129, 1130, 1131, 1132, 1133]), (769, [1093, 1094, 1096, 1097, 1102, 1103, 1105, 1106, 1120, 1121, 1123, 1124, 1129, 1130, 1132, 1133]), (770, [1097, 1106, 1124, 1133]), (771, [1104, 1105, 1106, 1131, 1132, 1133]), (772, [1105, 1106, 1132, 1133]), (773, [1106, 1133]), (774, [1368, 1369, 1370, 1371, 1372, 1373, 1374, 1375, 1376]), (775, [1372, 1373, 1375, 1376]), (776, [1376]), (777, [1371, 1372, 1373, 1374, 1375, 1376]), (778, [1372, 1373, 1375, 1376]), (779, [1376]), (780, [1374, 1375, 1376]), (781, [1375, 1376]), (782, [1376]), (783, [1593, 1594, 1595, 1602, 1603, 1604, 1611, 1612, 1613]), (784, []), (785, []), (786, []), (787, []), (788, []), (789, []), (790, []), (791, []), (792, [1845, 1846, 1847, 1848, 1849, 1850, 1851, 1852, 1853, 1854, 1855, 1856, 1857, 1858, 1859, 1860, 1861, 1862]), (793, [1849, 1850, 1852, 1853, 1858, 1859, 1861, 1862]), (794, [1853, 1862]), (795, [1848, 1849, 1850, 1851, 1852, 1853, 1857, 1858, 1859, 1860, 1861, 1862]), (796, [1849, 1850, 1852, 1853, 1858, 1859, 1861, 1862]), (797, [1853, 1862]), (798, [1860, 1861, 1862]), (799, [1861, 1862]), (800, [1862]), (801, [2097, 2098, 2099, 2100, 2101, 2102, 2103, 2104, 2105]), (802, [2101, 2102, 2104, 2105]), (803, [2105]), (804, [2100, 2101, 2102, 2103, 2104, 2105]), (805, [2101, 2102, 2104, 2105]), (806, [2105]), (807, [2103, 2104, 2105]), (808, [2104, 2105]), (809, [2105]), (837, [837, 846, 855, 864, 873, 882]), (838, []), (839, []), (846, [1089, 1092, 1095, 1098, 1101, 1104, 1116, 1119, 1122, 1125, 1128, 1131]), (847, []), (848, []), (855, [1368, 1371, 1374]), (856, []), (857, []), (864, [1593, 1602, 1611]), (865, []), (866, []), (873, [1845, 1848, 1851, 1854, 1857, 1860]), (874, []), (875, []), (882, [2097, 2100, 2103]), (883, []), (884, []), (1008, [1089, 1092, 1095, 1098, 1101, 1104, 1116, 1119, 1122, 1125, 1128, 1131]), (1009, []), (1010, []), (1011, [1092, 1093, 1094, 1095, 1096, 1097, 1101, 1102, 1103, 1104, 1105, 1106, 1119, 1120, 1121, 1122, 1123, 1124, 1128, 1129, 1130, 1131, 1132, 1133]), (1012, [1093, 1094, 1096, 1097, 1102, 1103, 1105, 1106, 1120, 1121, 1123, 1124, 1129, 1130, 1132, 1133]), (1013, [1097, 1106, 1124, 1133]), (1014, [1104, 1105, 1106, 1131, 1132, 1133]), (1015, [1105, 1106, 1132, 1133]), (1016, [1106, 1133]), (1017, [1368, 1371, 1374]), (1018, []), (1019, []), (1020, [1371, 1372, 1373, 1374, 1375, 1376]), (1021, [1372, 1373, 1375, 1376]), (1022, [1376]), (1023, [1374, 1375, 1376]), (1024, [1375, 1376]), (1025, [1376]), (1035, [1845, 1848, 1851, 1854, 1857, 1860]), (1036, []), (1037, []), (1038, [1848, 1849, 1850, 1851, 1852, 1853, 1857, 1858, 1859, 1860, 1861, 1862]), (1039, [1849, 1850, 1852, 1853, 1858, 1859, 1861, 1862]), (1040, [1853, 1862]), (1041, [1860, 1861, 1862]), (1042, [1861, 1862]), (1043, [1862]), (1044, [2097, 2100, 2103]), (1045, []), (1046, []), (1047, [2100, 2101, 2102, 2103, 2104, 2105]), (1048, [2101, 2102, 2104, 2105]), (1049, [2105]), (1050, [2103, 2104, 2105]), (1051, [2104, 2105]), (1052, [2105]), (1089, [1089, 1092, 1095, 1098, 1101, 1104, 1116, 1119, 1122, 1125, 1128, 1131]), (1090, []), (1091, []), (1092, [1092, 1093, 1094, 1095, 1096, 1097, 1101, 1102, 1103, 1104, 1105, 1106, 1119, 1120, 1121, 1122, 1123, 1124, 1128, 1129, 1130, 1131, 1132, 1133]), (1093, [1093, 1094, 1096, 1097, 1102, 1103, 1105, 1106, 1120, 1121, 1123, 1124, 1129, 1130, 1132, 1133]), (1094, [1097, 1106, 1124, 1133]), (1095, [1104, 1105, 1106, 1131, 1132, 1133]), (1096, [1105, 1106, 1132, 1133]), (1097, [1106, 1133]), (1098, [1368, 1371, 1374]), (1099, []), (1100, []), (1101, [1371, 1372, 1373, 1374, 1375, 1376]), (1102, [1372, 1373, 1375, 1376]), (1103, [1376]), (1104, [1374, 1375, 1376]), (1105, [1375, 1376]), (1106, [1376]), (1116, [1845, 1848, 1851, 1854, 1857, 1860]), (1117, []), (1118, []), (1119, [1848, 1849, 1850, 1851, 1852, 1853, 1857, 1858, 1859, 1860, 1861, 1862]), (1120, [1849, 1850, 1852, 1853, 1858, 1859, 1861, 1862]), (1121, [1853, 1862]), (1122, [1860, 1861, 1862]), (1123, [1861, 1862]), (1124, [1862]), (1125, [2097, 2100, 2103]), (1126, []), (1127, []), (1128, [2100, 2101, 2102, 2103, 2104, 2105]), (1129, [2101, 2102, 2104, 2105]), (1130, [2105]), (1131, [2103, 2104, 2105]), (1132, [2104, 2105]), (1133, [2105]), (1287, [2097, 2100, 2103]), (1288, []), (1289, []), (1290, [2100, 2101, 2103, 2104]), (1291, [2101, 2104]), (1292, []), (1293, [2103, 2104, 2105]), (1294, [2104, 2105]), (1295, [2105]), (1368, [2097, 2100, 2103]), (1369, []), (1370, []), (1371, [2100, 2101, 2103, 2104]), (1372, [2101, 2104]), (1373, []), (1374, [2103, 2104, 2105]), (1375, [2104, 2105]), (1376, [2105]), (1512, [1674, 1675, 1676, 1683, 1684, 1685, 1692, 1693, 1694]), (1513, []), (1514, []), (1515, []), (1516, []), (1517, []), (1518, []), (1519, []), (1520, []), (1521, [1926, 1927, 1928, 1929, 1930, 1931, 1935, 1936, 1937, 1938, 1939, 1940]), (1522, [1930, 1931, 1939, 1940]), (1523, []), (1524, [1929, 1930, 1931, 1938, 1939, 1940]), (1525, [1930, 1931, 1939, 1940]), (1526, []), (1527, []), (1528, []), (1529, []), (1530, [2178, 2179, 2180, 2181, 2182, 2183, 2184, 2185, 2186]), (1531, [2182, 2183, 2185, 2186]), (1532, [2186]), (1533, [2181, 2182, 2183, 2184, 2185, 2186]), (1534, [2182, 2183, 2185, 2186]), (1535, [2186]), (1536, [2184, 2185, 2186]), (1537, [2185, 2186]), (1538, [2186]), (1593, [1674, 1683, 1692]), (1594, []), (1595, []), (1602, [1926, 1929, 1935, 1938]), (1603, []), (1604, []), (1611, [2178, 2181, 2184]), (1612, []), (1613, []), (1674, [1674, 1683, 1692]), (1675, []), (1676, []), (1683, [1926, 1929, 1935, 1938]), (1684, []), (1685, []), (1692, [2178, 2181, 2184]), (1693, []), (1694, []), (1764, [1926, 1929, 1935, 1938]), (1765, []), (1766, []), (1767, [1929, 1930, 1931, 1938, 1939, 1940]), (1768, [1930, 1931, 1939, 1940]), (1769, []), (1770, []), (1771, []), (1772, []), (1773, [2178, 2181, 2184]), (1774, []), (1775, []), (1776, [2181, 2182, 2183, 2184, 2185, 2186]), (1777, [2182, 2183, 2185, 2186]), (1778, [2186]), (1779, [2184, 2185, 2186]), (1780, [2185, 2186]), (1781, [2186]), (1845, [1926, 1929, 1935, 1938]), (1846, []), (1847, []), (1848, [1929, 1930, 1931, 1938, 1939, 1940]), (1849, [1930, 1931, 1939, 1940]), (1850, []), (1851, []), (1852, []), (1853, []), (1854, [2178, 2181, 2184]), (1855, []), (1856, []), (1857, [2181, 2182, 2183, 2184, 2185, 2186]), (1858, [2182, 2183, 2185, 2186]), (1859, [2186]), (1860, [2184, 2185, 2186]), (1861, [2185, 2186]), (1862, [2186]), (1926, [1926, 1929, 1935, 1938]), (1927, []), (1928, []), (1929, [1929, 1930, 1938, 1939]), (1930, [1930, 1939]), (1931, []), (1935, [2178, 2181, 2184]), (1936, []), (1937, []), (1938, [2181, 2182, 2184, 2185]), (1939, [2182, 2185]), (1940, []), (2016, [2178, 2181, 2184]), (2017, []), (2018, []), (2019, [2181, 2182, 2184, 2185]), (2020, [2182, 2185]), (2021, []), (2022, [2184, 2185, 2186]), (2023, [2185, 2186]), (2024, [2186]), (2097, [2178, 2181, 2184]), (2098, []), (2099, []), (2100, [2181, 2182, 2184, 2185]), (2101, [2182, 2185]), (2102, []), (2103, [2184, 2185, 2186]), (2104, [2185, 2186]), (2105, [2186]), (2178, [2178, 2181, 2184]), (2179, []), (2180, []), (2181, [2181, 2182, 2184, 2185]), (2182, [2182, 2185]), (2183, []), (2184, [2184, 2185, 2186]), (2185, [2185, 2186]), (2186, [2186])]

/-- Packed level vectors, computed level by level from the live successor lists. -/
def Tv : ℕ → ℕ
  | 0 => (D.map fun p => 2 ^ (B * p.1)).sum
  | j + 1 => (D.map fun p => 2 ^ (B * p.1) * (p.2.map (pk B (Tv j))).sum).sum

def T (j s : ℕ) : ℕ := pk B (Tv j) s


set_option maxRecDepth 100000 in
theorem hD : ∀ p ∈ D, ((List.range 81).map (f p.1)).filter (fun t => t != 2187) = p.2 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem hcl : ∀ p ∈ D, ∀ t ∈ p.2, t ∈ D.map Prod.fst := by decide +kernel

set_option maxRecDepth 100000 in
theorem hfd : ∀ k < 81, f 2187 k = 2187 := by decide +kernel

theorem hacc : acc 2187 = 0 := by decide

set_option maxRecDepth 100000 in
theorem h0mem : 0 ∈ D.map Prod.fst := by decide +kernel

set_option maxRecDepth 100000 in
theorem hT0 : ∀ p ∈ D, acc p.1 = T 0 p.1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem hT : ∀ j < 14, ∀ p ∈ D, (p.2.map (T j)).sum = T (j + 1) p.1 := by decide +kernel

theorem V_eq : ∀ j ≤ 14, ∀ p ∈ D, (W f 81)^[j] acc p.1 = T j p.1 :=
  iter_table f 81 2187 D hD hcl hfd acc hacc T hT0 14 hT

theorem a_T (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 14) : a k = T k 0 := by
  obtain ⟨q, hq, hq0⟩ := List.mem_map.mp h0mem
  have h := V_eq k hk q hq
  rw [hq0] at h
  rw [← a_it k hk1]
  exact h

theorem hv1 : a 1 = 81 := by
  rw [a_T 1 (by norm_num) (by norm_num)]
  decide +kernel

theorem hv2 : a 2 = 793 := by
  rw [a_T 2 (by norm_num) (by norm_num)]
  decide +kernel

theorem hv3 : a 3 = 2980 := by
  rw [a_T 3 (by norm_num) (by norm_num)]
  decide +kernel

theorem hv4 : a 4 = 7927 := by
  rw [a_T 4 (by norm_num) (by norm_num)]
  decide +kernel

theorem hv5 : a 5 = 17929 := by
  rw [a_T 5 (by norm_num) (by norm_num)]
  decide +kernel

theorem hv6 : a 6 = 36845 := by
  rw [a_T 6 (by norm_num) (by norm_num)]
  decide +kernel

theorem hv7 : a 7 = 71061 := by
  rw [a_T 7 (by norm_num) (by norm_num)]
  decide +kernel

theorem hv8 : a 8 = 130767 := by
  rw [a_T 8 (by norm_num) (by norm_num)]
  decide +kernel

theorem hv9 : a 9 = 231730 := by
  rw [a_T 9 (by norm_num) (by norm_num)]
  decide +kernel

theorem hv10 : a 10 = 397675 := by
  rw [a_T 10 (by norm_num) (by norm_num)]
  decide +kernel

theorem hv11 : a 11 = 663404 := by
  rw [a_T 11 (by norm_num) (by norm_num)]
  decide +kernel

theorem hv12 : a 12 = 1078800 := by
  rw [a_T 12 (by norm_num) (by norm_num)]
  decide +kernel

theorem hv13 : a 13 = 1713877 := by
  rw [a_T 13 (by norm_num) (by norm_num)]
  decide +kernel

theorem hv14 : a 14 = 2665051 := by
  rw [a_T 14 (by norm_num) (by norm_num)]
  decide +kernel


def P : List (ℕ × ℕ) := [(1, 9), (36, 7), (126, 5), (84, 3), (9, 1)]
def Q : List (ℕ × ℕ) := [(9, 8), (84, 6), (126, 4), (36, 2), (1, 0)]

theorem lin_T (L : List (ℕ × ℕ)) (hL : ∀ q ∈ L, 5 + q.2 ≤ 14) (p : ℕ × List ℕ) (hp : p ∈ D) :
    lin (fun j => (W f 81)^[j] acc) L 5 p.1 = (L.map fun q => q.1 * T (5 + q.2) p.1).sum := by
  unfold lin
  congr 1
  apply List.map_congr_left
  intro q hq
  dsimp only
  rw [V_eq _ (hL q hq) p hp]

set_option maxRecDepth 100000 in
theorem base : ∀ p ∈ D,
    lin (fun j => (W f 81)^[j] acc) P 5 p.1 = lin (fun j => (W f 81)^[j] acc) Q 5 p.1 := by
  intro p hp
  rw [lin_T P (by decide) p hp, lin_T Q (by decide) p hp]
  revert p
  decide +kernel

theorem urec (m : ℕ) (hm : 5 ≤ m) :
    lin (fun j => (W f 81)^[j] acc) P m 0 = lin (fun j => (W f 81)^[j] acc) Q m 0 := by
  obtain ⟨q, hq, hq0⟩ := List.mem_map.mp h0mem
  have h := rec_lift f 81 2187 D hD hcl hfd acc hacc P Q 5 base m hm q hq
  rw [hq0] at h
  exact h

/-- The recurrence, in the natural numbers, with the negative terms moved to the other side. -/
theorem arec (m : ℕ) :
    a (m + 14) + 36 * a (m + 12) + 126 * a (m + 10) + 84 * a (m + 8) + 9 * a (m + 6)
      = 9 * a (m + 13) + 84 * a (m + 11) + 126 * a (m + 9) + 36 * a (m + 7) + a (m + 5) := by
  have h := urec (m + 5) (by omega)
  simp only [lin, P, Q, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [a_it (m + 5 + 9) (by omega), a_it (m + 5 + 7) (by omega), a_it (m + 5 + 5) (by omega),
    a_it (m + 5 + 3) (by omega), a_it (m + 5 + 1) (by omega), a_it (m + 5 + 8) (by omega),
    a_it (m + 5 + 6) (by omega), a_it (m + 5 + 4) (by omega), a_it (m + 5 + 2) (by omega),
    a_it (m + 5 + 0) (by omega)] at h
  simp only [Nat.add_assoc, Nat.reduceAdd] at h
  omega

end A224002P

theorem OMA.solution : type_of% @OMA.S_oeis_a224002.main := by
  open A224002P OMA.S_oeis_a224002 PowerSeries in
  refine ⟨?_, fun n hn => ?_⟩
  · set Fs := PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) with hFs
    rw [show Fs * (1 - X) ^ 9 = Fs - 9 * (Fs * X ^ 1) + 36 * (Fs * X ^ 2) - 84 * (Fs * X ^ 3) + 126 * (Fs * X ^ 4) - 126 * (Fs * X ^ 5) + 84 * (Fs * X ^ 6) - 36 * (Fs * X ^ 7) + 9 * (Fs * X ^ 8) - Fs * X ^ 9 by ring]
    rw [show (X * (81 + 64 * X - 1241 * X ^ 2 + 2851 * X ^ 3 - 2540 * X ^ 4 + 248 * X ^ 5 + 1398 * X ^ 6 - 1380 * X ^ 7 + 796 * X ^ 8 - 347 * X ^ 9 + 88 * X ^ 10 - X ^ 11 - 3 * X ^ 12) : PowerSeries ℤ) = 81 * X ^ 1 + 64 * X ^ 2 - 1241 * X ^ 3 + 2851 * X ^ 4 - 2540 * X ^ 5 + 248 * X ^ 6 + 1398 * X ^ 7 - 1380 * X ^ 8 + 796 * X ^ 9 - 347 * X ^ 10 + 88 * X ^ 11 - X ^ 12 - 3 * X ^ 13 by ring]
    rw [show (9 : PowerSeries ℤ) = C (9 : ℤ) from (map_ofNat C 9).symm, show (36 : PowerSeries ℤ) = C (36 : ℤ) from (map_ofNat C 36).symm, show (84 : PowerSeries ℤ) = C (84 : ℤ) from (map_ofNat C 84).symm, show (126 : PowerSeries ℤ) = C (126 : ℤ) from (map_ofNat C 126).symm, show (81 : PowerSeries ℤ) = C (81 : ℤ) from (map_ofNat C 81).symm, show (64 : PowerSeries ℤ) = C (64 : ℤ) from (map_ofNat C 64).symm, show (1241 : PowerSeries ℤ) = C (1241 : ℤ) from (map_ofNat C 1241).symm, show (2851 : PowerSeries ℤ) = C (2851 : ℤ) from (map_ofNat C 2851).symm, show (2540 : PowerSeries ℤ) = C (2540 : ℤ) from (map_ofNat C 2540).symm, show (248 : PowerSeries ℤ) = C (248 : ℤ) from (map_ofNat C 248).symm, show (1398 : PowerSeries ℤ) = C (1398 : ℤ) from (map_ofNat C 1398).symm, show (1380 : PowerSeries ℤ) = C (1380 : ℤ) from (map_ofNat C 1380).symm, show (796 : PowerSeries ℤ) = C (796 : ℤ) from (map_ofNat C 796).symm, show (347 : PowerSeries ℤ) = C (347 : ℤ) from (map_ofNat C 347).symm, show (88 : PowerSeries ℤ) = C (88 : ℤ) from (map_ofNat C 88).symm, show (3 : PowerSeries ℤ) = C (3 : ℤ) from (map_ofNat C 3).symm]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow]
    simp only [coeff_mul_X_pow', hFs, coeff_mk]
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ 14 ≤ n by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hbig
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14]
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14]
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14]
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14]
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14]
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14]
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14]
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14]
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14]
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14]
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14]
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14]
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14]
    · norm_num [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 14 := ⟨n - 14, by omega⟩
      simp only [show m + 14 ≠ 0 by omega, show 1 ≤ m + 14 by omega, show m + 14 - 1 = m + 13 by omega, show m + 13 ≠ 0 by omega, show 2 ≤ m + 14 by omega, show m + 14 - 2 = m + 12 by omega, show m + 12 ≠ 0 by omega, show 3 ≤ m + 14 by omega, show m + 14 - 3 = m + 11 by omega, show m + 11 ≠ 0 by omega, show 4 ≤ m + 14 by omega, show m + 14 - 4 = m + 10 by omega, show m + 10 ≠ 0 by omega, show 5 ≤ m + 14 by omega, show m + 14 - 5 = m + 9 by omega, show m + 9 ≠ 0 by omega, show 6 ≤ m + 14 by omega, show m + 14 - 6 = m + 8 by omega, show m + 8 ≠ 0 by omega, show 7 ≤ m + 14 by omega, show m + 14 - 7 = m + 7 by omega, show m + 7 ≠ 0 by omega, show 8 ≤ m + 14 by omega, show m + 14 - 8 = m + 6 by omega, show m + 6 ≠ 0 by omega, show 9 ≤ m + 14 by omega, show m + 14 - 9 = m + 5 by omega, show m + 5 ≠ 0 by omega, show m + 14 ≠ 1 by omega, show m + 14 ≠ 2 by omega, show m + 14 ≠ 3 by omega, show m + 14 ≠ 4 by omega, show m + 14 ≠ 5 by omega, show m + 14 ≠ 6 by omega, show m + 14 ≠ 7 by omega, show m + 14 ≠ 8 by omega, show m + 14 ≠ 9 by omega, show m + 14 ≠ 10 by omega, show m + 14 ≠ 11 by omega, show m + 14 ≠ 12 by omega, show m + 14 ≠ 13 by omega, if_true, if_false]
      have h := arec m
      omega
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 14 := ⟨n - 14, by omega⟩
    simp only [show m + 14 - 1 = m + 13 by omega, show m + 14 - 2 = m + 12 by omega, show m + 14 - 3 = m + 11 by omega, show m + 14 - 4 = m + 10 by omega, show m + 14 - 5 = m + 9 by omega, show m + 14 - 6 = m + 8 by omega, show m + 14 - 7 = m + 7 by omega, show m + 14 - 8 = m + 6 by omega, show m + 14 - 9 = m + 5 by omega]
    have h := arec m
    omega

