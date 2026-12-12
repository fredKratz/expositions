import OMAStatements.S_arxiv_2509_19162
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Proof_S_arxiv_2509_19162

open Equiv Equiv.Perm
open scoped BigOperators

abbrev Point := ZMod 61

def reflect (j : Point) : Perm Point :=
  ⟨fun x => j - x, fun x => j - x,
    by intro x; ring, by intro x; ring⟩

def frame (j : Point) (e : Bool) : Perm Point :=
  if e then reflect (j + 30) else Equiv.addLeft j

inductive Move
  | a | b | t

def perm : Move → Perm Point
  | .a => reflect 30
  | .b => reflect 31
  | .t => Equiv.swap 0 30

def generators : Set (Perm Point) := {perm .a, perm .b, perm .t}

def nextIndex (s : Move) (j : Point) (e : Bool) : Point :=
  match s with
  | .b => if e then j - 1 else j + 1
  | _ => j

def nextSide (s : Move) (e : Bool) : Bool :=
  match s with
  | .t => e
  | _ => !e

def nextPositions (s : Move) (j : Point) (p : Perm Point) : Perm Point :=
  match s with
  | .t => Equiv.swap j (j + 30) * p
  | _ => p

def step (r : Point) : ℤ :=
  if r = 0 then 1 else if r = 31 then -1 else 0

def increment (s : Move) (j x : Point) : ℤ :=
  match s with
  | .t => step (j - x)
  | _ => 0

def swapCost : Move → ℤ
  | .t => 1
  | _ => 0

def frameCost : Move → ℤ
  | .t => 0
  | _ => 1

def swaps (w : List Move) : ℤ := (w.map swapCost).sum

def frames (w : List Move) : ℤ := (w.map frameCost).sum

/-- The phase is 59 minus the capped distance to the two states at relative
    index zero. The two orientations have cursor coordinates 2r and 2r - 1. -/
def phase (r : Point) (e : Bool) : ℤ :=
  let z := 2 * r.val
  59 - ↑(min 59 (if e then min (z - 1) (122 - z) else min z (121 - z)))

lemma phase_bounds (r : Point) (e : Bool) : 0 ≤ phase r e ∧ phase r e ≤ 59 := by
  unfold phase
  dsimp only
  exact ⟨sub_nonneg.mpr (Int.ofNat_le.mpr (min_le_left _ _)),
    sub_le_self _ (Int.natCast_nonneg _)⟩

lemma phase_a : ∀ (r : Point) (e : Bool), |phase r (!e) - phase r e| ≤ 1 := by
  decide

lemma phase_b : ∀ (r : Point) (e : Bool),
    |phase (if e then r - 1 else r + 1) (!e) - phase r e| ≤ 1 := by
  decide

lemma phase_t : ∀ (r : Point) (e : Bool),
    59 * step r + phase (r - (step r : Point) * 30) e - phase r e = 0 := by
  decide

lemma step_total : (∑ r : Point, |step r|) = 2 := by
  decide

lemma positions_step (s : Move) (j : Point) (p : Perm Point) (i : Point) :
    nextPositions s j p i = p i + (increment s j (p i) : Point) * 30 := by
  cases s with
  | a => simp [nextPositions, increment]
  | b => simp [nextPositions, increment]
  | t =>
    have h31 : (-(30 : Point)) = 31 := by decide
    have h31' : (31 : Point) ≠ 0 := by decide
    have hx : j - p i = 0 ↔ j = p i := sub_eq_zero
    have hy : j - p i = 31 ↔ j + 30 = p i := by
      rw [← h31, sub_eq_iff_eq_add]
      constructor <;> intro h
      · rw [h]; abel
      · rw [← h]; abel
    change Equiv.swap j (j + 30) (p i) = p i + (step (j - p i) : Point) * 30
    rw [Equiv.swap_apply_def]
    by_cases h : p i = j
    · simp [h, step]
    · by_cases h' : p i = j + 30
      · have h'' : j - p i = 31 := hy.mpr h'.symm
        rw [if_neg h, if_pos h', h'']
        simp only [step, if_neg h31', if_true, Int.cast_neg, Int.cast_one]
        rw [h']
        ring
      · have hx' : j - p i ≠ 0 := fun H => h (hx.mp H).symm
        have hy' : j - p i ≠ 31 := fun H => h' (hy.mp H).symm
        simp [h, h', hx', hy', step]

lemma increment_total (s : Move) (j : Point) (p : Perm Point) :
    (∑ i : Point, |increment s j (p i)|) ≤ 2 * swapCost s := by
  cases s with
  | a => simp [increment, swapCost]
  | b => simp [increment, swapCost]
  | t =>
    change (∑ i : Point, |step ((p.trans (reflect j)) i)|) ≤ 2 * 1
    rw [Equiv.sum_comp (p.trans (reflect j)) (fun r => |step r|), step_total]
    decide

lemma phase_step (s : Move) (j : Point) (e : Bool) (p : Perm Point) (i : Point) :
    |59 * increment s j (p i) +
      phase (nextIndex s j e - nextPositions s j p i) (nextSide s e) -
      phase (j - p i) e| ≤ frameCost s := by
  cases s with
  | a => simpa [increment, nextIndex, nextPositions, nextSide, frameCost] using
      phase_a (j - p i) e
  | b =>
    have hpos : (j + 1) - p i = (j - p i) + 1 := by abel
    have hneg : (j - 1) - p i = (j - p i) - 1 := by abel
    cases e
    · simpa [increment, nextIndex, nextPositions, nextSide, frameCost, hpos] using
        phase_b (j - p i) false
    · simpa [increment, nextIndex, nextPositions, nextSide, frameCost, hneg] using
        phase_b (j - p i) true
  | t =>
    rw [positions_step]
    have hd : j - (p i + (step (j - p i) : Point) * 30) =
        j - p i - (step (j - p i) : Point) * 30 := by abel
    simp only [increment, nextIndex, nextSide, frameCost, hd, phase_t, abs_zero, le_refl]

lemma frame_zero : frame 0 false = 1 := by
  ext x
  change 0 + x = x
  simp

lemma turn_frame (s : Move) (j : Point) (e : Bool) (p : Perm Point) :
    p⁻¹ * frame j e * perm s =
      (nextPositions s j p)⁻¹ * frame (nextIndex s j e) (nextSide s e) := by
  cases s with
  | a =>
    rw [mul_assoc]
    congr 1
    ext x
    cases e
    · change j + (30 - x) = j + 30 - x
      ring
    · change j + 30 - (30 - x) = j + x
      ring
  | b =>
    rw [mul_assoc]
    congr 1
    ext x
    have h : (31 : Point) = 30 + 1 := by decide
    cases e
    · change j + (31 - x) = j + 1 + 30 - x
      rw [h]
      ring
    · change j + 30 - (31 - x) = j - 1 + x
      rw [h]
      ring
  | t =>
    have hswap : frame j e * Equiv.swap 0 30 = Equiv.swap j (j + 30) * frame j e := by
      rw [mul_swap_eq_swap_mul]
      cases e
      · have hz : frame j false 0 = j := by change j + 0 = j; simp
        rw [hz]
        rfl
      · have hz : frame j true 0 = j + 30 := by change j + 30 - 0 = j + 30; simp
        have hk : frame j true 30 = j := by change j + 30 - 30 = j; simp
        rw [hz, hk, Equiv.swap_comm]
    change p⁻¹ * frame j e * Equiv.swap 0 30 =
      (Equiv.swap j (j + 30) * p)⁻¹ * frame j e
    rw [mul_inv_rev, Equiv.swap_inv, mul_assoc, hswap, mul_assoc]

lemma counts_length (w : List Move) : frames w + swaps w = (w.length : ℤ) := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    have h : frameCost s + swapCost s = 1 := by cases s <;> rfl
    simp only [swaps, frames, List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one] at ih ⊢
    omega

/-- The word acts as a product of moving transpositions followed by its
    dihedral frame. Signed steps record motion in the cycle of stride 30. -/
lemma track (w : List Move) (j : Point) (e : Bool) (p : Perm Point) :
    ∃ (j' : Point) (e' : Bool) (p' : Perm Point) (z : Point → ℤ),
      p⁻¹ * frame j e * (w.map perm).prod = p'⁻¹ * frame j' e' ∧
      (∀ i, p' i = p i + (z i : Point) * 30) ∧
      (∑ i : Point, |z i|) ≤ 2 * swaps w ∧
      (∀ i, |59 * z i + phase (j' - p' i) e' - phase (j - p i) e| ≤ frames w) := by
  induction w generalizing j e p with
  | nil =>
    refine ⟨j, e, p, fun _ => 0, ?_, ?_, ?_, ?_⟩ <;> simp [swaps, frames]
  | cons s w ih =>
    obtain ⟨j', e', p', z, hprod, hpos, hsum, hphase⟩ :=
      ih (nextIndex s j e) (nextSide s e) (nextPositions s j p)
    refine ⟨j', e', p', fun i => increment s j (p i) + z i, ?_, ?_, ?_, ?_⟩
    · simpa only [List.map_cons, List.prod_cons, ← mul_assoc, turn_frame] using hprod
    · intro i
      rw [hpos, positions_step, Int.cast_add, add_mul, add_assoc]
    · calc
        (∑ i : Point, |increment s j (p i) + z i|) ≤
            ∑ i : Point, (|increment s j (p i)| + |z i|) :=
          Finset.sum_le_sum fun i _ => abs_add_le _ _
        _ = (∑ i : Point, |increment s j (p i)|) + ∑ i : Point, |z i| :=
          Finset.sum_add_distrib
        _ ≤ 2 * swapCost s + 2 * swaps w := add_le_add (increment_total s j p) hsum
        _ = 2 * swaps (s :: w) := by simp [swaps, mul_add]
    · intro i
      let A := 59 * increment s j (p i) +
        phase (nextIndex s j e - nextPositions s j p i) (nextSide s e) -
        phase (j - p i) e
      let B := 59 * z i + phase (j' - p' i) e' -
        phase (nextIndex s j e - nextPositions s j p i) (nextSide s e)
      have heq : 59 * (increment s j (p i) + z i) +
          phase (j' - p' i) e' - phase (j - p i) e = A + B := by
        dsimp [A, B]
        ring
      rw [heq]
      exact (abs_add_le A B).trans (add_le_add (phase_step s j e p i) (hphase i))

def shiftOne : Perm Point := Equiv.addLeft 1

lemma shiftOne_pow (k : ℕ) (x : Point) : (shiftOne ^ k) x = (k : Point) + x := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Nat.cast_succ]
    change 1 + ((n : Point) + x) = ((n : Point) + 1) + x
    abel

lemma shiftOne_cycle : shiftOne.IsCycle := by
  refine ⟨0, by decide, ?_⟩
  intro y _
  refine ⟨(y.val : ℤ), ?_⟩
  rw [zpow_natCast, shiftOne_pow, ZMod.natCast_zmod_val, add_zero]

lemma shiftOne_support : shiftOne.support = Finset.univ := by
  ext x
  simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
  change (1 : Point) + x ≠ x
  intro h
  exact (show (1 : Point) ≠ 0 by decide) (add_right_cancel (h.trans (zero_add x).symm))

lemma generates : Subgroup.closure generators = ⊤ := by
  have hb : perm .b ∈ Subgroup.closure generators := Subgroup.subset_closure (by simp [generators])
  have ha : perm .a ∈ Subgroup.closure generators := Subgroup.subset_closure (by simp [generators])
  have ht : perm .t ∈ Subgroup.closure generators := Subgroup.subset_closure (by simp [generators])
  have hba : perm .b * perm .a = shiftOne := by
    ext x
    change (31 : Point) - (30 - x) = 1 + x
    have hc : (31 : Point) - 30 = 1 := by decide
    calc
      (31 : Point) - (30 - x) = (31 - 30) + x := by abel
      _ = 1 + x := by rw [hc]
  have hshift : shiftOne ∈ Subgroup.closure generators := hba ▸ mul_mem hb ha
  have hswap : Equiv.swap 0 ((shiftOne ^ (30 : ℕ)) 0) = perm .t := by
    rw [shiftOne_pow]
    rfl
  have htop := closure_cycle_coprime_swap
    (n := 30) (by decide) shiftOne_cycle shiftOne_support 0
  apply top_unique
  rw [← htop, Subgroup.closure_le, hswap, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨hshift, ht⟩

lemma inverse_closed : ∀ s ∈ generators, s⁻¹ ∈ generators := by
  intro s hs
  simp only [generators, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  rcases hs with rfl | rfl | rfl
  · have h : (perm .a)⁻¹ = perm .a := rfl
    rw [h]
    simp [generators]
  · have h : (perm .b)⁻¹ = perm .b := rfl
    rw [h]
    simp [generators]
  · change ((Equiv.swap 0 30 : Perm Point)⁻¹) ∈ generators
    rw [Equiv.swap_inv]
    simp [generators, perm]

lemma liftWord (w : List (Perm Point)) (h : ∀ s ∈ w, s ∈ generators) :
    ∃ v : List Move, v.map perm = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons s w ih =>
    have hs := h s List.mem_cons_self
    simp only [generators, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    obtain ⟨v, hv⟩ := ih (fun x hx => h x (List.mem_cons_of_mem s hx))
    rcases hs with rfl | rfl | rfl
    · exact ⟨Move.a :: v, by simp [hv]⟩
    · exact ⟨Move.b :: v, by simp [hv]⟩
    · exact ⟨Move.t :: v, by simp [hv]⟩

def scale (c d : Point) (h : c * d = 1) : Perm Point :=
  ⟨fun x => c * x, fun x => d * x,
    fun x => by
      change d * (c * x) = x
      rw [← mul_assoc, mul_comm d c, h, one_mul],
    fun x => by
      change c * (d * x) = x
      rw [← mul_assoc, h, one_mul]⟩

def target : Perm Point := scale 2 31 (by decide)

def scaleThree : Perm Point := scale 3 41 (by decide)

def residues (j : Point) (e : Bool) : Perm Point :=
  if e then Equiv.addLeft (j * 59 + 1) * scaleThree else Equiv.addLeft (j * 59)

/-- The signed displacements of the target relative to a dihedral frame,
    in units of the swap stride, run over all the residues exactly once. -/
lemma residues_apply (j : Point) (e : Bool) (x : Point) :
    (frame j e (target.symm x) - x) * 59 = residues j e x := by
  have hk : (30 : Point) * 59 = 1 := by decide
  have hn : (-(31 : Point) - 1) * 59 = 3 := by decide
  have hp : ((31 : Point) - 1) * 59 = 1 := by decide
  cases e
  · change (j + 31 * x - x) * 59 = j * 59 + x
    calc
      _ = j * 59 + ((31 - 1) * 59) * x := by ring
      _ = _ := by rw [hp, one_mul]
  · change (j + 30 - 31 * x - x) * 59 = (j * 59 + 1) + 3 * x
    calc
      _ = (j * 59 + 30 * 59) + (((-31) - 1) * 59) * x := by ring
      _ = _ := by rw [hk, hn]

def stepNorm (r : Point) : ℤ := min (r.val : ℤ) (61 - r.val)

lemma stepNorm_le (z : ℤ) : stepNorm (z : Point) ≤ |z| := by
  rw [stepNorm, ZMod.val_intCast]
  change min (z % 61) (61 - z % 61) ≤ |z|
  by_cases h : 0 ≤ z
  · rw [abs_of_nonneg h]
    exact (min_le_left _ _).trans (by omega)
  · rw [abs_of_nonpos (by omega)]
    by_cases hr : z % 61 = 0
    · exact (min_le_left _ _).trans (by omega)
    · exact (min_le_right _ _).trans (by omega)

lemma norm_total : (∑ r : Point, stepNorm r) = 930 := by
  decide

lemma long_word (w : List Move) (hw : (w.map perm).prod = target) : 2176 ≤ w.length := by
  obtain ⟨j, e, p, z, hprod, hpos, hsum, hphase⟩ := track w 0 false 1
  rw [frame_zero, inv_one, one_mul, one_mul, hw] at hprod
  have hframe : p * target = frame j e := by
    rw [hprod, ← mul_assoc, mul_inv_cancel, one_mul]
  have hp (i : Point) : p i = frame j e (target.symm i) := by
    simpa only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply] using
      congrArg (fun q : Perm Point => q (target.symm i)) hframe
  have hr (i : Point) : (z i : Point) = residues j e i := by
    have hi := hpos i
    change p i = i + (z i : Point) * 30 at hi
    rw [← residues_apply, ← hp, hi, add_sub_cancel_left, mul_assoc,
      show (30 : Point) * 59 = 1 by decide, mul_one]
  have hnorm (i : Point) : stepNorm (residues j e i) ≤ |z i| := by
    rw [← hr]
    exact stepNorm_le _
  have h930 : 930 ≤ 2 * swaps w := calc
    930 = ∑ i : Point, stepNorm (residues j e i) := by rw [Equiv.sum_comp (residues j e) stepNorm, norm_total]
    _ ≤ ∑ i : Point, |z i| := Finset.sum_le_sum fun i _ => hnorm i
    _ ≤ 2 * swaps w := hsum
  obtain ⟨i, hi⟩ := (residues j e).surjective 30
  have hz : 30 ≤ |z i| := by
    have h := hnorm i
    rw [hi, show stepNorm (30 : Point) = 30 by decide] at h
    exact h
  have hdelta : |phase (j - p i) e - phase (0 - (1 : Perm Point) i) false| ≤ 59 := by
    have h₁ := phase_bounds (j - p i) e
    have h₂ := phase_bounds (0 - (1 : Perm Point) i) false
    rw [abs_le]
    omega
  have h59 : 59 * |z i| ≤ frames w + 59 := by
    rw [← abs_of_nonneg (show (0 : ℤ) ≤ 59 by decide), ← abs_mul]
    calc
      |59 * z i| =
          |(59 * z i + phase (j - p i) e - phase (0 - (1 : Perm Point) i) false) +
            -(phase (j - p i) e - phase (0 - (1 : Perm Point) i) false)| := by
        congr 1
        ring
      _ ≤ |59 * z i + phase (j - p i) e - phase (0 - (1 : Perm Point) i) false| +
          |-(phase (j - p i) e - phase (0 - (1 : Perm Point) i) false)| := abs_add_le _ _
      _ ≤ frames w + 59 := by rw [abs_neg]; exact add_le_add (hphase i) hdelta
  have hlen := counts_length w
  omega

end Proof_S_arxiv_2509_19162

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2509_19162.main) := by
  intro h
  have hs := (h 61).1
  change OMA.S_arxiv_2509_19162.HasDiameterBound
    (Equiv.Perm Proof_S_arxiv_2509_19162.Point) 2104 at hs
  obtain ⟨w, hw, hprod, hlen⟩ := hs _ Proof_S_arxiv_2509_19162.generates
    Proof_S_arxiv_2509_19162.inverse_closed Proof_S_arxiv_2509_19162.target
  obtain ⟨v, rfl⟩ := Proof_S_arxiv_2509_19162.liftWord w hw
  have hl := Proof_S_arxiv_2509_19162.long_word v hprod
  simp only [List.length_map] at hlen
  omega
