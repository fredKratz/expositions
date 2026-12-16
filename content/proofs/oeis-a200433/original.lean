import OMAStatements.S_oeis_a200433
import Mathlib

/-!
Credit: @RiverMint78

Write six entries as the differences of a walk with both endpoints zero.
The five interior values have residues in a system of modulus n. If a
positive residue is omitted, we can remove it from the residue system.
Only the order of the residues matters for the constraints. Inclusion–
exclusion over six positive residues gives the sixth finite difference.
-/

namespace A200433Proof

open Finset PowerSeries
open OMA.S_oeis_a200433 (a)

private def Good (n : ℕ) (v : Fin 6 → ℤ) : Prop :=
  (∀ i, -(n : ℤ) ≤ v i ∧ v i ≤ n) ∧
    (∑ i, v i = 0) ∧
    (∀ i : Fin 5, v i.castSucc + v i.succ ≠ 0) ∧
    ∀ i : Fin 4, v i.castSucc.castSucc + v i.succ.castSucc + v i.succ.succ ≠ 0

private def WalkValid (n : ℕ) (p : Fin 7 → ℤ) : Prop :=
  p 0 = 0 ∧ p 6 = 0 ∧
    (∀ i : Fin 6, p i.succ ≤ p i.castSucc + n ∧ p i.castSucc ≤ p i.succ + n) ∧
    (∀ i : Fin 5, p i.castSucc.castSucc ≠ p i.succ.succ) ∧
    ∀ i : Fin 4, p i.castSucc.castSucc.castSucc ≠ p i.succ.succ.succ

private abbrev Walk (n : ℕ) := {p : Fin 7 → ℤ // WalkValid n p}

private def partialSums (v : Fin 6 → ℤ) : Fin 7 → ℤ :=
  ![0, v 0, v 0 + v 1, v 0 + v 1 + v 2, v 0 + v 1 + v 2 + v 3,
    v 0 + v 1 + v 2 + v 3 + v 4, v 0 + v 1 + v 2 + v 3 + v 4 + v 5]

private def steps (p : Fin 7 → ℤ) (i : Fin 6) : ℤ := p i.succ - p i.castSucc

private theorem prefix_step (v : Fin 6 → ℤ) : steps (partialSums v) = v := by
  funext i
  fin_cases i <;> simp [steps, partialSums]

private theorem step_prefix (p : Fin 7 → ℤ) (hzero : p 0 = 0) : partialSums (steps p) = p := by
  funext i
  fin_cases i <;> simp [steps, partialSums, hzero]

private theorem step_valid (n : ℕ) (p : Fin 7 → ℤ) (hzero : p 0 = 0) :
    Good n (steps p) ↔ WalkValid n p := by
  simp only [Good, WalkValid, hzero, true_and]
  have hsum : (∑ i, steps p i) = p 6 := by
    simp [Fin.sum_univ_succ, steps, hzero]
  have hp (i : Fin 5) :
      steps p i.castSucc + steps p i.succ = p i.succ.succ - p i.castSucc.castSucc := by
    fin_cases i <;> simp [steps]
  have ht (i : Fin 4) :
      steps p i.castSucc.castSucc + steps p i.succ.castSucc + steps p i.succ.succ =
        p i.succ.succ.succ - p i.castSucc.castSucc.castSucc := by
    fin_cases i <;> simp [steps]
  rw [hsum]
  simp only [hp, ht, sub_ne_zero]
  constructor
  · rintro ⟨hb, h6, hp, ht⟩
    refine ⟨h6, ?_, fun i => (hp i).symm, fun i => (ht i).symm⟩
    intro i
    have h := hb i
    dsimp [steps] at h
    omega
  · rintro ⟨h6, hb, hp, ht⟩
    refine ⟨?_, h6, fun i => (hp i).symm, fun i => (ht i).symm⟩
    intro i
    have h := hb i
    dsimp [steps]
    omega

private def walkEquiv (n : ℕ) : {v : Fin 6 → ℤ // Good n v} ≃ Walk n where
  toFun v := ⟨partialSums v, (step_valid n _ rfl).mp (by simpa only [prefix_step] using v.2)⟩
  invFun p := ⟨steps p, (step_valid n _ p.2.1).mpr p.2⟩
  left_inv v := Subtype.ext (prefix_step v)
  right_inv p := Subtype.ext (step_prefix p p.2.1)

private noncomputable def arrays (n : ℕ) : Finset (Fin 6 → ℤ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin 6 => Icc (-(n : ℤ)) n).filter fun v =>
    (∑ i, v i = 0) ∧
      (∀ i : Fin 5, v i.castSucc + v i.succ ≠ 0) ∧
      ∀ i : Fin 4, v i.castSucc.castSucc + v i.succ.castSucc + v i.succ.succ ≠ 0

private theorem arrays_mem (n : ℕ) (v : Fin 6 → ℤ) : v ∈ arrays n ↔ Good n v := by
  classical
  simp [arrays, Good, Fintype.mem_piFinset]

private noncomputable local instance finWalk (n : ℕ) : Fintype (Walk n) :=
  Fintype.ofEquiv (arrays n) <|
    (Equiv.subtypeEquivProp (funext fun v => propext (arrays_mem n v))).trans (walkEquiv n)

private theorem card_walk (n : ℕ) : @Fintype.card (Walk n) (finWalk n) = a n := by
  rw [← Fintype.card_congr
    ((Equiv.subtypeEquivProp (funext fun v => propext (arrays_mem n v))).trans (walkEquiv n))]
  exact Fintype.card_coe (arrays n)

private theorem compare_blocks {m : ℤ} (hm : 0 < m) (x y : ℤ) :
    x ≤ y + m ↔
      x / m < y / m + 1 ∨ x / m = y / m + 1 ∧ x % m ≤ y % m := by
  have hx := Int.emod_add_mul_ediv x m
  have hy := Int.emod_add_mul_ediv y m
  have hx₀ := Int.emod_nonneg x hm.ne'
  have hy₀ := Int.emod_nonneg y hm.ne'
  have hx₁ := Int.emod_lt_of_pos x hm
  have hy₁ := Int.emod_lt_of_pos y hm
  rcases lt_trichotomy (x / m) (y / m + 1) with h | h | h
  · have hmul := mul_le_mul_of_nonneg_left
      (show x / m ≤ y / m by omega) hm.le
    simp only [h, true_or, iff_true]
    linarith
  · have hmul := congrArg (m * ·) h
    simp only [h, lt_self_iff_false, true_and, false_or]
    constructor <;> intro hh <;> linarith
  · have hmul := mul_le_mul_of_nonneg_left
      (show y / m + 2 ≤ x / m by omega) hm.le
    have hle : ¬ x ≤ y + m := by intro hh; linarith
    simp [hle, h.not_gt, h.ne']

private def res {m : ℕ} (hm : 0 < m) (x : ℤ) : Fin m :=
  ⟨(x % m).toNat, by
    have := Int.emod_lt_of_pos x (show (0 : ℤ) < m by exact_mod_cast hm)
    omega⟩

private theorem res_val {m : ℕ} (hm : 0 < m) (x : ℤ) :
    ((res hm x).val : ℤ) = x % m :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hm.ne'))

private theorem res_zero {m : ℕ} (hm : 0 < m) : res hm 0 = ⟨0, hm⟩ := by
  apply Fin.ext
  simp [res]

private def move {m n : ℕ} (hm : 0 < m) (f : Fin m ↪o Fin n) (x : ℤ) : ℤ :=
  (f (res hm x)).val + (n : ℤ) * (x / m)

private theorem move_spec {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (f : Fin m ↪o Fin n) (x : ℤ) :
    move hm f x / n = x / m ∧ res hn (move hm f x) = f (res hm x) := by
  have h := (Int.ediv_emod_unique (a := move hm f x) (r := ((f (res hm x)).val : ℤ))
    (q := x / m) (show (0 : ℤ) < n by exact_mod_cast hn)).2
    ⟨rfl, by positivity, by exact_mod_cast (f (res hm x)).isLt⟩
  refine ⟨h.1, Fin.ext ?_⟩
  exact_mod_cast (res_val hn (move hm f x)).trans h.2

private theorem move_zero {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (f : Fin m ↪o Fin n) (h₀ : f ⟨0, hm⟩ = ⟨0, hn⟩) :
    move hm f 0 = 0 := by
  simp [move, res_zero, h₀]

private theorem move_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (f : Fin m ↪o Fin n) (x y : ℤ) :
    move hm f x ≤ move hm f y + n ↔ x ≤ y + m := by
  rw [compare_blocks (m := n) (by exact_mod_cast hn),
    compare_blocks (m := m) (by exact_mod_cast hm),
    (move_spec hm hn f x).1, (move_spec hm hn f y).1]
  simp only [← res_val hn (move hm f x), ← res_val hn (move hm f y),
    (move_spec hm hn f x).2, (move_spec hm hn f y).2,
    ← res_val hm x, ← res_val hm y, Int.ofNat_le]
  exact or_congr Iff.rfl (and_congr_right fun _ => f.le_iff_le)

private theorem move_injective {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (f : Fin m ↪o Fin n) : Function.Injective (move hm f) := by
  intro x y e
  have hq : x / (m : ℤ) = y / m := by
    rw [← (move_spec hm hn f x).1, ← (move_spec hm hn f y).1, e]
  have hres : res hm x = res hm y := by
    apply f.injective
    rw [← (move_spec hm hn f x).2, ← (move_spec hm hn f y).2, e]
  have hr : x % (m : ℤ) = y % m := by
    rw [← res_val hm x, ← res_val hm y, hres]
  rw [← Int.emod_add_mul_ediv x m, ← Int.emod_add_mul_ediv y m, hq, hr]

private theorem move_surjective {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (f : Fin m ↪o Fin n) {y : ℤ} (hy : res hn y ∈ Set.range f) :
    ∃ x, move hm f x = y := by
  obtain ⟨r, hr⟩ := hy
  let x : ℤ := r.val + m * (y / n)
  have hx := (Int.ediv_emod_unique (a := x) (r := (r.val : ℤ)) (q := y / n)
    (show (0 : ℤ) < m by exact_mod_cast hm)).2
    ⟨rfl, by positivity, by exact_mod_cast r.isLt⟩
  have hrx : res hm x = r := by
    apply Fin.ext
    exact_mod_cast (res_val hm x).trans hx.2
  refine ⟨x, ?_⟩
  rw [move, hrx, hr, hx.1, res_val, Int.emod_add_mul_ediv]

private theorem move_valid {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (f : Fin m ↪o Fin n) (h₀ : f ⟨0, hm⟩ = ⟨0, hn⟩) (p : Fin 7 → ℤ) :
    WalkValid n (fun i => move hm f (p i)) ↔ WalkValid m p := by
  have hinj := move_injective hm hn f
  have hz := move_zero hm hn f h₀
  have hziff (x : ℤ) : move hm f x = 0 ↔ x = 0 := calc
    move hm f x = 0 ↔ move hm f x = move hm f 0 := by rw [hz]
    _ ↔ x = 0 := hinj.eq_iff
  simp only [WalkValid, hziff, ne_eq, hinj.eq_iff, move_le hm hn f]

private noncomputable def avoids {n : ℕ} (hn : 0 < n) (r : Fin n) : Finset (Walk n) := by
  classical
  exact univ.filter fun p => ∀ i : Fin 7, res hn (p.val i) ≠ r

private theorem mem_avoids {n : ℕ} (hn : 0 < n) (r : Fin n) (p : Walk n) :
    p ∈ avoids hn r ↔ ∀ i : Fin 7, res hn (p.val i) ≠ r := by
  simp [avoids]

private theorem avoiding_card {n : ℕ} (hn : 0 < n) (t : Finset (Fin n))
    (hzero : (⟨0, hn⟩ : Fin n) ∉ t) :
    (t.inf (avoids hn)).card = a (n - t.card) := by
  classical
  let m := n - t.card
  have hcard : (tᶜ : Finset (Fin n)).card = m := by simp [m, card_compl]
  have hmem₀ : (⟨0, hn⟩ : Fin n) ∈ (tᶜ : Finset (Fin n)) := mem_compl.mpr hzero
  have hm : 0 < m := hcard ▸ card_pos.mpr ⟨_, hmem₀⟩
  let f : Fin m ↪o Fin n := (tᶜ : Finset (Fin n)).orderEmbOfFin hcard
  have hrange (r : Fin n) : r ∈ Set.range f ↔ r ∉ t := by
    simp [f, range_orderEmbOfFin]
  have hf₀ : f ⟨0, hm⟩ = ⟨0, hn⟩ := by
    apply le_antisymm _ (show (⟨0, hn⟩ : Fin n) ≤ f ⟨0, hm⟩ from Nat.zero_le _)
    dsimp [f]
    rw [orderEmbOfFin_zero hcard hm]
    exact min'_le _ _ hmem₀
  have hiff (p : Walk n) : p ∈ t.inf (avoids hn) ↔
      ∀ i : Fin 7, res hn (p.val i) ∈ Set.range f := by
    simp only [mem_inf, mem_avoids, hrange]
    exact ⟨fun h i hi => h _ hi i rfl, fun h r hr i he => h i (he.symm ▸ hr)⟩
  let F : Walk m → (t.inf (avoids hn) : Finset (Walk n)) := fun p =>
    ⟨⟨fun i => move hm f (p.val i), (move_valid hm hn f hf₀ p.val).mpr p.2⟩,
      (hiff _).mpr fun i => ⟨_, (move_spec hm hn f (p.val i)).2.symm⟩⟩
  have hinj : Function.Injective F := by
    intro p q he
    apply Subtype.ext
    funext i
    apply move_injective hm hn f
    exact congrArg (fun z : (t.inf (avoids hn) : Finset (Walk n)) => z.val.val i) he
  have hsurj : Function.Surjective F := by
    intro p
    have hex (i : Fin 7) : ∃ x, move hm f x = p.val.val i :=
      move_surjective hm hn f ((hiff _).mp p.2 i)
    choose q hq using hex
    have he : (fun i => move hm f (q i)) = p.val.val := funext hq
    have hqValid : WalkValid m q := (move_valid hm hn f hf₀ q).mp (he ▸ p.val.2)
    exact ⟨⟨q, hqValid⟩, Subtype.ext (Subtype.ext he)⟩
  simpa [card_walk, m] using (Fintype.card_congr (Equiv.ofBijective F ⟨hinj, hsurj⟩)).symm

private def testResidues {n : ℕ} (h : 6 < n) : Finset (Fin n) :=
  univ.map ⟨fun i : Fin 6 => ⟨i.val + 1, by omega⟩, by
    intro x y he
    apply Fin.ext
    simpa using congrArg Fin.val he⟩

private theorem testResidues_card {n : ℕ} (h : 6 < n) : (testResidues h).card = 6 := by
  simp [testResidues]

private theorem zero_not_test {n : ℕ} (h : 6 < n) :
    (⟨0, by omega⟩ : Fin n) ∉ testResidues h := by
  simp [testResidues, Fin.ext_iff]

private theorem no_walk_uses_all {n : ℕ} (h : 6 < n) (hn : 0 < n) :
    (testResidues h).inf (fun r => (avoids hn r)ᶜ) = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  let interior := (univ : Finset (Fin 5)).image fun i => res hn (p.val i.succ.castSucc)
  have hsub : testResidues h ⊆ interior := by
    intro r hr
    have hP := (mem_inf.mp hp) r hr
    simp only [mem_compl, mem_avoids, not_forall, not_ne_iff] at hP
    obtain ⟨i, hi⟩ := hP
    have hi₀ : i ≠ 0 := by
      rintro rfl
      rw [p.2.1, res_zero] at hi
      exact zero_not_test h (hi.symm ▸ hr)
    have hi₆ : i ≠ 6 := by
      rintro rfl
      rw [p.2.2.1, res_zero] at hi
      exact zero_not_test h (hi.symm ▸ hr)
    have hv₀ : i.val ≠ 0 := fun e => hi₀ (Fin.ext e)
    have hv₆ : i.val ≠ 6 := fun e => hi₆ (Fin.ext e)
    let j : Fin 5 := ⟨i.val - 1, by omega⟩
    have hj : j.succ.castSucc = i := by
      apply Fin.ext
      change i.val - 1 + 1 = i.val
      omega
    exact mem_image.mpr ⟨j, mem_univ _, by rw [hj, hi]⟩
  have hle := card_le_card hsub
  have hub : interior.card ≤ 5 := by
    dsimp [interior]
    exact card_image_le.trans_eq (by simp)
  rw [testResidues_card h] at hle
  omega

private theorem sixth_difference (n : ℕ) (h : 6 < n) :
    (a n : ℤ) = 6 * (a (n - 1) : ℤ) - 15 * (a (n - 2) : ℤ) +
      20 * (a (n - 3) : ℤ) - 15 * (a (n - 4) : ℤ) + 6 * (a (n - 5) : ℤ) -
      (a (n - 6) : ℤ) := by
  classical
  have hn : 0 < n := by omega
  let s := testResidues h
  have hcard : s.card = 6 := testResidues_card h
  have hIE := inclusion_exclusion_card_inf_compl s (avoids hn)
  rw [show s.inf (fun r => (avoids hn r)ᶜ) = ∅ from no_walk_uses_all h hn,
    card_empty, Nat.cast_zero] at hIE
  have hsum :
      (∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card * ((t.inf (avoids hn)).card : ℤ)) =
        ∑ k ∈ range 7, (-1 : ℤ) ^ k * (a (n - k) : ℤ) * (Nat.choose 6 k : ℤ) := by
    rw [powerset_card_biUnion, sum_biUnion, hcard]
    swap
    · intro i hi j hj hij
      exact pairwise_disjoint_powersetCard s hij
    apply sum_congr rfl
    intro k hk
    calc
      _ = ∑ _t ∈ s.powersetCard k, (-1 : ℤ) ^ k * (a (n - k) : ℤ) := by
        apply sum_congr rfl
        intro t ht
        obtain ⟨hts, htk⟩ := mem_powersetCard.mp ht
        rw [avoiding_card hn t (fun hh => zero_not_test h (hts hh)), htk]
      _ = _ := by simp [Finset.sum_const, card_powersetCard, hcard, mul_comm]
  rw [hsum] at hIE
  norm_num [sum_range_succ, Nat.choose] at hIE
  linarith

private def finish (w : Fin 5 → ℤ) : Fin 6 → ℤ :=
  Fin.snoc w (-(w 0 + w 1 + w 2 + w 3 + w 4))

private def tailsOK (n : ℕ) (v : Fin 6 → ℤ) : Bool :=
  decide (-(n : ℤ) ≤ v 5 ∧ v 5 ≤ n) &&
  decide (v 0 + v 1 ≠ 0) && decide (v 1 + v 2 ≠ 0) && decide (v 2 + v 3 ≠ 0) &&
  decide (v 3 + v 4 ≠ 0) && decide (v 4 + v 5 ≠ 0) &&
  decide (v 0 + v 1 + v 2 ≠ 0) && decide (v 1 + v 2 + v 3 ≠ 0) &&
  decide (v 2 + v 3 + v 4 ≠ 0) && decide (v 3 + v 4 + v 5 ≠ 0)

private def entry (n : ℕ) : ℕ ↪ ℤ :=
  ⟨fun k => (k : ℤ) - n, fun x y h => by
    have h' : (x : ℤ) - n = (y : ℤ) - n := h
    omega⟩

private def entries (n : ℕ) : Finset ℤ := (range (2 * n + 1)).map (entry n)

private theorem entries_mem (n : ℕ) (x : ℤ) : x ∈ entries n ↔ -(n : ℤ) ≤ x ∧ x ≤ n := by
  simp only [entries, mem_map, mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    change -(n : ℤ) ≤ (k : ℤ) - n ∧ (k : ℤ) - n ≤ n
    omega
  · intro hx
    refine ⟨(x + n).toNat, by omega, ?_⟩
    change ((x + (n : ℤ)).toNat : ℤ) - n = x
    omega

private def prefixes (n : ℕ) : Finset (Fin 5 → ℤ) :=
  (Fintype.piFinset fun _ : Fin 5 => entries n).filter fun w => tailsOK n (finish w)

private theorem tailsOK_iff (n : ℕ) (v : Fin 6 → ℤ) :
    tailsOK n v = true ↔
      (-(n : ℤ) ≤ v 5 ∧ v 5 ≤ n) ∧
      (∀ i : Fin 5, v i.castSucc + v i.succ ≠ 0) ∧
      ∀ i : Fin 4, v i.castSucc.castSucc + v i.succ.castSucc + v i.succ.succ ≠ 0 := by
  simp only [tailsOK, Bool.and_eq_true, decide_eq_true_eq, Fin.forall_fin_succ, Fin.forall_fin_zero]
  change (((((((((-(n : ℤ) ≤ v 5 ∧ v 5 ≤ n) ∧ v 0 + v 1 ≠ 0) ∧ v 1 + v 2 ≠ 0) ∧
      v 2 + v 3 ≠ 0) ∧ v 3 + v 4 ≠ 0) ∧ v 4 + v 5 ≠ 0) ∧ v 0 + v 1 + v 2 ≠ 0) ∧
      v 1 + v 2 + v 3 ≠ 0) ∧ v 2 + v 3 + v 4 ≠ 0) ∧ v 3 + v 4 + v 5 ≠ 0 ↔ _
  tauto

private theorem sum_fin5 (w : Fin 5 → ℤ) :
    (∑ i, w i) = w 0 + w 1 + w 2 + w 3 + w 4 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change w 0 + (w 1 + (w 2 + (w 3 + (w 4 + 0)))) = _
  ring

private theorem finish_valid (n : ℕ) (w : Fin 5 → ℤ) :
    w ∈ prefixes n ↔ Good n (finish w) := by
  have hsum : (∑ i, finish w i) = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [finish, Fin.snoc_castSucc, Fin.snoc_last, sum_fin5, add_neg_cancel]
  have hbounds :
      (∀ i : Fin 6, -(n : ℤ) ≤ finish w i ∧ finish w i ≤ n) ↔
      (∀ i : Fin 5, -(n : ℤ) ≤ w i ∧ w i ≤ n) ∧ (-(n : ℤ) ≤ finish w 5 ∧ finish w 5 ≤ n) := by
    rw [Fin.forall_fin_succ']
    simp only [finish, Fin.snoc_castSucc]
    rfl
  simp only [prefixes, mem_filter, Fintype.mem_piFinset, entries_mem, tailsOK_iff, Good,
    hsum, true_and, hbounds]
  tauto

private theorem prefixes_card (n : ℕ) : (prefixes n).card = a n := by
  classical
  change (prefixes n).card = (arrays n).card
  refine card_bij (fun w _ => finish w) ?_ ?_ ?_
  · intro w hw
    exact (arrays_mem n _).mpr ((finish_valid n w).mp hw)
  · intro w hw w' hw' he
    funext i
    simpa [finish] using congrArg (fun v : Fin 6 → ℤ => v i.castSucc) he
  · intro v hv
    have hs : (∑ i, v i) = 0 := ((arrays_mem n v).mp hv).2.1
    rw [Fin.sum_univ_castSucc] at hs
    have hlast : -(Fin.init v 0 + Fin.init v 1 + Fin.init v 2 + Fin.init v 3 + Fin.init v 4) =
        v (Fin.last 5) := by
      change (∑ i, Fin.init v i) + v (Fin.last 5) = 0 at hs
      rw [sum_fin5] at hs
      linarith
    have he : finish (Fin.init v) = v := by
      rw [finish, hlast, Fin.snoc_init_self]
    have hp : Good n (finish (Fin.init v)) := by
      rw [he]
      exact (arrays_mem n v).mp hv
    exact ⟨Fin.init v, (finish_valid n _).mpr hp, he⟩

private def passFour (x y z w : ℤ) : Prop :=
  x + y ≠ 0 ∧ y + z ≠ 0 ∧ z + w ≠ 0 ∧ x + y + z + w ≠ 0 ∧
    x + y + z ≠ 0 ∧ y + z + w ≠ 0

private instance (x y z w : ℤ) : Decidable (passFour x y z w) := by
  unfold passFour
  infer_instance

private def lower (n : ℕ) (s : ℤ) : ℤ := max (-(n : ℤ)) (-n - s)

private def upper (n : ℕ) (s : ℤ) : ℤ := min (n : ℤ) (n - s)

private noncomputable def rowSet (n : ℕ) (x y z w : ℤ) : Finset ℤ :=
  if passFour x y z w then
    let s := x + y + z + w
    ((Icc (lower n s) (upper n s)).erase (-w)).erase (-(z + w))
  else ∅

private def rowCount (n : ℕ) (x y z w : ℤ) : ℕ :=
  if passFour x y z w then
    let s := x + y + z + w
    let l := lower n s
    let u := upper n s
    (u + 1 - l).toNat - (if l ≤ -w ∧ -w ≤ u then 1 else 0) -
      (if -(z + w) ≠ -w ∧ l ≤ -(z + w) ∧ -(z + w) ≤ u then 1 else 0)
  else 0

private theorem rowCount_spec (n : ℕ) (x y z w : ℤ) :
    (rowSet n x y z w).card = rowCount n x y z w := by
  unfold rowSet rowCount
  split_ifs
  · rw [card_erase_eq_ite, card_erase_eq_ite]
    simp only [mem_erase, mem_Icc, Int.card_Icc]
    split_ifs <;> omega
  · rfl

private theorem mem_rowSet (n : ℕ) (p : Fin 4 → ℤ) (e : ℤ) :
    e ∈ rowSet n (p 0) (p 1) (p 2) (p 3) ↔
      e ∈ entries n ∧ tailsOK n (finish (Fin.snoc p e)) = true := by
  simp only [entries_mem, tailsOK, Bool.and_eq_true, decide_eq_true_eq]
  let x := p 0
  let y := p 1
  let z := p 2
  let w := p 3
  let f := -(x + y + z + w + e)
  change e ∈ rowSet n x y z w ↔ (-(n : ℤ) ≤ e ∧ e ≤ n) ∧
    (((((((((-(n : ℤ) ≤ f ∧ f ≤ n) ∧ x + y ≠ 0) ∧ y + z ≠ 0) ∧ z + w ≠ 0) ∧
      w + e ≠ 0) ∧ e + f ≠ 0) ∧ x + y + z ≠ 0) ∧ y + z + w ≠ 0) ∧
      z + w + e ≠ 0) ∧ w + e + f ≠ 0
  unfold rowSet
  split_ifs with h
  · simp only [mem_erase, mem_Icc, lower, upper, max_le_iff, le_min_iff]
    dsimp [f]
    unfold passFour at h
    omega
  · simp only [notMem_empty, false_iff]
    dsimp [f]
    unfold passFour at h
    omega

private def fourPrefixes (n : ℕ) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset fun _ => entries n

private def initialCount (n : ℕ) : ℕ :=
  ∑ p ∈ fourPrefixes n, rowCount n (p 0) (p 1) (p 2) (p 3)

private theorem initialCount_spec (n : ℕ) : initialCount n = a n := by
  classical
  rw [← prefixes_card]
  symm
  rw [card_eq_sum_card_fiberwise (f := Fin.init) (t := fourPrefixes n)]
  · apply sum_congr rfl
    intro p hp
    rw [← rowCount_spec]
    have hP : ∀ i, p i ∈ entries n := Fintype.mem_piFinset.mp hp
    refine card_bij' (fun v _ => v (Fin.last 4)) (fun e _ => Fin.snoc p e) ?_ ?_ ?_ ?_
    · intro v hv
      obtain ⟨hv, heq⟩ := mem_filter.mp hv
      obtain ⟨hvD, hvT⟩ := mem_filter.mp hv
      refine (mem_rowSet n p _).mpr
        ⟨Fintype.mem_piFinset.mp hvD (Fin.last 4), ?_⟩
      rw [← heq, Fin.snoc_init_self]
      exact hvT
    · intro e he
      obtain ⟨heD, heT⟩ := (mem_rowSet n p e).mp he
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, heT⟩, by simp⟩
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using heD
      · simpa using hP j
    · intro v hv
      have h := (mem_filter.mp hv).2
      rw [← h, Fin.snoc_init_self]
    · intro e he
      exact Fin.snoc_last _ _
  · intro v hv
    have hvD := (mem_filter.mp hv).1
    exact Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hvD i.castSucc

private def rowPrefixCount (n : ℕ) (x : ℤ) : ℕ :=
  ∑ tail ∈ Fintype.piFinset (fun _ : Fin 3 => entries n),
    rowCount n x (tail 0) (tail 1) (tail 2)

private theorem initialCount_split (n : ℕ) :
    initialCount n = ∑ x ∈ entries n, rowPrefixCount n x := by
  classical
  unfold initialCount rowPrefixCount
  rw [← sum_product (entries n) (Fintype.piFinset fun _ : Fin 3 => entries n)
    (fun v => rowCount n v.1 (v.2 0) (v.2 1) (v.2 2))]
  refine sum_bij' (fun p _ => (p 0, Fin.tail p)) (fun v _ => Fin.cons v.1 v.2) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have h := Fintype.mem_piFinset.mp hp
    exact mem_product.mpr ⟨h 0, Fintype.mem_piFinset.mpr fun i => h i.succ⟩
  · intro v hv
    rw [mem_product] at hv
    apply Fintype.mem_piFinset.mpr
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hv.1
    · simpa using Fintype.mem_piFinset.mp hv.2 j
  · intro p hp
    exact Fin.cons_self_tail p
  · intro v hv
    simp
  · intro p hp
    rfl

private def rowTable : ℕ → List ℕ
  | 0 => [0]
  | 1 => [0, 0, 0]
  | 2 => [44, 32, 60, 32, 44]
  | 3 => [317, 302, 283, 428, 283, 302, 317]
  | 4 => [1177, 1189, 1188, 1159, 1582, 1159, 1188, 1189, 1177]
  | 5 => [3158, 3251, 3318, 3338, 3296, 4230, 3296, 3338, 3318, 3251, 3158]
  | 6 => [6970, 7222, 7431, 7570, 7618, 7560, 9310, 7560, 7618, 7570, 7431, 7222, 6970]
  | _ => []

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem rowTable_spec (n : ℕ) (hn : n ≤ 6) (k : ℕ) (hk : k < 2 * n + 1) :
    rowPrefixCount n ((k : ℤ) - n) = (rowTable n)[k]! := by
  interval_cases n <;> interval_cases k <;> decide +kernel

private theorem initialCount_table (n : ℕ) (hn : n ≤ 6) :
    initialCount n = ∑ k ∈ range (2 * n + 1), (rowTable n)[k]! := by
  rw [initialCount_split, entries, sum_map]
  exact sum_congr rfl fun k hk => rowTable_spec n hn k (mem_range.mp hk)

private theorem initial :
    a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 212 ∧ a 3 = 2232 ∧
    a 4 = 11008 ∧ a 5 = 36952 ∧ a 6 = 98052 := by
  simp only [← initialCount_spec, initialCount_table _ (by decide : 0 ≤ 6),
    initialCount_table _ (by decide : 1 ≤ 6), initialCount_table _ (by decide : 2 ≤ 6),
    initialCount_table _ (by decide : 3 ≤ 6), initialCount_table _ (by decide : 4 ≤ 6),
    initialCount_table _ (by decide : 5 ≤ 6), initialCount_table _ (by decide : 6 ≤ 6)]
  decide

private theorem lhs_coeff (f : ℕ → ℤ) (n : ℕ) :
    coeff n (PowerSeries.mk f * (1 - X) ^ 6) =
      f n - (if 1 ≤ n then 6 * f (n - 1) else 0) +
        (if 2 ≤ n then 15 * f (n - 2) else 0) -
        (if 3 ≤ n then 20 * f (n - 3) else 0) +
        (if 4 ≤ n then 15 * f (n - 4) else 0) -
        (if 5 ≤ n then 6 * f (n - 5) else 0) +
        (if 6 ≤ n then f (n - 6) else 0) := by
  let p := PowerSeries.mk f
  change coeff n (p * _) = _
  have hp : p * (1 - X) ^ 6 = p - C 6 * (p * X ^ 1) + C 15 * (p * X ^ 2) -
      C 20 * (p * X ^ 3) + C 15 * (p * X ^ 4) - C 6 * (p * X ^ 5) + p * X ^ 6 := by
    norm_num [map_natCast]
    ring
  rw [hp]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow']
  dsimp only [p]
  simp only [coeff_mk, mul_ite, mul_zero]

private theorem rhs_coeff (n : ℕ) :
    coeff n (4 * X ^ 2 * (53 + 240 * X + 199 * X ^ 2 + 36 * X ^ 3) : ℤ⟦X⟧) =
      (if n = 2 then 212 else 0) + (if n = 3 then 960 else 0) +
      (if n = 4 then 796 else 0) + (if n = 5 then 144 else 0) := by
  have h : (4 * X ^ 2 * (53 + 240 * X + 199 * X ^ 2 + 36 * X ^ 3) : ℤ⟦X⟧) =
      C 212 * X ^ 2 + C 960 * X ^ 3 + C 796 * X ^ 4 + C 144 * X ^ 5 := by
    norm_num [map_natCast]
    ring
  rw [h]
  simp only [map_add, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]

end A200433Proof

open A200433Proof PowerSeries
open OMA.S_oeis_a200433 (a)

theorem OMA.solution : type_of% @OMA.S_oeis_a200433.main := by
  refine ⟨?_, sixth_difference⟩
  ext n
  rw [lhs_coeff, rhs_coeff]
  by_cases hn : n ≤ 6
  · obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := initial
    interval_cases n <;> norm_num [h₀, h₁, h₂, h₃, h₄, h₅, h₆]
  · have h1 : 1 ≤ n := by omega
    have h2 : 2 ≤ n := by omega
    have h3 : 3 ≤ n := by omega
    have h4 : 4 ≤ n := by omega
    have h5 : 5 ≤ n := by omega
    have h6 : 6 ≤ n := by omega
    simp [h1, h2, h3, h4, h5, h6, show n ≠ 2 by omega, show n ≠ 3 by omega,
      show n ≠ 4 by omega, show n ≠ 5 by omega]
    linarith [sixth_difference n (by omega)]
