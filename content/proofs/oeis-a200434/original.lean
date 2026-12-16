import OMAStatements.S_oeis_a200434
import Mathlib

/-!
Credit: @RiverMint78

Partial sums turn the seven increments into a walk with six interior
positions. The residue-compression argument, also used in our proof of
A200433, gives the seventh finite difference by inclusion-exclusion.
-/

namespace A200434Proof

open Finset PowerSeries
open OMA.S_oeis_a200434 (a)

private def Good (n : ℕ) (v : Fin 7 → ℤ) : Prop :=
  (∀ i, -(n : ℤ) ≤ v i ∧ v i ≤ n) ∧
    (∑ i, v i = 0) ∧
    (∀ i : Fin 6, v i.castSucc + v i.succ ≠ 0) ∧
    ∀ i : Fin 5, v i.castSucc.castSucc + v i.succ.castSucc + v i.succ.succ ≠ 0

private def WalkValid (n : ℕ) (p : Fin 8 → ℤ) : Prop :=
  p 0 = 0 ∧ p 7 = 0 ∧
    (∀ i : Fin 7, p i.succ ≤ p i.castSucc + n ∧ p i.castSucc ≤ p i.succ + n) ∧
    (∀ i : Fin 6, p i.castSucc.castSucc ≠ p i.succ.succ) ∧
    ∀ i : Fin 5, p i.castSucc.castSucc.castSucc ≠ p i.succ.succ.succ

private abbrev Walk (n : ℕ) := {p : Fin 8 → ℤ // WalkValid n p}

private def partialSums (v : Fin 7 → ℤ) : Fin 8 → ℤ :=
  ![0, v 0, v 0 + v 1, v 0 + v 1 + v 2, v 0 + v 1 + v 2 + v 3,
    v 0 + v 1 + v 2 + v 3 + v 4, v 0 + v 1 + v 2 + v 3 + v 4 + v 5,
    v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6]

private def steps (p : Fin 8 → ℤ) (i : Fin 7) : ℤ := p i.succ - p i.castSucc

private theorem prefix_step (v : Fin 7 → ℤ) : steps (partialSums v) = v := by
  funext i
  fin_cases i <;> simp [steps, partialSums]

private theorem step_prefix (p : Fin 8 → ℤ) (hzero : p 0 = 0) : partialSums (steps p) = p := by
  funext i
  fin_cases i <;> simp [steps, partialSums, hzero]

private theorem step_valid (n : ℕ) (p : Fin 8 → ℤ) (hzero : p 0 = 0) :
    Good n (steps p) ↔ WalkValid n p := by
  simp only [Good, WalkValid, hzero, true_and]
  have hsum : (∑ i, steps p i) = p 7 := by
    simp [Fin.sum_univ_succ, steps, hzero]
  have hp (i : Fin 6) :
      steps p i.castSucc + steps p i.succ = p i.succ.succ - p i.castSucc.castSucc := by
    fin_cases i <;> simp [steps]
  have ht (i : Fin 5) :
      steps p i.castSucc.castSucc + steps p i.succ.castSucc + steps p i.succ.succ =
        p i.succ.succ.succ - p i.castSucc.castSucc.castSucc := by
    fin_cases i <;> simp [steps]
  rw [hsum]
  simp only [hp, ht, sub_ne_zero]
  constructor
  · rintro ⟨hb, h7, hp, ht⟩
    refine ⟨h7, ?_, fun i => (hp i).symm, fun i => (ht i).symm⟩
    intro i
    have h := hb i
    dsimp [steps] at h
    omega
  · rintro ⟨h7, hb, hp, ht⟩
    refine ⟨?_, h7, fun i => (hp i).symm, fun i => (ht i).symm⟩
    intro i
    have h := hb i
    dsimp [steps]
    omega

private def walkEquiv (n : ℕ) : {v : Fin 7 → ℤ // Good n v} ≃ Walk n where
  toFun v := ⟨partialSums v, (step_valid n _ rfl).mp (by simpa only [prefix_step] using v.2)⟩
  invFun p := ⟨steps p, (step_valid n _ p.2.1).mpr p.2⟩
  left_inv v := Subtype.ext (prefix_step v)
  right_inv p := Subtype.ext (step_prefix p p.2.1)

private noncomputable def arrays (n : ℕ) : Finset (Fin 7 → ℤ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin 7 => Icc (-(n : ℤ)) n).filter fun v =>
    (∑ i, v i = 0) ∧
      (∀ i : Fin 6, v i.castSucc + v i.succ ≠ 0) ∧
      ∀ i : Fin 5, v i.castSucc.castSucc + v i.succ.castSucc + v i.succ.succ ≠ 0

private theorem arrays_mem (n : ℕ) (v : Fin 7 → ℤ) : v ∈ arrays n ↔ Good n v := by
  classical
  simp [arrays, Good, Fintype.mem_piFinset]

private theorem a_card (n : ℕ) : (arrays n).card = a n := by
  rw [← Set.ncard_coe_finset]
  unfold a
  congr 1
  ext v
  simp only [Finset.mem_coe, arrays_mem, Set.mem_ofPred_eq, Good]
  constructor
  · rintro ⟨hb, hs, hp, ht⟩
    exact ⟨hb, hs, fun i hi => hp ⟨i, by omega⟩, fun i hi => ht ⟨i, by omega⟩⟩
  · rintro ⟨hb, hs, hp, ht⟩
    refine ⟨hb, hs, fun i => hp i.val (by omega), fun i => ht i.val (by omega)⟩

private noncomputable local instance finWalk (n : ℕ) : Fintype (Walk n) :=
  Fintype.ofEquiv (arrays n) <|
    (Equiv.subtypeEquivProp (funext fun v => propext (arrays_mem n v))).trans (walkEquiv n)

private theorem card_walk (n : ℕ) : @Fintype.card (Walk n) (finWalk n) = a n := by
  rw [← Fintype.card_congr
    ((Equiv.subtypeEquivProp (funext fun v => propext (arrays_mem n v))).trans (walkEquiv n))]
  exact (Fintype.card_coe (arrays n)).trans (a_card n)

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
    (f : Fin m ↪o Fin n) (h₀ : f ⟨0, hm⟩ = ⟨0, hn⟩) (p : Fin 8 → ℤ) :
    WalkValid n (fun i => move hm f (p i)) ↔ WalkValid m p := by
  have hinj := move_injective hm hn f
  have hz := move_zero hm hn f h₀
  have hziff (x : ℤ) : move hm f x = 0 ↔ x = 0 := calc
    move hm f x = 0 ↔ move hm f x = move hm f 0 := by rw [hz]
    _ ↔ x = 0 := hinj.eq_iff
  simp only [WalkValid, hziff, ne_eq, hinj.eq_iff, move_le hm hn f]

private noncomputable def avoids {n : ℕ} (hn : 0 < n) (r : Fin n) : Finset (Walk n) := by
  classical
  exact univ.filter fun p => ∀ i : Fin 8, res hn (p.val i) ≠ r

private theorem mem_avoids {n : ℕ} (hn : 0 < n) (r : Fin n) (p : Walk n) :
    p ∈ avoids hn r ↔ ∀ i : Fin 8, res hn (p.val i) ≠ r := by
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
      ∀ i : Fin 8, res hn (p.val i) ∈ Set.range f := by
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
    have hex (i : Fin 8) : ∃ x, move hm f x = p.val.val i :=
      move_surjective hm hn f ((hiff _).mp p.2 i)
    choose q hq using hex
    have he : (fun i => move hm f (q i)) = p.val.val := funext hq
    have hqValid : WalkValid m q := (move_valid hm hn f hf₀ q).mp (he ▸ p.val.2)
    exact ⟨⟨q, hqValid⟩, Subtype.ext (Subtype.ext he)⟩
  simpa [card_walk, m] using (Fintype.card_congr (Equiv.ofBijective F ⟨hinj, hsurj⟩)).symm

private def testResidues {n : ℕ} (h : 7 < n) : Finset (Fin n) :=
  univ.map ⟨fun i : Fin 7 => ⟨i.val + 1, by omega⟩, by
    intro x y he
    apply Fin.ext
    simpa using congrArg Fin.val he⟩

private theorem testResidues_card {n : ℕ} (h : 7 < n) : (testResidues h).card = 7 := by
  simp [testResidues]

private theorem zero_not_test {n : ℕ} (h : 7 < n) :
    (⟨0, by omega⟩ : Fin n) ∉ testResidues h := by
  simp [testResidues, Fin.ext_iff]

private theorem no_walk_uses_all {n : ℕ} (h : 7 < n) (hn : 0 < n) :
    (testResidues h).inf (fun r => (avoids hn r)ᶜ) = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  let interior := (univ : Finset (Fin 6)).image fun i => res hn (p.val i.succ.castSucc)
  have hsub : testResidues h ⊆ interior := by
    intro r hr
    have hP := (mem_inf.mp hp) r hr
    simp only [mem_compl, mem_avoids, not_forall, not_ne_iff] at hP
    obtain ⟨i, hi⟩ := hP
    have hi₀ : i ≠ 0 := by
      rintro rfl
      rw [p.2.1, res_zero] at hi
      exact zero_not_test h (hi.symm ▸ hr)
    have hi₆ : i ≠ 7 := by
      rintro rfl
      rw [p.2.2.1, res_zero] at hi
      exact zero_not_test h (hi.symm ▸ hr)
    have hv₀ : i.val ≠ 0 := fun e => hi₀ (Fin.ext e)
    have hv₆ : i.val ≠ 7 := fun e => hi₆ (Fin.ext e)
    let j : Fin 6 := ⟨i.val - 1, by omega⟩
    have hj : j.succ.castSucc = i := by
      apply Fin.ext
      change i.val - 1 + 1 = i.val
      omega
    exact mem_image.mpr ⟨j, mem_univ _, by rw [hj, hi]⟩
  have hle := card_le_card hsub
  have hub : interior.card ≤ 6 := by
    dsimp [interior]
    exact card_image_le.trans_eq (by simp)
  rw [testResidues_card h] at hle
  omega

private theorem seventh_difference (n : ℕ) (h : 7 < n) :
    (a n : ℤ) = 7 * (a (n - 1) : ℤ) - 21 * (a (n - 2) : ℤ) +
      35 * (a (n - 3) : ℤ) - 35 * (a (n - 4) : ℤ) + 21 * (a (n - 5) : ℤ) -
      7 * (a (n - 6) : ℤ) + (a (n - 7) : ℤ) := by
  classical
  have hn : 0 < n := by omega
  let s := testResidues h
  have hcard : s.card = 7 := testResidues_card h
  have hIE := inclusion_exclusion_card_inf_compl s (avoids hn)
  rw [show s.inf (fun r => (avoids hn r)ᶜ) = ∅ from no_walk_uses_all h hn,
    card_empty, Nat.cast_zero] at hIE
  have hsum :
      (∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card * ((t.inf (avoids hn)).card : ℤ)) =
        ∑ k ∈ range 8, (-1 : ℤ) ^ k * (a (n - k) : ℤ) * (Nat.choose 7 k : ℤ) := by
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


private def passFour (x y z w : ℤ) : Prop :=
  x + y ≠ 0 ∧ y + z ≠ 0 ∧ z + w ≠ 0 ∧ x + y + z + w ≠ 0 ∧
    x + y + z ≠ 0 ∧ y + z + w ≠ 0

private instance (x y z w : ℤ) : Decidable (passFour x y z w) := by
  unfold passFour
  infer_instance

private def firstDomain (n : ℕ) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset fun _ => entries n

private def firstFour (v : Fin 7 → ℤ) (i : Fin 4) : ℤ :=
  v ⟨i.val, by omega⟩

private def finish (p : Fin 4 → ℤ) (e v : ℤ) : Fin 7 → ℤ :=
  ![p 0, p 1, p 2, p 3, e, v - e, -(p 0 + p 1 + p 2 + p 3 + v)]

private def excludedE (s z w : ℤ) : Finset ℤ := {-w, -s, -(z + w)}

private def excludedV (w : ℤ) : Finset ℤ := {0, -w}

private def loV (n : ℕ) (s e : ℤ) : ℤ := max (-(n : ℤ) - s) (e - n)

private def hiV (n : ℕ) (s e : ℤ) : ℤ := min ((n : ℤ) - s) (e + n)

private noncomputable def vDomain (n : ℕ) (s e : ℤ) : Finset ℤ := Icc (loV n s e) (hiV n s e)

private noncomputable def tailDomain (n : ℕ) (p : Fin 4 → ℤ) : Finset (Σ _ : ℤ, ℤ) :=
  let s := p 0 + p 1 + p 2 + p 3
  if passFour (p 0) (p 1) (p 2) (p 3)
  then ((entries n) \ excludedE s (p 2) (p 3)).sigma
    (fun e => vDomain n s e \ excludedV (p 3))
  else ∅

set_option maxHeartbeats 1000000 in
private theorem finish_spec (n : ℕ) (p : Fin 4 → ℤ) (e v : ℤ) :
    Good n (finish p e v) ↔ p ∈ firstDomain n ∧ (⟨e, v⟩ : Σ _ : ℤ, ℤ) ∈ tailDomain n p := by
  let x := p 0
  let y := p 1
  let z := p 2
  let w := p 3
  let f := v - e
  let g := -(x + y + z + w + v)
  have hsum : (∑ i, finish p e v i) = 0 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change x + (y + (z + (w + (e + (f + (g + 0)))))) = 0
    dsimp [f, g]
    ring
  let B (t : ℤ) := -(n : ℤ) ≤ t ∧ t ≤ n
  simp only [Good, hsum, true_and, firstDomain, Fintype.mem_piFinset, entries_mem,
    Fin.forall_fin_succ, Fin.forall_fin_zero]
  change
    (B x ∧ B y ∧ B z ∧ B w ∧ B e ∧ B f ∧ B g ∧ True) ∧
      (x + y ≠ 0 ∧ y + z ≠ 0 ∧ z + w ≠ 0 ∧ w + e ≠ 0 ∧ e + f ≠ 0 ∧ f + g ≠ 0 ∧ True) ∧
      (x + y + z ≠ 0 ∧ y + z + w ≠ 0 ∧ z + w + e ≠ 0 ∧ w + e + f ≠ 0 ∧ e + f + g ≠ 0 ∧ True) ↔
    (B x ∧ B y ∧ B z ∧ B w ∧ True) ∧ (⟨e, v⟩ : Σ _ : ℤ, ℤ) ∈ tailDomain n p
  let s := x + y + z + w
  change _ ↔ _ ∧ (⟨e, v⟩ : Σ _ : ℤ, ℤ) ∈
    (if passFour x y z w then (entries n \ excludedE s z w).sigma
      (fun e => vDomain n s e \ excludedV w) else ∅)
  by_cases h : passFour x y z w
  · simp only [if_pos h, mem_sigma, mem_sdiff, entries_mem, excludedE, excludedV,
      mem_insert, mem_singleton, vDomain, mem_Icc, loV, hiV, max_le_iff, le_min_iff]
    unfold passFour at h
    dsimp [B, f, g, s]
    rcases h with ⟨hxy, hyz, hzw, hs, hxyz, hyzw⟩
    simp only [not_or]
    constructor
    · rintro ⟨⟨hx, hy, hz, hw, he, hf, hg, _⟩,
        ⟨hxy, hyz, hzw, hwe, hef, hfg, _⟩, ⟨hxyz, hyzw, hzwe, hwef, hefg, _⟩⟩
      repeat' first | apply And.intro | exact True.intro
      all_goals omega
    · rintro ⟨⟨hx, hy, hz, hw, _⟩, ⟨he, he₁, he₂, he₃⟩,
        ⟨⟨hlo₁, hlo₂⟩, hhi₁, hhi₂⟩, hv₁, hv₂⟩
      repeat' first | apply And.intro | exact True.intro
      all_goals omega
  · simp only [if_neg h, notMem_empty, and_false, iff_false]
    unfold passFour at h
    dsimp [B, f, g]
    omega

private theorem firstFour_finish (p : Fin 4 → ℤ) (e v : ℤ) :
    firstFour (finish p e v) = p := by
  funext i
  fin_cases i <;> rfl

private theorem finish_recover (v : Fin 7 → ℤ) (h : ∑ i, v i = 0) :
    finish (firstFour v) (v 4) (v 4 + v 5) = v := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h
  change v 0 + (v 1 + (v 2 + (v 3 + (v 4 + (v 5 + (v 6 + 0)))))) = 0 at h
  funext i
  fin_cases i <;> simp only [finish, firstFour] <;> (try rfl)
  · change v 4 + v 5 - v 4 = v 5
    omega
  · change -(v 0 + v 1 + v 2 + v 3 + (v 4 + v 5)) = v 6
    omega

private theorem a_tail_counts (n : ℕ) :
    a n = ∑ p ∈ firstDomain n, (tailDomain n p).card := by
  classical
  rw [← a_card, ← card_sigma]
  refine card_bij' (fun v _ => ⟨firstFour v, ⟨v 4, v 4 + v 5⟩⟩)
    (fun u _ => finish u.1 u.2.1 u.2.2) ?_ ?_ ?_ ?_
  · intro v hv
    have h := (arrays_mem n v).mp hv
    have hsum := h.2.1
    rw [mem_sigma, ← finish_spec]
    simpa only [finish_recover v hsum] using h
  · intro u hu
    exact (arrays_mem n _).mpr ((finish_spec n _ _ _).mpr (mem_sigma.mp hu))
  · intro v hv
    exact finish_recover v ((arrays_mem n v).mp hv).2.1
  · rintro ⟨p, e, v⟩ hu
    simp only [firstFour_finish]
    congr 1
    change (⟨e, e + (v - e)⟩ : Σ _ : ℤ, ℤ) = ⟨e, v⟩
    rw [show e + (v - e) = v by omega]

private def lenV (n : ℕ) (s e : ℤ) : ℤ :=
  max 0 (hiV n s e + 1 - loV n s e)

private theorem cast_vcard (n : ℕ) (s e : ℤ) : ((vDomain n s e).card : ℤ) = lenV n s e := by
  simp only [vDomain, Int.card_Icc, lenV]
  omega

private def eOK (n : ℕ) (s v e : ℤ) : Prop :=
  -(n : ℤ) - s ≤ v ∧ v ≤ (n : ℤ) - s ∧
    -(n : ℤ) ≤ e ∧ e ≤ n ∧ v - n ≤ e ∧ e ≤ v + n

private instance (n : ℕ) (s v e : ℤ) : Decidable (eOK n s v e) := by
  unfold eOK
  infer_instance

private noncomputable def eDomain (n : ℕ) (s v : ℤ) : Finset ℤ :=
  if -(n : ℤ) - s ≤ v ∧ v ≤ (n : ℤ) - s
  then Icc (max (-(n : ℤ)) (v - n)) (min (n : ℤ) (v + n)) else ∅

private def lenE (n : ℕ) (s v : ℤ) : ℤ :=
  if -(n : ℤ) - s ≤ v ∧ v ≤ (n : ℤ) - s
  then max 0 (min (n : ℤ) (v + n) + 1 - max (-(n : ℤ)) (v - n)) else 0

private theorem eDomain_mem (n : ℕ) (s v e : ℤ) : e ∈ eDomain n s v ↔ eOK n s v e := by
  unfold eDomain eOK
  split_ifs with h <;> simp [h, mem_Icc] <;> omega

private theorem cast_ecard (n : ℕ) (s v : ℤ) : ((eDomain n s v).card : ℤ) = lenE n s v := by
  unfold eDomain lenE
  split_ifs <;> simp only [card_empty, Nat.cast_zero, Int.card_Icc] <;> omega

private theorem sum_sdiff_sub (s t : Finset ℤ) (f : ℤ → ℤ) :
    (∑ v ∈ s \ t, f v) = (∑ v ∈ s, f v) - ∑ v ∈ t, if v ∈ s then f v else 0 := by
  classical
  have hsets : s \ t = s \ (t.filter (· ∈ s)) := by
    ext x
    simp only [mem_sdiff, mem_filter]
    tauto
  rw [hsets, ← sum_filter]
  have hs : t.filter (· ∈ s) ⊆ s := fun _ hx => (mem_filter.mp hx).2
  linarith [sum_sdiff hs (f := f)]

private theorem cast_sdiff_card (s t : Finset ℤ) :
    ((s \ t).card : ℤ) = (s.card : ℤ) - ∑ v ∈ t, if v ∈ s then (1 : ℤ) else 0 := by
  simpa using sum_sdiff_sub s t (fun _ => (1 : ℤ))

private def coreCount (n : ℕ) (s : ℤ) : ℤ := ∑ e ∈ entries n, lenV n s e

private def tri (x : ℤ) : ℤ := if x < 0 then 0 else (x + 1) * (x + 2) / 2

private def closedCore (n : ℕ) (s : ℤ) : ℤ :=
  tri (3 * (n : ℤ) - s) - 3 * tri ((n : ℤ) - s - 1) +
    3 * tri (-(n : ℤ) - s - 2) - tri (-(3 * (n : ℤ)) - s - 3)

-- The only core values used below have at most 15 summands. The four
-- triangular terms let later computations evaluate them in constant time.
set_option maxHeartbeats 0 in
private theorem core_certificate (n : ℕ) (hn : n ≤ 7) (s : ℤ)
    (hlo : -(4 * (n : ℤ)) ≤ s) (hhi : s ≤ 4 * (n : ℤ)) :
    coreCount n s = closedCore n s := by
  interval_cases n <;> interval_cases s <;> decide +kernel

private def fastTail (n : ℕ) (x y z w : ℤ) : ℤ :=
  if passFour x y z w then
    let s := x + y + z + w
    let ex := excludedE s z w
    closedCore n s - (∑ e ∈ ex, if -(n : ℤ) ≤ e ∧ e ≤ n then lenV n s e else 0) -
      ∑ v ∈ excludedV w, (lenE n s v - ∑ e ∈ ex, if eOK n s v e then 1 else 0)
  else 0

private theorem fastTail_spec (n : ℕ) (hn : n ≤ 7) (p : Fin 4 → ℤ)
    (hp : p ∈ firstDomain n) :
    ((tailDomain n p).card : ℤ) = fastTail n (p 0) (p 1) (p 2) (p 3) := by
  classical
  let s := p 0 + p 1 + p 2 + p 3
  let ex := excludedE s (p 2) (p 3)
  let es := entries n \ ex
  let vs := excludedV (p 3)
  have hP : ∀ i, -(n : ℤ) ≤ p i ∧ p i ≤ n :=
    fun i => (entries_mem n _).mp (Fintype.mem_piFinset.mp hp i)
  have hl : -(4 * (n : ℤ)) ≤ s := by dsimp [s]; linarith [(hP 0).1,(hP 1).1,(hP 2).1,(hP 3).1]
  have hu : s ≤ 4 * (n : ℤ) := by dsimp [s]; linarith [(hP 0).2,(hP 1).2,(hP 2).2,(hP 3).2]
  unfold tailDomain fastTail
  split_ifs with h
  · rw [card_sigma, Nat.cast_sum]
    change (∑ e ∈ es, ((vDomain n s e \ vs).card : ℤ)) =
      closedCore n s - _ - ∑ v ∈ vs, (lenE n s v - ∑ e ∈ ex, if eOK n s v e then 1 else 0)
    have hv (v : ℤ) :
        (∑ e ∈ es, if v ∈ vDomain n s e then (1 : ℤ) else 0) =
          lenE n s v - ∑ e ∈ ex, if eOK n s v e then 1 else 0 := by
      have hsets : es.filter (fun e => v ∈ vDomain n s e) = eDomain n s v \ ex := by
        ext e
        simp only [es, mem_filter, mem_sdiff, entries_mem, vDomain, mem_Icc, loV, hiV,
          max_le_iff, le_min_iff, eDomain_mem, eOK]
        constructor
        · rintro ⟨⟨hb, hex⟩, hv⟩
          exact ⟨by omega, hex⟩
        · rintro ⟨hv, hex⟩
          exact ⟨⟨by omega, hex⟩, by omega⟩
      rw [← sum_filter, hsets]
      simpa only [sum_const, nsmul_eq_mul, mul_one, eDomain_mem, cast_ecard] using
        cast_sdiff_card (eDomain n s v) ex
    simp_rw [cast_sdiff_card, cast_vcard]
    rw [sum_sub_distrib, sum_comm (s := es) (t := vs)]
    simp_rw [hv]
    rw [show (∑ e ∈ es, lenV n s e) =
        closedCore n s - ∑ e ∈ ex, if -(n : ℤ) ≤ e ∧ e ≤ n then lenV n s e else 0 by
      rw [show es = entries n \ ex from rfl, sum_sdiff_sub, ← coreCount, core_certificate n hn s hl hu]
      simp only [entries_mem]]
  · simp

private def initialCount (n : ℕ) : ℤ :=
  ∑ p ∈ firstDomain n, fastTail n (p 0) (p 1) (p 2) (p 3)

private theorem initialCount_spec (n : ℕ) (hn : n ≤ 7) : (a n : ℤ) = initialCount n := by
  rw [a_tail_counts, Nat.cast_sum]
  exact sum_congr rfl fun _ hp => fastTail_spec n hn _ hp

private def rowPrefixCount (n : ℕ) (x : ℤ) : ℤ :=
  ∑ tail ∈ Fintype.piFinset (fun _ : Fin 3 => entries n),
    fastTail n x (tail 0) (tail 1) (tail 2)

private theorem initialCount_split (n : ℕ) :
    initialCount n = ∑ x ∈ entries n, rowPrefixCount n x := by
  classical
  unfold initialCount rowPrefixCount
  rw [← sum_product (entries n) (Fintype.piFinset fun _ : Fin 3 => entries n)
    (fun v => fastTail n v.1 (v.2 0) (v.2 1) (v.2 2))]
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

private def rowTable : ℕ → List ℤ
  | 0 => [0]
  | 1 => [0, 0, 0]
  | 2 => [131, 90, 152, 90, 131]
  | 3 => [1454, 1325, 1268, 1804, 1268, 1325, 1454]
  | 4 => [7464, 7314, 7231, 7204, 9426, 7204, 7231, 7314, 7464]
  | 5 => [25766, 25930, 26104, 26241, 26330, 32722, 26330, 26241, 26104, 25930, 25766]
  | 6 => [69757, 70992, 72106, 73002, 73621, 73952, 88742, 73952, 73621, 73002, 72106, 70992, 69757]
  | 7 => [160308, 163947, 167238, 170020, 172172, 173623, 174362, 203994, 174362, 173623, 172172, 170020, 167238, 163947, 160308]
  | _ => []

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem rowTable_spec (n : ℕ) (hn : n ≤ 7) (k : ℕ) (hk : k < 2 * n + 1) :
    rowPrefixCount n ((k : ℤ) - n) = (rowTable n)[k]! := by
  interval_cases n <;> interval_cases k <;> decide +kernel

private theorem initialCount_table (n : ℕ) (hn : n ≤ 7) :
    initialCount n = ∑ k ∈ range (2 * n + 1), (rowTable n)[k]! := by
  rw [initialCount_split, entries, sum_map]
  exact sum_congr rfl fun k hk => rowTable_spec n hn k (mem_range.mp hk)

private theorem initial :
    a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 594 ∧ a 3 = 9898 ∧ a 4 = 67852 ∧
      a 5 = 293464 ∧ a 6 = 955602 ∧ a 7 = 2567334 := by
  have counts : (a 0 : ℤ) = 0 ∧ (a 1 : ℤ) = 0 ∧ (a 2 : ℤ) = 594 ∧ (a 3 : ℤ) = 9898 ∧
      (a 4 : ℤ) = 67852 ∧ (a 5 : ℤ) = 293464 ∧ (a 6 : ℤ) = 955602 ∧ (a 7 : ℤ) = 2567334 := by
    simp only [initialCount_spec _ (by decide : 0 ≤ 7), initialCount_spec _ (by decide : 1 ≤ 7),
      initialCount_spec _ (by decide : 2 ≤ 7), initialCount_spec _ (by decide : 3 ≤ 7),
      initialCount_spec _ (by decide : 4 ≤ 7), initialCount_spec _ (by decide : 5 ≤ 7),
      initialCount_spec _ (by decide : 6 ≤ 7), initialCount_spec _ (by decide : 7 ≤ 7),
      initialCount_table _ (by decide : 0 ≤ 7), initialCount_table _ (by decide : 1 ≤ 7),
      initialCount_table _ (by decide : 2 ≤ 7), initialCount_table _ (by decide : 3 ≤ 7),
      initialCount_table _ (by decide : 4 ≤ 7), initialCount_table _ (by decide : 5 ≤ 7),
      initialCount_table _ (by decide : 6 ≤ 7), initialCount_table _ (by decide : 7 ≤ 7)]
    decide
  exact_mod_cast counts

private def poly (n : ℕ) : ℚ :=
  5887 / 180 * n ^ 6 - 5813 / 60 * n ^ 5 + 6083 / 36 * n ^ 4 -
    2191 / 12 * n ^ 3 + 9119 / 90 * n ^ 2 - 353 / 15 * n

private theorem a_poly (n : ℕ) : (a n : ℚ) = poly n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 7
    · obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := initial
      interval_cases n <;> norm_num [poly, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇]
    · have hrec : (a n : ℚ) = 7 * (a (n - 1) : ℚ) - 21 * (a (n - 2) : ℚ) +
          35 * (a (n - 3) : ℚ) - 35 * (a (n - 4) : ℚ) + 21 * (a (n - 5) : ℚ) -
          7 * (a (n - 6) : ℚ) + (a (n - 7) : ℚ) := by
        exact_mod_cast seventh_difference n (by omega)
      rw [hrec, ih (n - 1) (by omega), ih (n - 2) (by omega), ih (n - 3) (by omega),
        ih (n - 4) (by omega), ih (n - 5) (by omega), ih (n - 6) (by omega), ih (n - 7) (by omega)]
      unfold poly
      push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
        Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_sub (show 4 ≤ n by omega),
        Nat.cast_sub (show 5 ≤ n by omega), Nat.cast_sub (show 6 ≤ n by omega), Nat.cast_sub (show 7 ≤ n by omega)]
      ring

private theorem lhs_coeff (f : ℕ → ℤ) (n : ℕ) :
    coeff n (PowerSeries.mk f * (1 - X) ^ 7) =
      f n - (if 1 ≤ n then 7 * f (n - 1) else 0) +
        (if 2 ≤ n then 21 * f (n - 2) else 0) -
        (if 3 ≤ n then 35 * f (n - 3) else 0) +
        (if 4 ≤ n then 35 * f (n - 4) else 0) -
        (if 5 ≤ n then 21 * f (n - 5) else 0) +
        (if 6 ≤ n then 7 * f (n - 6) else 0) -
        (if 7 ≤ n then f (n - 7) else 0) := by
  let p := PowerSeries.mk f
  change coeff n (p * _) = _
  have hp : p * (1 - X) ^ 7 = p - C 7 * (p * X ^ 1) + C 21 * (p * X ^ 2) -
      C 35 * (p * X ^ 3) + C 35 * (p * X ^ 4) - C 21 * (p * X ^ 5) +
      C 7 * (p * X ^ 6) - p * X ^ 7 := by
    norm_num [map_natCast]
    ring
  rw [hp]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow']
  dsimp only [p]
  simp only [coeff_mk, mul_ite, mul_zero]

private theorem rhs_coeff (n : ℕ) :
    coeff n (2 * X ^ 2 * (297 + 2870 * X + 5520 * X ^ 2 + 2784 * X ^ 3 + 303 * X ^ 4) : ℤ⟦X⟧) =
      (if n = 2 then 594 else 0) + (if n = 3 then 5740 else 0) +
      (if n = 4 then 11040 else 0) + (if n = 5 then 5568 else 0) + (if n = 6 then 606 else 0) := by
  have h : (2 * X ^ 2 * (297 + 2870 * X + 5520 * X ^ 2 + 2784 * X ^ 3 + 303 * X ^ 4) : ℤ⟦X⟧) =
      C 594 * X ^ 2 + C 5740 * X ^ 3 + C 11040 * X ^ 4 + C 5568 * X ^ 5 + C 606 * X ^ 6 := by
    norm_num [map_natCast]
    ring
  rw [h]
  simp only [map_add, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]

end A200434Proof

open A200434Proof PowerSeries
open OMA.S_oeis_a200434 (a)

theorem OMA.solution : type_of% @OMA.S_oeis_a200434.main := by
  refine ⟨fun n _ => a_poly n, ?_, seventh_difference⟩
  have hzero (i : ℕ) : (if i = 0 then (0 : ℤ) else (a i : ℤ)) = (a i : ℤ) := by
    split_ifs with h
    · subst i
      simp [initial.1]
    · rfl
  ext n
  simp only [hzero]
  rw [lhs_coeff, rhs_coeff]
  by_cases hn : n ≤ 7
  · obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := initial
    interval_cases n <;> norm_num [h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇]
  · have h1 : 1 ≤ n := by omega
    have h2 : 2 ≤ n := by omega
    have h3 : 3 ≤ n := by omega
    have h4 : 4 ≤ n := by omega
    have h5 : 5 ≤ n := by omega
    have h6 : 6 ≤ n := by omega
    have h7 : 7 ≤ n := by omega
    simp [h1, h2, h3, h4, h5, h6, h7, show n ≠ 2 by omega, show n ≠ 3 by omega,
      show n ≠ 4 by omega, show n ≠ 5 by omega, show n ≠ 6 by omega]
    linarith [seventh_difference n (by omega)]
