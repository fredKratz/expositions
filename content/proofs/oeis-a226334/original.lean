import OMAStatements.S_oeis_a226334
import Mathlib

/-!
# OEIS A226334: proof of Barker's recurrence and generating function

`a n` counts the nondecreasing vectors v in {-2..2}^n for which some w in {-2..2}^n has
v . w = n.

1. Reachable dot products (`reach`, by induction over the positions): the values v . w are exactly
   the t with |t| ≤ 2 * Sum |v i| that are even unless some entry of v is odd. So v counts iff
   n ≤ 2 * (p + 2 * q) and (p ≥ 1 or n even), where p entries have absolute value 1 and q have
   absolute value 2.
2. A nondecreasing vector is determined by its thresholds (`mono_iff`, `mk`), which gives a
   bijection with the tuples (q, p, number of -2s, number of -1s) (`a_eq_card`); hence
   a n = Sum over the allowed (q, p) of (q + 1) * (p + 1).
3. That double sum is evaluated in closed form: 24 * a (4 m + r) is a quartic in m for each
   r = 0..3 (`cf0` .. `cf3`).
4. The recurrence and the generating function follow from the closed form by `ring`.

Controls: `controls` proves a(1..13) = 2, 14, 23, 67, 100, 202, 281, 479, 636, 971, 1243, 1770,
2205 from the definition; these are the entry's first 13 terms.
-/

namespace OMA.A226334Proof

open OMA.S_oeis_a226334

/-! ## Part 1: which dot products a vector reaches -/

theorem mem_vectors {n : ℕ} (v : Fin n → ℤ) : v ∈ vectors n ↔ ∀ i, -2 ≤ v i ∧ v i ≤ 2 := by
  simp only [vectors, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h i
    rcases h i with h | h | h | h | h <;> omega
  · intro h i
    have := h i
    omega

/-- The largest absolute value of x*w for w in -2..2, halved: |x|. -/
def wt (x : ℤ) : ℤ := if x = 0 then 0 else if x = 1 ∨ x = -1 then 1 else 2

/-- 1 when x is odd (x = 1 or x = -1), else 0. -/
def od (x : ℤ) : ℤ := if x = 1 ∨ x = -1 then 1 else 0

theorem wt_vals : wt (-2) = 2 ∧ wt (-1) = 1 ∧ wt 0 = 0 ∧ wt 1 = 1 ∧ wt 2 = 2 := by decide

theorem od_vals : od (-2) = 0 ∧ od (-1) = 1 ∧ od 0 = 0 ∧ od 1 = 1 ∧ od 2 = 0 := by decide

theorem od_nonneg (x : ℤ) : 0 ≤ od x := by
  unfold od
  split_ifs <;> omega

theorem od_le_wt (x : ℤ) : od x ≤ wt x := by
  unfold od wt
  split_ifs <;> omega

theorem step_fwd (x w S P t : ℤ) (hx : -2 ≤ x ∧ x ≤ 2) (hw : -2 ≤ w ∧ w ≤ 2) (hP : 0 ≤ P)
    (h : -(2 * S) ≤ t ∧ t ≤ 2 * S ∧ (1 ≤ P ∨ t % 2 = 0)) :
    -(2 * (wt x + S)) ≤ x * w + t ∧ x * w + t ≤ 2 * (wt x + S) ∧
      (1 ≤ od x + P ∨ (x * w + t) % 2 = 0) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := wt_vals
  obtain ⟨g1, g2, g3, g4, g5⟩ := od_vals
  have hx' : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by omega
  rcases hx' with rfl | rfl | rfl | rfl | rfl
  · rw [h1, g1]; omega
  · rw [h2, g2]; omega
  · rw [h3, g3]; omega
  · rw [h4, g4]; omega
  · rw [h5, g5]; omega

theorem step_bwd (x S P t : ℤ) (hx : -2 ≤ x ∧ x ≤ 2) (hP : 0 ≤ P) (hPS : P ≤ S)
    (h : -(2 * (wt x + S)) ≤ t ∧ t ≤ 2 * (wt x + S) ∧ (1 ≤ od x + P ∨ t % 2 = 0)) :
    ∃ w : ℤ, -2 ≤ w ∧ w ≤ 2 ∧
      (-(2 * S) ≤ t - x * w ∧ t - x * w ≤ 2 * S ∧ (1 ≤ P ∨ (t - x * w) % 2 = 0)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := wt_vals
  obtain ⟨g1, g2, g3, g4, g5⟩ := od_vals
  have hx' : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by omega
  rcases hx' with rfl | rfl | rfl | rfl | rfl
  · rw [h1, g1] at h
    by_contra hne
    simp only [not_exists] at hne
    have e0 := hne 0
    have e1 := hne 1
    have e2 := hne 2
    have e3 := hne (-1)
    have e4 := hne (-2)
    omega
  · rw [h2, g2] at h
    by_contra hne
    simp only [not_exists] at hne
    have e0 := hne 0
    have e1 := hne 1
    have e2 := hne 2
    have e3 := hne (-1)
    have e4 := hne (-2)
    omega
  · rw [h3, g3] at h
    exact ⟨0, by omega, by omega, by omega⟩
  · rw [h4, g4] at h
    by_contra hne
    simp only [not_exists] at hne
    have e0 := hne 0
    have e1 := hne 1
    have e2 := hne 2
    have e3 := hne (-1)
    have e4 := hne (-2)
    omega
  · rw [h5, g5] at h
    by_contra hne
    simp only [not_exists] at hne
    have e0 := hne 0
    have e1 := hne 1
    have e2 := hne 2
    have e3 := hne (-1)
    have e4 := hne (-2)
    omega

/-- The dot products of v with -2..2 vectors, summed over a set s of positions, are exactly the
t with |t| ≤ 2 * Sum |v i| that are even unless some v i is odd. -/
theorem reach {n : ℕ} (v : Fin n → ℤ) (hv : ∀ i, -2 ≤ v i ∧ v i ≤ 2) (s : Finset (Fin n)) :
    ∀ t : ℤ, (∃ w : Fin n → ℤ, (∀ i, -2 ≤ w i ∧ w i ≤ 2) ∧ ∑ i ∈ s, v i * w i = t) ↔
      (-(2 * ∑ i ∈ s, wt (v i)) ≤ t ∧ t ≤ 2 * ∑ i ∈ s, wt (v i) ∧
        (1 ≤ ∑ i ∈ s, od (v i) ∨ t % 2 = 0)) := by
  induction s using Finset.induction_on with
  | empty =>
    intro t
    simp only [Finset.sum_empty]
    constructor
    · rintro ⟨w, -, rfl⟩
      omega
    · intro h
      exact ⟨fun _ => 0, fun _ => ⟨by norm_num, by norm_num⟩, by omega⟩
  | insert j s hj ih =>
    intro t
    have hP : 0 ≤ ∑ i ∈ s, od (v i) := Finset.sum_nonneg (fun i _ => od_nonneg _)
    have hPS : ∑ i ∈ s, od (v i) ≤ ∑ i ∈ s, wt (v i) :=
      Finset.sum_le_sum (fun i _ => od_le_wt _)
    simp only [Finset.sum_insert hj]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have h' := (ih (∑ i ∈ s, v i * w i)).1 ⟨w, hw, rfl⟩
      exact step_fwd (v j) (w j) _ _ _ (hv j) (hw j) hP h'
    · intro h
      obtain ⟨c, hc1, hc2, hc⟩ := step_bwd (v j) _ _ t (hv j) hP hPS h
      obtain ⟨w, hw, hsum⟩ := (ih (t - v j * c)).2 hc
      refine ⟨fun i => if i = j then c else w i, ?_, ?_⟩
      · intro i
        by_cases hij : i = j
        · simp only [hij, if_true]
          exact ⟨hc1, hc2⟩
        · simp only [hij, if_false]
          exact hw i
      · have e : ∑ i ∈ s, v i * (if i = j then c else w i) = ∑ i ∈ s, v i * w i := by
          apply Finset.sum_congr rfl
          intro i hi
          have hij : i ≠ j := fun h => hj (h ▸ hi)
          simp only [hij, if_false]
        simp only [if_true]
        rw [e, hsum]
        ring

theorem reach_univ {n : ℕ} (v : Fin n → ℤ) (hv : v ∈ vectors n) :
    (∃ w ∈ vectors n, ∑ i, v i * w i = (n : ℤ)) ↔
      ((n : ℤ) ≤ 2 * ∑ i, wt (v i) ∧ (1 ≤ ∑ i, od (v i) ∨ n % 2 = 0)) := by
  have hv' := (mem_vectors v).1 hv
  have key := reach v hv' Finset.univ (n : ℤ)
  constructor
  · rintro ⟨w, hw, hsum⟩
    have := key.1 ⟨w, (mem_vectors w).1 hw, hsum⟩
    omega
  · rintro ⟨h1, h2⟩
    obtain ⟨w, hw, hsum⟩ := key.2 (by omega)
    exact ⟨w, (mem_vectors w).2 hw, hsum⟩

/-! ## Part 2: nondecreasing vectors and their thresholds -/

/-- The number of positions with value at most c. -/
def cnt {n : ℕ} (c : ℤ) (v : Fin n → ℤ) : ℕ := (Finset.univ.filter (fun i => v i ≤ c)).card

def ind (c x : ℤ) : ℤ := if x ≤ c then 1 else 0

theorem wt_ind (x : ℤ) (hx : -2 ≤ x ∧ x ≤ 2) :
    wt x = 2 - ind 1 x - ind 0 x + ind (-1) x + ind (-2) x := by
  have hx' : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by omega
  rcases hx' with rfl | rfl | rfl | rfl | rfl <;> decide

theorem od_ind (x : ℤ) (hx : -2 ≤ x ∧ x ≤ 2) :
    od x = ind 1 x - ind 0 x + ind (-1) x - ind (-2) x := by
  have hx' : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by omega
  rcases hx' with rfl | rfl | rfl | rfl | rfl <;> decide

theorem ind_sum {n : ℕ} (c : ℤ) (v : Fin n → ℤ) : ∑ i, ind c (v i) = (cnt c v : ℤ) := by
  simp only [ind, cnt, Finset.sum_boole]

theorem sum_wt {n : ℕ} (v : Fin n → ℤ) (hv : v ∈ vectors n) :
    ∑ i, wt (v i) = 2 * (n : ℤ) - cnt 1 v - cnt 0 v + cnt (-1) v + cnt (-2) v := by
  have hv' := (mem_vectors v).1 hv
  have e : ∑ i, wt (v i) =
      ∑ i, (2 - ind 1 (v i) - ind 0 (v i) + ind (-1) (v i) + ind (-2) (v i)) :=
    Finset.sum_congr rfl (fun i _ => wt_ind (v i) (hv' i))
  rw [e, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ind_sum, ind_sum, ind_sum, ind_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem sum_od {n : ℕ} (v : Fin n → ℤ) (hv : v ∈ vectors n) :
    ∑ i, od (v i) = (cnt 1 v : ℤ) - cnt 0 v + cnt (-1) v - cnt (-2) v := by
  have hv' := (mem_vectors v).1 hv
  have e : ∑ i, od (v i) =
      ∑ i, (ind 1 (v i) - ind 0 (v i) + ind (-1) (v i) - ind (-2) (v i)) :=
    Finset.sum_congr rfl (fun i _ => od_ind (v i) (hv' i))
  rw [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ind_sum, ind_sum, ind_sum, ind_sum]

theorem card_lt (n m : ℕ) (h : m ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < m)).card = m := by
  have e : (Finset.univ.filter (fun i : Fin n => i.val < m)).card = (Finset.range m).card := by
    apply Finset.card_bij (fun i _ => i.val)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.2 hi
    · intro i _ j _ hij
      exact Fin.ext hij
    · intro b hb
      have hb' := Finset.mem_range.1 hb
      exact ⟨⟨b, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hb',
        rfl⟩
  rw [e, Finset.card_range]

theorem cnt_le {n : ℕ} (c : ℤ) (v : Fin n → ℤ) : cnt c v ≤ n := by
  unfold cnt
  have h := Finset.card_le_univ (Finset.univ.filter (fun i : Fin n => v i ≤ c))
  rw [Fintype.card_fin] at h
  exact h

theorem cnt_mono {n : ℕ} (v : Fin n → ℤ) (c c' : ℤ) (h : c ≤ c') : cnt c v ≤ cnt c' v := by
  unfold cnt
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  omega

/-- In a nondecreasing vector the positions with value at most c are the first `cnt c v`. -/
theorem mono_iff {n : ℕ} (v : Fin n → ℤ) (hm : ∀ i j : Fin n, i ≤ j → v i ≤ v j) (c : ℤ)
    (i : Fin n) : v i ≤ c ↔ i.val < cnt c v := by
  unfold cnt
  have hi' := i.isLt
  constructor
  · intro hi
    have hsub : Finset.univ.filter (fun j : Fin n => j.val < i.val + 1) ⊆
        Finset.univ.filter (fun j => v j ≤ c) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact le_trans (hm j i (Fin.le_def.2 (by omega))) hi
    have hc := Finset.card_le_card hsub
    rw [card_lt n (i.val + 1) (by omega)] at hc
    omega
  · intro hi
    by_contra hcon
    have hsub : Finset.univ.filter (fun j => v j ≤ c) ⊆
        Finset.univ.filter (fun j : Fin n => j.val < i.val) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hji
      have h2 : v i ≤ v j := hm i j (Fin.le_def.2 (by omega))
      omega
    have hc := Finset.card_le_card hsub
    rw [card_lt n i.val (by omega)] at hc
    omega

/-- The nondecreasing vector with thresholds t1 ≤ t2 ≤ t3 ≤ t4. -/
def mk (n t1 t2 t3 t4 : ℕ) : Fin n → ℤ := fun i =>
  -2 + (if t1 ≤ i.val then 1 else 0) + (if t2 ≤ i.val then 1 else 0)
    + (if t3 ≤ i.val then 1 else 0) + (if t4 ≤ i.val then 1 else 0)

theorem mk_mem (n t1 t2 t3 t4 : ℕ) : mk n t1 t2 t3 t4 ∈ vectors n := by
  rw [mem_vectors]
  intro i
  simp only [mk]
  split_ifs <;> omega

theorem mk_mono (n t1 t2 t3 t4 : ℕ) (i j : Fin n) (h : i ≤ j) :
    mk n t1 t2 t3 t4 i ≤ mk n t1 t2 t3 t4 j := by
  have hij : i.val ≤ j.val := Fin.le_def.1 h
  have e1 : (if t1 ≤ i.val then (1 : ℤ) else 0) ≤ (if t1 ≤ j.val then 1 else 0) := by
    split_ifs <;> omega
  have e2 : (if t2 ≤ i.val then (1 : ℤ) else 0) ≤ (if t2 ≤ j.val then 1 else 0) := by
    split_ifs <;> omega
  have e3 : (if t3 ≤ i.val then (1 : ℤ) else 0) ≤ (if t3 ≤ j.val then 1 else 0) := by
    split_ifs <;> omega
  have e4 : (if t4 ≤ i.val then (1 : ℤ) else 0) ≤ (if t4 ≤ j.val then 1 else 0) := by
    split_ifs <;> omega
  simp only [mk]
  linarith

theorem mk_le (n t1 t2 t3 t4 : ℕ) (h : t1 ≤ t2 ∧ t2 ≤ t3 ∧ t3 ≤ t4) (i : Fin n) :
    (mk n t1 t2 t3 t4 i ≤ -2 ↔ i.val < t1) ∧ (mk n t1 t2 t3 t4 i ≤ -1 ↔ i.val < t2) ∧
    (mk n t1 t2 t3 t4 i ≤ 0 ↔ i.val < t3) ∧ (mk n t1 t2 t3 t4 i ≤ 1 ↔ i.val < t4) := by
  simp only [mk]
  split_ifs <;> omega

theorem mk_cnt (n t1 t2 t3 t4 : ℕ) (h : t1 ≤ t2 ∧ t2 ≤ t3 ∧ t3 ≤ t4) (h4 : t4 ≤ n) :
    cnt (-2) (mk n t1 t2 t3 t4) = t1 ∧ cnt (-1) (mk n t1 t2 t3 t4) = t2 ∧
    cnt 0 (mk n t1 t2 t3 t4) = t3 ∧ cnt 1 (mk n t1 t2 t3 t4) = t4 := by
  unfold cnt
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.filter_congr (fun i _ => (mk_le n t1 t2 t3 t4 h i).1)]
    exact card_lt n t1 (by omega)
  · rw [Finset.filter_congr (fun i _ => (mk_le n t1 t2 t3 t4 h i).2.1)]
    exact card_lt n t2 (by omega)
  · rw [Finset.filter_congr (fun i _ => (mk_le n t1 t2 t3 t4 h i).2.2.1)]
    exact card_lt n t3 (by omega)
  · rw [Finset.filter_congr (fun i _ => (mk_le n t1 t2 t3 t4 h i).2.2.2)]
    exact card_lt n t4 (by omega)

/-- Pairs (q, p): q entries of absolute value 2 and p of absolute value 1 can reach n. -/
def D (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
    (fun x => x.1 + x.2 ≤ n ∧ n ≤ 4 * x.1 + 2 * x.2 ∧ (1 ≤ x.2 ∨ n % 2 = 0))

def U (n : ℕ) : Finset (Σ _ : ℕ × ℕ, ℕ × ℕ) :=
  (D n).sigma (fun x => Finset.range (x.1 + 1) ×ˢ Finset.range (x.2 + 1))

def enc (n : ℕ) (v : Fin n → ℤ) : Σ _ : ℕ × ℕ, ℕ × ℕ :=
  ⟨(cnt (-2) v + (n - cnt 1 v), (cnt (-1) v - cnt (-2) v) + (cnt 1 v - cnt 0 v)),
    (cnt (-2) v, cnt (-1) v - cnt (-2) v)⟩

theorem a_eq_card (n : ℕ) : a n = (U n).card := by
  unfold a
  apply Finset.card_bij (fun v _ => enc n v)
  · intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨hvec, -, hex⟩ := hv
    have hr := (reach_univ v hvec).1 hex
    rw [sum_wt v hvec, sum_od v hvec] at hr
    have c1 := cnt_mono v (-2) (-1) (by norm_num)
    have c2 := cnt_mono v (-1) 0 (by norm_num)
    have c3 := cnt_mono v 0 1 (by norm_num)
    have c4 := cnt_le 1 v
    simp only [U, enc, D, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]
    omega
  · intro v hv v' hv' h
    rw [Finset.mem_filter] at hv hv'
    obtain ⟨hvec, hmono, -⟩ := hv
    obtain ⟨hvec', hmono', -⟩ := hv'
    simp only [enc, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
    have c1 := cnt_mono v (-2) (-1) (by norm_num)
    have c2 := cnt_mono v (-1) 0 (by norm_num)
    have c3 := cnt_mono v 0 1 (by norm_num)
    have c4 := cnt_le 1 v
    have d1 := cnt_mono v' (-2) (-1) (by norm_num)
    have d2 := cnt_mono v' (-1) 0 (by norm_num)
    have d3 := cnt_mono v' 0 1 (by norm_num)
    have d4 := cnt_le 1 v'
    funext i
    have b := (mem_vectors v).1 hvec i
    have b' := (mem_vectors v').1 hvec' i
    have m1 := mono_iff v hmono (-2) i
    have m2 := mono_iff v hmono (-1) i
    have m3 := mono_iff v hmono 0 i
    have m4 := mono_iff v hmono 1 i
    have m1' := mono_iff v' hmono' (-2) i
    have m2' := mono_iff v' hmono' (-1) i
    have m3' := mono_iff v' hmono' 0 i
    have m4' := mono_iff v' hmono' 1 i
    omega
  · rintro ⟨⟨q, p⟩, ⟨aa, bb⟩⟩ hb
    simp only [U, D, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hb
    obtain ⟨t4, ht4⟩ : ∃ t4 : ℕ, t4 + q = n + aa := ⟨n - (q - aa), by omega⟩
    obtain ⟨t3, ht3⟩ : ∃ t3 : ℕ, t3 + p = t4 + bb := ⟨t4 - (p - bb), by omega⟩
    obtain ⟨k1, k2, k3, k4⟩ := mk_cnt n aa (aa + bb) t3 t4 (by omega) (by omega)
    have hmem := mk_mem n aa (aa + bb) t3 t4
    refine ⟨mk n aa (aa + bb) t3 t4, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨hmem, mk_mono n _ _ _ _, ?_⟩
      rw [reach_univ _ hmem, sum_wt _ hmem, sum_od _ hmem, k1, k2, k3, k4]
      omega
    · have y1 : aa + (n - t4) = q := by omega
      have y3 : aa + bb - aa = bb := by omega
      have y2 : bb + (t4 - t3) = p := by omega
      show enc n (mk n aa (aa + bb) t3 t4) = _
      unfold enc
      rw [k1, k2, k3, k4, y1, y3, y2]


/-! ## Part 3: the count as a sum, and its closed form -/

theorem card_U (n : ℕ) : (U n).card = ∑ x ∈ D n, (x.1 + 1) * (x.2 + 1) := by
  unfold U
  rw [Finset.card_sigma]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.card_product, Finset.card_range, Finset.card_range]

theorem gauss (N : ℕ) : 2 * ∑ p ∈ Finset.range N, ((p : ℤ) + 1) = (N : ℤ) * (N + 1) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- The least p allowed next to q. -/
def L (n q : ℕ) : ℕ := if 4 * q < n then (n + 1 - 4 * q) / 2 else n % 2

def J (n q : ℕ) : ℤ :=
  ∑ p ∈ (Finset.range (n + 1)).filter
    (fun p => q + p ≤ n ∧ n ≤ 4 * q + 2 * p ∧ (1 ≤ p ∨ n % 2 = 0)), ((p : ℤ) + 1)

theorem J_eq (n q : ℕ) (hq : q ≤ n) :
    2 * J n q = ((n : ℤ) - q + 1) * ((n : ℤ) - q + 2) - (L n q : ℤ) * ((L n q : ℤ) + 1) := by
  have hset : (Finset.range (n + 1)).filter
      (fun p => q + p ≤ n ∧ n ≤ 4 * q + 2 * p ∧ (1 ≤ p ∨ n % 2 = 0)) =
      Finset.Ico (L n q) (n - q + 1) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, L]
    split_ifs <;> omega
  have hL : L n q ≤ n - q + 1 := by
    unfold L
    split_ifs <;> omega
  unfold J
  rw [hset, Finset.sum_Ico_eq_sub _ hL, mul_sub, gauss, gauss]
  push_cast [Nat.cast_sub hq]
  ring

theorem a_cast (n : ℕ) : (a n : ℤ) = ∑ q ∈ Finset.range (n + 1), ((q : ℤ) + 1) * J n q := by
  rw [a_eq_card, card_U]
  push_cast
  unfold D
  rw [Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro q _
  unfold J
  rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  dsimp only
  split_ifs <;> ring

def A12 (n q : ℕ) : ℤ := 12 * (((q : ℤ) + 1) * (((n : ℤ) - q + 1) * ((n : ℤ) - q + 2)))

def B12 (n q : ℕ) : ℤ := 12 * (((q : ℤ) + 1) * ((L n q : ℤ) * ((L n q : ℤ) + 1)))

theorem a24 (n : ℕ) : 24 * (a n : ℤ) =
    ∑ q ∈ Finset.range (n + 1), A12 n q - ∑ q ∈ Finset.range (n + 1), B12 n q := by
  rw [a_cast, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  have hq' : q ≤ n := by
    have := Finset.mem_range.1 hq
    omega
  have h := J_eq n q hq'
  unfold A12 B12
  linear_combination 12 * ((q : ℤ) + 1) * h

def GA (n k : ℕ) : ℤ :=
  6 * ((n : ℤ) + 2) * ((n : ℤ) + 3) * k * (k + 1)
    - 2 * (2 * (n : ℤ) + 5) * k * (k + 1) * (2 * k + 1) + 3 * (k : ℤ) ^ 2 * ((k : ℤ) + 1) ^ 2

theorem sumA (n k : ℕ) : ∑ q ∈ Finset.range k, A12 n q = GA n k := by
  induction k with
  | zero => simp [GA]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    unfold GA A12
    push_cast
    ring

def GB (E : ℤ) (k : ℕ) : ℤ :=
  6 * E * (E + 1) * k * (k + 1) - 4 * (2 * E + 1) * k * (k + 1) * (2 * k + 1)
    + 12 * (k : ℤ) ^ 2 * ((k : ℤ) + 1) ^ 2

theorem sumB1 (m c k : ℕ) :
    ∑ q ∈ Finset.range k,
      12 * (((q : ℤ) + 1) * ((2 * ((m : ℤ) - q) + c) * (2 * ((m : ℤ) - q) + c + 1))) =
      GB (2 * m + c + 2) k := by
  induction k with
  | zero => simp [GB]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    unfold GB
    push_cast
    ring

theorem sumC (k : ℕ) : ∑ q ∈ Finset.range k, 24 * ((q : ℤ) + 1) = 12 * (k : ℤ) * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sumB (n m c K e : ℕ) (hK : K ≤ n + 1)
    (h1 : ∀ q, q < K → (L n q : ℤ) = 2 * ((m : ℤ) - q) + c)
    (h2 : ∀ q, K ≤ q → q < n + 1 → (L n q : ℤ) = e) (he : e = 0 ∨ e = 1) :
    ∑ q ∈ Finset.range (n + 1), B12 n q =
      GB (2 * m + c + 2) K +
        (e : ℤ) * (12 * ((n : ℤ) + 1) * ((n : ℤ) + 2) - 12 * (K : ℤ) * ((K : ℤ) + 1)) := by
  rw [← Finset.sum_range_add_sum_Ico _ hK]
  have e1 : ∑ q ∈ Finset.range K, B12 n q = ∑ q ∈ Finset.range K,
      12 * (((q : ℤ) + 1) * ((2 * ((m : ℤ) - q) + c) * (2 * ((m : ℤ) - q) + c + 1))) := by
    apply Finset.sum_congr rfl
    intro q hq
    unfold B12
    rw [h1 q (Finset.mem_range.1 hq)]
  have e2 : ∑ q ∈ Finset.Ico K (n + 1), B12 n q =
      ∑ q ∈ Finset.Ico K (n + 1), (e : ℤ) * (24 * ((q : ℤ) + 1)) := by
    apply Finset.sum_congr rfl
    intro q hq
    have hq' := Finset.mem_Ico.1 hq
    unfold B12
    rw [h2 q hq'.1 hq'.2]
    rcases he with rfl | rfl <;> push_cast <;> ring
  rw [e1, e2, sumB1, ← Finset.mul_sum, Finset.sum_Ico_eq_sub _ hK, sumC, sumC]
  push_cast
  ring

theorem cf0 (m : ℕ) : 24 * (a (4 * m) : ℤ) =
    24 + 184 * (m : ℤ) + 528 * (m : ℤ) ^ 2 + 620 * (m : ℤ) ^ 3 + 252 * (m : ℤ) ^ 4 := by
  have hB := sumB (4 * m) m 0 m 0 (by omega)
    (by intro q hq; unfold L; split_ifs <;> omega)
    (by intro q hq1 hq2; unfold L; split_ifs <;> omega) (Or.inl rfl)
  rw [a24, sumA, hB]
  unfold GA GB
  push_cast
  ring

theorem cf1 (m : ℕ) : 24 * (a (4 * m + 1) : ℤ) =
    48 + 344 * (m : ℤ) + 888 * (m : ℤ) ^ 2 + 868 * (m : ℤ) ^ 3 + 252 * (m : ℤ) ^ 4 := by
  have hB := sumB (4 * m + 1) m 1 (m + 1) 1 (by omega)
    (by intro q hq; unfold L; split_ifs <;> omega)
    (by intro q hq1 hq2; unfold L; split_ifs <;> omega) (Or.inr rfl)
  rw [a24, sumA, hB]
  unfold GA GB
  push_cast
  ring

theorem cf2 (m : ℕ) : 24 * (a (4 * m + 2) : ℤ) =
    336 + 1300 * (m : ℤ) + 1836 * (m : ℤ) ^ 2 + 1124 * (m : ℤ) ^ 3 + 252 * (m : ℤ) ^ 4 := by
  have hB := sumB (4 * m + 2) m 1 (m + 1) 0 (by omega)
    (by intro q hq; unfold L; split_ifs <;> omega)
    (by intro q hq1 hq2; unfold L; split_ifs <;> omega) (Or.inl rfl)
  rw [a24, sumA, hB]
  unfold GA GB
  push_cast
  ring

theorem cf3 (m : ℕ) : 24 * (a (4 * m + 3) : ℤ) =
    552 + 2000 * (m : ℤ) + 2568 * (m : ℤ) ^ 2 + 1372 * (m : ℤ) ^ 3 + 252 * (m : ℤ) ^ 4 := by
  have hB := sumB (4 * m + 3) m 2 (m + 1) 1 (by omega)
    (by intro q hq; unfold L; split_ifs <;> omega)
    (by intro q hq1 hq2; unfold L; split_ifs <;> omega) (Or.inr rfl)
  rw [a24, sumA, hB]
  unfold GA GB
  push_cast
  ring


/-! ## Part 4: from the closed form to the recurrence and the generating function

Everything here is about an arbitrary sequence `f` with the closed form of Part 3, so that
no tactic ever looks inside the definition of `a`. -/

/-- The closed form of Part 3: a quartic in m on each residue class n = 4m + r. -/
def Closed (f : ℕ → ℕ) : Prop :=
  (∀ m : ℕ, 24 * (f (4 * m) : ℤ) =
    24 + 184 * (m : ℤ) + 528 * (m : ℤ) ^ 2 + 620 * (m : ℤ) ^ 3 + 252 * (m : ℤ) ^ 4) ∧
  (∀ m : ℕ, 24 * (f (4 * m + 1) : ℤ) =
    48 + 344 * (m : ℤ) + 888 * (m : ℤ) ^ 2 + 868 * (m : ℤ) ^ 3 + 252 * (m : ℤ) ^ 4) ∧
  (∀ m : ℕ, 24 * (f (4 * m + 2) : ℤ) =
    336 + 1300 * (m : ℤ) + 1836 * (m : ℤ) ^ 2 + 1124 * (m : ℤ) ^ 3 + 252 * (m : ℤ) ^ 4) ∧
  (∀ m : ℕ, 24 * (f (4 * m + 3) : ℤ) =
    552 + 2000 * (m : ℤ) + 2568 * (m : ℤ) ^ 2 + 1372 * (m : ℤ) ^ 3 + 252 * (m : ℤ) ^ 4)

theorem closed_a : Closed a := by
  unfold Closed
  exact ⟨cf0, cf1, cf2, cf3⟩

/-- Controls: the entry's first 13 terms. -/
theorem vals_abs (f : ℕ → ℕ) (hf : Closed f) :
    f 1 = 2 ∧ f 2 = 14 ∧ f 3 = 23 ∧ f 4 = 67 ∧ f 5 = 100 ∧ f 6 = 202 ∧ f 7 = 281 ∧ f 8 = 479 ∧
      f 9 = 636 ∧ f 10 = 971 ∧ f 11 = 1243 ∧ f 12 = 1770 ∧ f 13 = 2205 := by
  obtain ⟨c0, c1, c2, c3⟩ := hf
  have C0 : ∀ n m : ℕ, n = 4 * m → 24 * (f n : ℤ) =
      24 + 184 * (m : ℤ) + 528 * (m : ℤ) ^ 2 + 620 * (m : ℤ) ^ 3 + 252 * (m : ℤ) ^ 4 := by
    intro n m h
    subst h
    exact c0 m
  have C1 : ∀ n m : ℕ, n = 4 * m + 1 → 24 * (f n : ℤ) =
      48 + 344 * (m : ℤ) + 888 * (m : ℤ) ^ 2 + 868 * (m : ℤ) ^ 3 + 252 * (m : ℤ) ^ 4 := by
    intro n m h
    subst h
    exact c1 m
  have C2 : ∀ n m : ℕ, n = 4 * m + 2 → 24 * (f n : ℤ) =
      336 + 1300 * (m : ℤ) + 1836 * (m : ℤ) ^ 2 + 1124 * (m : ℤ) ^ 3 + 252 * (m : ℤ) ^ 4 := by
    intro n m h
    subst h
    exact c2 m
  have C3 : ∀ n m : ℕ, n = 4 * m + 3 → 24 * (f n : ℤ) =
      552 + 2000 * (m : ℤ) + 2568 * (m : ℤ) ^ 2 + 1372 * (m : ℤ) ^ 3 + 252 * (m : ℤ) ^ 4 := by
    intro n m h
    subst h
    exact c3 m
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := C1 1 0 (by norm_num)
    norm_num at h
    omega
  · have h := C2 2 0 (by norm_num)
    norm_num at h
    omega
  · have h := C3 3 0 (by norm_num)
    norm_num at h
    omega
  · have h := C0 4 1 (by norm_num)
    norm_num at h
    omega
  · have h := C1 5 1 (by norm_num)
    norm_num at h
    omega
  · have h := C2 6 1 (by norm_num)
    norm_num at h
    omega
  · have h := C3 7 1 (by norm_num)
    norm_num at h
    omega
  · have h := C0 8 2 (by norm_num)
    norm_num at h
    omega
  · have h := C1 9 2 (by norm_num)
    norm_num at h
    omega
  · have h := C2 10 2 (by norm_num)
    norm_num at h
    omega
  · have h := C3 11 2 (by norm_num)
    norm_num at h
    omega
  · have h := C0 12 3 (by norm_num)
    norm_num at h
    omega
  · have h := C1 13 3 (by norm_num)
    norm_num at h
    omega

theorem rec_shift_abs (f : ℕ → ℕ) (hf : Closed f) (j : ℕ) : (f (j + 14) : ℤ) =
    f (j + 13) + 2 * f (j + 12) - 2 * f (j + 11) + f (j + 10) - f (j + 9) - 4 * f (j + 8)
      + 4 * f (j + 7) + f (j + 6) - f (j + 5) + 2 * f (j + 4) - 2 * f (j + 3) - f (j + 2)
      + f (j + 1) := by
  obtain ⟨c0, c1, c2, c3⟩ := hf
  have C0 : ∀ n m : ℕ, n = 4 * m → 24 * (f n : ℤ) =
      24 + 184 * (m : ℤ) + 528 * (m : ℤ) ^ 2 + 620 * (m : ℤ) ^ 3 + 252 * (m : ℤ) ^ 4 := by
    intro n m h
    subst h
    exact c0 m
  have C1 : ∀ n m : ℕ, n = 4 * m + 1 → 24 * (f n : ℤ) =
      48 + 344 * (m : ℤ) + 888 * (m : ℤ) ^ 2 + 868 * (m : ℤ) ^ 3 + 252 * (m : ℤ) ^ 4 := by
    intro n m h
    subst h
    exact c1 m
  have C2 : ∀ n m : ℕ, n = 4 * m + 2 → 24 * (f n : ℤ) =
      336 + 1300 * (m : ℤ) + 1836 * (m : ℤ) ^ 2 + 1124 * (m : ℤ) ^ 3 + 252 * (m : ℤ) ^ 4 := by
    intro n m h
    subst h
    exact c2 m
  have C3 : ∀ n m : ℕ, n = 4 * m + 3 → 24 * (f n : ℤ) =
      552 + 2000 * (m : ℤ) + 2568 * (m : ℤ) ^ 2 + 1372 * (m : ℤ) ^ 3 + 252 * (m : ℤ) ^ 4 := by
    intro n m h
    subst h
    exact c3 m
  have h4 : j = 4 * (j / 4) + 0 ∨ j = 4 * (j / 4) + 1 ∨ j = 4 * (j / 4) + 2 ∨
      j = 4 * (j / 4) + 3 := by
    omega
  generalize j / 4 = i at h4
  rcases h4 with rfl | rfl | rfl | rfl
  · have h1 := C1 (4 * i + 0 + 1) i (by ring)
    have h2 := C2 (4 * i + 0 + 2) i (by ring)
    have h3 := C3 (4 * i + 0 + 3) i (by ring)
    have h4 := C0 (4 * i + 0 + 4) (i + 1) (by ring)
    have h5 := C1 (4 * i + 0 + 5) (i + 1) (by ring)
    have h6 := C2 (4 * i + 0 + 6) (i + 1) (by ring)
    have h7 := C3 (4 * i + 0 + 7) (i + 1) (by ring)
    have h8 := C0 (4 * i + 0 + 8) (i + 2) (by ring)
    have h9 := C1 (4 * i + 0 + 9) (i + 2) (by ring)
    have h10 := C2 (4 * i + 0 + 10) (i + 2) (by ring)
    have h11 := C3 (4 * i + 0 + 11) (i + 2) (by ring)
    have h12 := C0 (4 * i + 0 + 12) (i + 3) (by ring)
    have h13 := C1 (4 * i + 0 + 13) (i + 3) (by ring)
    have h14 := C2 (4 * i + 0 + 14) (i + 3) (by ring)
    push_cast at h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    have key : 24 * (f (4 * i + 0 + 14) : ℤ) = 24 * (
        (f (4 * i + 0 + 13) : ℤ) + 2 * (f (4 * i + 0 + 12) : ℤ) - 2 * (f (4 * i + 0 + 11) : ℤ)
          + (f (4 * i + 0 + 10) : ℤ) - (f (4 * i + 0 + 9) : ℤ) - 4 * (f (4 * i + 0 + 8) : ℤ)
          + 4 * (f (4 * i + 0 + 7) : ℤ) + (f (4 * i + 0 + 6) : ℤ) - (f (4 * i + 0 + 5) : ℤ)
          + 2 * (f (4 * i + 0 + 4) : ℤ) - 2 * (f (4 * i + 0 + 3) : ℤ) - (f (4 * i + 0 + 2) : ℤ)
          + (f (4 * i + 0 + 1) : ℤ)) := by
      linear_combination h14 - h13 - 2 * h12 + 2 * h11 - h10 + h9 + 4 * h8 - 4 * h7 - h6 + h5
        - 2 * h4 + 2 * h3 + h2 - h1
    exact mul_left_cancel₀ (by norm_num) key
  · have h1 := C2 (4 * i + 1 + 1) i (by ring)
    have h2 := C3 (4 * i + 1 + 2) i (by ring)
    have h3 := C0 (4 * i + 1 + 3) (i + 1) (by ring)
    have h4 := C1 (4 * i + 1 + 4) (i + 1) (by ring)
    have h5 := C2 (4 * i + 1 + 5) (i + 1) (by ring)
    have h6 := C3 (4 * i + 1 + 6) (i + 1) (by ring)
    have h7 := C0 (4 * i + 1 + 7) (i + 2) (by ring)
    have h8 := C1 (4 * i + 1 + 8) (i + 2) (by ring)
    have h9 := C2 (4 * i + 1 + 9) (i + 2) (by ring)
    have h10 := C3 (4 * i + 1 + 10) (i + 2) (by ring)
    have h11 := C0 (4 * i + 1 + 11) (i + 3) (by ring)
    have h12 := C1 (4 * i + 1 + 12) (i + 3) (by ring)
    have h13 := C2 (4 * i + 1 + 13) (i + 3) (by ring)
    have h14 := C3 (4 * i + 1 + 14) (i + 3) (by ring)
    push_cast at h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    have key : 24 * (f (4 * i + 1 + 14) : ℤ) = 24 * (
        (f (4 * i + 1 + 13) : ℤ) + 2 * (f (4 * i + 1 + 12) : ℤ) - 2 * (f (4 * i + 1 + 11) : ℤ)
          + (f (4 * i + 1 + 10) : ℤ) - (f (4 * i + 1 + 9) : ℤ) - 4 * (f (4 * i + 1 + 8) : ℤ)
          + 4 * (f (4 * i + 1 + 7) : ℤ) + (f (4 * i + 1 + 6) : ℤ) - (f (4 * i + 1 + 5) : ℤ)
          + 2 * (f (4 * i + 1 + 4) : ℤ) - 2 * (f (4 * i + 1 + 3) : ℤ) - (f (4 * i + 1 + 2) : ℤ)
          + (f (4 * i + 1 + 1) : ℤ)) := by
      linear_combination h14 - h13 - 2 * h12 + 2 * h11 - h10 + h9 + 4 * h8 - 4 * h7 - h6 + h5
        - 2 * h4 + 2 * h3 + h2 - h1
    exact mul_left_cancel₀ (by norm_num) key
  · have h1 := C3 (4 * i + 2 + 1) i (by ring)
    have h2 := C0 (4 * i + 2 + 2) (i + 1) (by ring)
    have h3 := C1 (4 * i + 2 + 3) (i + 1) (by ring)
    have h4 := C2 (4 * i + 2 + 4) (i + 1) (by ring)
    have h5 := C3 (4 * i + 2 + 5) (i + 1) (by ring)
    have h6 := C0 (4 * i + 2 + 6) (i + 2) (by ring)
    have h7 := C1 (4 * i + 2 + 7) (i + 2) (by ring)
    have h8 := C2 (4 * i + 2 + 8) (i + 2) (by ring)
    have h9 := C3 (4 * i + 2 + 9) (i + 2) (by ring)
    have h10 := C0 (4 * i + 2 + 10) (i + 3) (by ring)
    have h11 := C1 (4 * i + 2 + 11) (i + 3) (by ring)
    have h12 := C2 (4 * i + 2 + 12) (i + 3) (by ring)
    have h13 := C3 (4 * i + 2 + 13) (i + 3) (by ring)
    have h14 := C0 (4 * i + 2 + 14) (i + 4) (by ring)
    push_cast at h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    have key : 24 * (f (4 * i + 2 + 14) : ℤ) = 24 * (
        (f (4 * i + 2 + 13) : ℤ) + 2 * (f (4 * i + 2 + 12) : ℤ) - 2 * (f (4 * i + 2 + 11) : ℤ)
          + (f (4 * i + 2 + 10) : ℤ) - (f (4 * i + 2 + 9) : ℤ) - 4 * (f (4 * i + 2 + 8) : ℤ)
          + 4 * (f (4 * i + 2 + 7) : ℤ) + (f (4 * i + 2 + 6) : ℤ) - (f (4 * i + 2 + 5) : ℤ)
          + 2 * (f (4 * i + 2 + 4) : ℤ) - 2 * (f (4 * i + 2 + 3) : ℤ) - (f (4 * i + 2 + 2) : ℤ)
          + (f (4 * i + 2 + 1) : ℤ)) := by
      linear_combination h14 - h13 - 2 * h12 + 2 * h11 - h10 + h9 + 4 * h8 - 4 * h7 - h6 + h5
        - 2 * h4 + 2 * h3 + h2 - h1
    exact mul_left_cancel₀ (by norm_num) key
  · have h1 := C0 (4 * i + 3 + 1) (i + 1) (by ring)
    have h2 := C1 (4 * i + 3 + 2) (i + 1) (by ring)
    have h3 := C2 (4 * i + 3 + 3) (i + 1) (by ring)
    have h4 := C3 (4 * i + 3 + 4) (i + 1) (by ring)
    have h5 := C0 (4 * i + 3 + 5) (i + 2) (by ring)
    have h6 := C1 (4 * i + 3 + 6) (i + 2) (by ring)
    have h7 := C2 (4 * i + 3 + 7) (i + 2) (by ring)
    have h8 := C3 (4 * i + 3 + 8) (i + 2) (by ring)
    have h9 := C0 (4 * i + 3 + 9) (i + 3) (by ring)
    have h10 := C1 (4 * i + 3 + 10) (i + 3) (by ring)
    have h11 := C2 (4 * i + 3 + 11) (i + 3) (by ring)
    have h12 := C3 (4 * i + 3 + 12) (i + 3) (by ring)
    have h13 := C0 (4 * i + 3 + 13) (i + 4) (by ring)
    have h14 := C1 (4 * i + 3 + 14) (i + 4) (by ring)
    push_cast at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    have key : 24 * (f (4 * i + 3 + 14) : ℤ) = 24 * (
        (f (4 * i + 3 + 13) : ℤ) + 2 * (f (4 * i + 3 + 12) : ℤ) - 2 * (f (4 * i + 3 + 11) : ℤ)
          + (f (4 * i + 3 + 10) : ℤ) - (f (4 * i + 3 + 9) : ℤ) - 4 * (f (4 * i + 3 + 8) : ℤ)
          + 4 * (f (4 * i + 3 + 7) : ℤ) + (f (4 * i + 3 + 6) : ℤ) - (f (4 * i + 3 + 5) : ℤ)
          + 2 * (f (4 * i + 3 + 4) : ℤ) - 2 * (f (4 * i + 3 + 3) : ℤ) - (f (4 * i + 3 + 2) : ℤ)
          + (f (4 * i + 3 + 1) : ℤ)) := by
      linear_combination h14 - h13 - 2 * h12 + 2 * h11 - h10 + h9 + 4 * h8 - 4 * h7 - h6 + h5
        - 2 * h4 + 2 * h3 + h2 - h1
    exact mul_left_cancel₀ (by norm_num) key

theorem recZ_abs (f : ℕ → ℕ) (hf : Closed f) :
    ∀ n : ℕ, 13 < n → (f n : ℤ) = f (n - 1) + 2 * f (n - 2) - 2 * f (n - 3) + f (n - 4)
      - f (n - 5) - 4 * f (n - 6) + 4 * f (n - 7) + f (n - 8) - f (n - 9) + 2 * f (n - 10)
      - 2 * f (n - 11) - f (n - 12) + f (n - 13) := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 14 := ⟨n - 14, by omega⟩
  have e1 : ∀ t : ℕ, t + 14 - 1 = t + 13 := fun t => by omega
  have e2 : ∀ t : ℕ, t + 14 - 2 = t + 12 := fun t => by omega
  have e3 : ∀ t : ℕ, t + 14 - 3 = t + 11 := fun t => by omega
  have e4 : ∀ t : ℕ, t + 14 - 4 = t + 10 := fun t => by omega
  have e5 : ∀ t : ℕ, t + 14 - 5 = t + 9 := fun t => by omega
  have e6 : ∀ t : ℕ, t + 14 - 6 = t + 8 := fun t => by omega
  have e7 : ∀ t : ℕ, t + 14 - 7 = t + 7 := fun t => by omega
  have e8 : ∀ t : ℕ, t + 14 - 8 = t + 6 := fun t => by omega
  have e9 : ∀ t : ℕ, t + 14 - 9 = t + 5 := fun t => by omega
  have e10 : ∀ t : ℕ, t + 14 - 10 = t + 4 := fun t => by omega
  have e11 : ∀ t : ℕ, t + 14 - 11 = t + 3 := fun t => by omega
  have e12 : ∀ t : ℕ, t + 14 - 12 = t + 2 := fun t => by omega
  have e13 : ∀ t : ℕ, t + 14 - 13 = t + 1 := fun t => by omega
  rw [e1 j, e2 j, e3 j, e4 j, e5 j, e6 j, e7 j, e8 j, e9 j, e10 j, e11 j, e12 j, e13 j]
  exact rec_shift_abs f hf j

open PowerSeries in
theorem gf_of_rec (b : ℕ → ℚ)
    (h0 : b 0 = 0) (h1 : b 1 = 2) (h2 : b 2 = 14) (h3 : b 3 = 23) (h4 : b 4 = 67) (h5 : b 5 = 100)
      (h6 : b 6 = 202) (h7 : b 7 = 281) (h8 : b 8 = 479) (h9 : b 9 = 636) (h10 : b 10 = 971)
      (h11 : b 11 = 1243) (h12 : b 12 = 1770) (h13 : b 13 = 2205)
    (hrec : ∀ j : ℕ, b (j + 14) =
      b (j + 13) + 2 * b (j + 12) - 2 * b (j + 11) + b (j + 10) - b (j + 9) - 4 * b (j + 8)
        + 4 * b (j + 7) + b (j + 6) - b (j + 5) + 2 * b (j + 4) - 2 * b (j + 3) - b (j + 2)
        + b (j + 1)) :
    PowerSeries.mk b * ((1 - X) ^ 5 * (1 + X) ^ 4 * (1 + X ^ 2) ^ 2) =
      X * (2 + 12 * X + 5 * X ^ 2 + 20 * X ^ 3 + 13 * X ^ 4 + 2 * X ^ 5 + 12 * X ^ 6 - 2 * X ^ 7
        + X ^ 9 - 2 * X ^ 10 - X ^ 11 + X ^ 12) := by
  have hD : ((1 - X) ^ 5 * (1 + X) ^ 4 * (1 + X ^ 2) ^ 2 : PowerSeries ℚ) =
      1 - X - 2 * X ^ 2 + 2 * X ^ 3 - X ^ 4 + X ^ 5 + 4 * X ^ 6 - 4 * X ^ 7 - X ^ 8 + X ^ 9
        - 2 * X ^ 10 + 2 * X ^ 11 + X ^ 12 - X ^ 13 := by
    ring
  rw [hD]
  ext k
  have e1 : ∀ A : PowerSeries ℚ,
      A * (1 - X - 2 * X ^ 2 + 2 * X ^ 3 - X ^ 4 + X ^ 5 + 4 * X ^ 6 - 4 * X ^ 7 - X ^ 8 + X ^ 9
        - 2 * X ^ 10 + 2 * X ^ 11 + X ^ 12 - X ^ 13) =
      A - A * X ^ 1 - C (2 : ℚ) * (A * X ^ 2) + C (2 : ℚ) * (A * X ^ 3) - A * X ^ 4 + A * X ^ 5
        + C (4 : ℚ) * (A * X ^ 6) - C (4 : ℚ) * (A * X ^ 7) - A * X ^ 8 + A * X ^ 9
        - C (2 : ℚ) * (A * X ^ 10) + C (2 : ℚ) * (A * X ^ 11) + A * X ^ 12 - A * X ^ 13 := by
    intro A
    simp only [map_ofNat]
    ring
  have e2 : (X * (2 + 12 * X + 5 * X ^ 2 + 20 * X ^ 3 + 13 * X ^ 4 + 2 * X ^ 5 + 12 * X ^ 6
        - 2 * X ^ 7 + X ^ 9 - 2 * X ^ 10 - X ^ 11 + X ^ 12) : PowerSeries ℚ) =
      C (2 : ℚ) * X ^ 1 + C (12 : ℚ) * X ^ 2 + C (5 : ℚ) * X ^ 3 + C (20 : ℚ) * X ^ 4
        + C (13 : ℚ) * X ^ 5 + C (2 : ℚ) * X ^ 6 + C (12 : ℚ) * X ^ 7 - C (2 : ℚ) * X ^ 8
        + C (1 : ℚ) * X ^ 10 - C (2 : ℚ) * X ^ 11 - C (1 : ℚ) * X ^ 12 + C (1 : ℚ) * X ^ 13 := by
    simp only [map_ofNat, map_one]
    ring
  rw [e1, e2]
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_C_mul, coeff_C, coeff_mk]
  rcases (show k ≤ 13 ∨ 14 ≤ k by omega) with hk | hk
  · interval_cases k <;>
      simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13] <;>
      norm_num
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 14 := ⟨k - 14, by omega⟩
    have hq := hrec j
    simp (disch := omega) [Nat.add_sub_assoc]
    linarith [hq]

open PowerSeries in
theorem gf_abs (f : ℕ → ℕ) (hf : Closed f) :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (f n : ℚ)) *
        ((1 - X) ^ 5 * (1 + X) ^ 4 * (1 + X ^ 2) ^ 2) =
      X * (2 + 12 * X + 5 * X ^ 2 + 20 * X ^ 3 + 13 * X ^ 4 + 2 * X ^ 5 + 12 * X ^ 6 - 2 * X ^ 7
        + X ^ 9 - 2 * X ^ 10 - X ^ 11 + X ^ 12) := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13⟩ := vals_abs f hf
  have hb : ∀ m : ℕ, m ≠ 0 → (if m = 0 then (0 : ℚ) else (f m : ℚ)) = f m :=
    fun m hm => if_neg hm
  refine gf_of_rec (fun n => if n = 0 then (0 : ℚ) else (f n : ℚ)) (if_pos rfl)
    ((hb 1 (by norm_num)).trans (by exact_mod_cast v1))
    ((hb 2 (by norm_num)).trans (by exact_mod_cast v2))
    ((hb 3 (by norm_num)).trans (by exact_mod_cast v3))
    ((hb 4 (by norm_num)).trans (by exact_mod_cast v4))
    ((hb 5 (by norm_num)).trans (by exact_mod_cast v5))
    ((hb 6 (by norm_num)).trans (by exact_mod_cast v6))
    ((hb 7 (by norm_num)).trans (by exact_mod_cast v7))
    ((hb 8 (by norm_num)).trans (by exact_mod_cast v8))
    ((hb 9 (by norm_num)).trans (by exact_mod_cast v9))
    ((hb 10 (by norm_num)).trans (by exact_mod_cast v10))
    ((hb 11 (by norm_num)).trans (by exact_mod_cast v11))
    ((hb 12 (by norm_num)).trans (by exact_mod_cast v12))
    ((hb 13 (by norm_num)).trans (by exact_mod_cast v13))
    ?_
  intro j
  have hq : (f (j + 14) : ℚ) =
      f (j + 13) + 2 * f (j + 12) - 2 * f (j + 11) + f (j + 10) - f (j + 9) - 4 * f (j + 8)
        + 4 * f (j + 7) + f (j + 6) - f (j + 5) + 2 * f (j + 4) - 2 * f (j + 3) - f (j + 2)
        + f (j + 1) := by
    exact_mod_cast rec_shift_abs f hf j
  have e1 := hb (j + 1) (by omega)
  have e2 := hb (j + 2) (by omega)
  have e3 := hb (j + 3) (by omega)
  have e4 := hb (j + 4) (by omega)
  have e5 := hb (j + 5) (by omega)
  have e6 := hb (j + 6) (by omega)
  have e7 := hb (j + 7) (by omega)
  have e8 := hb (j + 8) (by omega)
  have e9 := hb (j + 9) (by omega)
  have e10 := hb (j + 10) (by omega)
  have e11 := hb (j + 11) (by omega)
  have e12 := hb (j + 12) (by omega)
  have e13 := hb (j + 13) (by omega)
  have e14 := hb (j + 14) (by omega)
  simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]
  linarith [hq]

/-- Controls: the entry's first terms a(1..13), from the definition of `a`. -/
theorem controls :
    a 1 = 2 ∧ a 2 = 14 ∧ a 3 = 23 ∧ a 4 = 67 ∧ a 5 = 100 ∧ a 6 = 202 ∧ a 7 = 281 ∧ a 8 = 479 ∧
      a 9 = 636 ∧ a 10 = 971 ∧ a 11 = 1243 ∧ a 12 = 1770 ∧ a 13 = 2205 :=
  vals_abs a closed_a

end OMA.A226334Proof

open OMA.S_oeis_a226334 OMA.A226334Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a226334.main :=
  ⟨recZ_abs a closed_a, gf_abs a closed_a⟩
