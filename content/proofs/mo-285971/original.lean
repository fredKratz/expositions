import OMAStatements.S_mo_285971
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic

-- Source question: https://mathoverflow.net/questions/285971/

open OMA.S_mo_285971

private noncomputable def weight (v : Fin 2 → ℕ) : ℝ :=
  Real.sqrt 2 * (v 0 : ℝ) - (v 1 : ℝ)

private theorem sqrt_bounds : (1 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hp := Real.sqrt_nonneg 2
  constructor <;> nlinarith

private theorem weight_zero : weight 0 = 0 := by simp [weight]

private theorem weight_add (u v : Fin 2 → ℕ) : weight (u + v) = weight u + weight v := by
  simp only [weight, Pi.add_apply, Nat.cast_add]
  ring

private theorem weight_nsmul (n : ℕ) (v : Fin 2 → ℕ) :
    weight (n • v) = (n : ℝ) * weight v := by
  simp [weight, Pi.smul_apply, Nat.cast_mul]
  ring

private def band (v : Fin 2 → ℕ) : Prop := 1 ≤ weight v ∧ weight v ≤ Real.sqrt 2

private theorem weight_lengths (l : List (Fin 2 → ℕ)) (hl : ∀ v ∈ l, band v) :
    (l.length : ℝ) ≤ weight l.sum ∧ weight l.sum ≤ Real.sqrt 2 * (l.length : ℝ) := by
  induction l with
  | nil => simp [weight_zero]
  | cons a l ih =>
    have ha := hl a (List.mem_cons_self ..)
    have htail := ih (fun v hv => hl v (List.mem_cons_of_mem _ hv))
    simp only [List.length_cons, Nat.cast_succ, List.sum_cons, weight_add]
    exact ⟨by linarith [ha.1, htail.1], by linarith [ha.2, htail.2]⟩

private def exampleMonoid : AddSubmonoid (Fin 2 → ℕ) where
  carrier := {v | ∃ l : List (Fin 2 → ℕ), (∀ a ∈ l, band a) ∧ l.sum = v}
  zero_mem' := ⟨[], by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨l, hl, rfl⟩ ⟨m, hm, rfl⟩
    refine ⟨l ++ m, fun v hv => ?_, by simp⟩
    rcases List.mem_append.mp hv with hv | hv
    · exact hl v hv
    · exact hm v hv

private theorem band_mem {v : Fin 2 → ℕ} (hv : band v) : v ∈ exampleMonoid :=
  ⟨[v], by simpa, by simp⟩

private theorem weight_pos {v : Fin 2 → ℕ} (hv : v ∈ exampleMonoid) (hn : v ≠ 0) :
    1 ≤ weight v := by
  rcases hv with ⟨l, hl, rfl⟩
  have hlength := (weight_lengths l hl).1
  cases l with
  | nil => simp at hn
  | cons a l =>
    simp only [List.length_cons, Nat.cast_succ] at hlength
    linarith [show (0 : ℝ) ≤ l.length by positivity]

private theorem atom_iff_band (v : Fin 2 → ℕ) : Atom exampleMonoid v ↔ band v := by
  constructor
  · rintro ⟨⟨l, hl, rfl⟩, hn, ha⟩
    cases l with
    | nil => simp at hn
    | cons a l =>
      have hb := hl a (List.mem_cons_self ..)
      cases l with
      | nil => simpa using hb
      | cons b l =>
        have ht : ∀ t ∈ b :: l, band t := fun t ht => hl t (List.mem_cons_of_mem _ ht)
        have hmem : (b :: l).sum ∈ exampleMonoid := ⟨b :: l, ht, rfl⟩
        have hh := ha a (b :: l).sum (band_mem hb) hmem (by simp)
        rcases hh with hh | hh
        · have hh' := hb.1
          rw [hh, weight_zero] at hh'
          norm_num at hh'
        · have htail := (weight_lengths (b :: l) ht).1
          rw [hh, weight_zero] at htail
          simp at htail
          linarith [show (0 : ℝ) ≤ l.length by positivity]
  · intro hb
    refine ⟨band_mem hb, ?_, ?_⟩
    · intro hz
      have hw := hb.1
      rw [hz, weight_zero] at hw
      norm_num at hw
    · intro a b ha hc hab
      by_contra! h
      have hwa := weight_pos ha h.1
      have hwb := weight_pos hc h.2
      have hw := hb.2
      rw [← hab, weight_add] at hw
      linarith [sqrt_bounds.2]

private theorem example_simple : Simple exampleMonoid := by
  intro v hv hn
  have hweight := weight_pos hv hn
  refine ⟨0, ?_, 1, by decide, band_mem ?_⟩
  · by_contra! h
    have hz : v 0 = 0 := by omega
    rw [weight, hz, Nat.cast_zero, mul_zero, zero_sub] at hweight
    linarith [show (0 : ℝ) ≤ v 1 by positivity]
  · simp [band, weight, sqrt_bounds.1.le]


-- Multiplication by 3 - 2√2 gives positive weights approaching zero.
private def pellVector : ℕ → Fin 2 → ℕ
  | 0 => fun _ => 1
  | n + 1 => fun i => if i = 0 then 3 * pellVector n 0 + 2 * pellVector n 1
    else 4 * pellVector n 0 + 3 * pellVector n 1

private theorem pell_weight (n : ℕ) :
    weight (pellVector n) = (Real.sqrt 2 - 1) * (3 - 2 * Real.sqrt 2) ^ n := by
  induction n with
  | zero => simp [pellVector, weight]
  | succ n ih =>
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have step : weight (pellVector (n + 1)) = (3 - 2 * Real.sqrt 2) * weight (pellVector n) := by
      simp [weight, pellVector, Nat.cast_add, Nat.cast_mul]
      linear_combination (2 * (pellVector n 0 : ℝ)) * hs
    rw [step, ih, pow_succ]
    ring

private theorem weight_arbitrarily_small {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Fin 2 → ℕ, 0 < weight v ∧ weight v < ε := by
  have hs : Real.sqrt 2 < (3 : ℝ) / 2 := by
    apply (Real.sqrt_lt' (by norm_num)).2
    norm_num
  have hbase : 0 < 3 - 2 * Real.sqrt 2 := by linarith
  have hbase' : 3 - 2 * Real.sqrt 2 < 1 := by linarith [sqrt_bounds.1]
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hbase'
  refine ⟨pellVector n, ?_, ?_⟩
  · rw [pell_weight]
    exact mul_pos (sub_pos.mpr sqrt_bounds.1) (pow_pos hbase _)
  · rw [pell_weight]
    refine lt_of_le_of_lt ?_ hn
    exact mul_le_of_le_one_left (pow_nonneg hbase.le _) (by linarith [sqrt_bounds.2])


private theorem ratios_upper : Real.sqrt 2 ∈ upperBounds (ratios exampleMonoid) := by
  intro r hr
  rcases hr with h | ⟨a, b, _, hb, ha, hb', hab, h⟩
  · simpa only [h] using sqrt_bounds.1.le
  · have hA := (weight_lengths a (fun x hx => (atom_iff_band x).mp (ha x hx))).1
    have hB := (weight_lengths b (fun x hx => (atom_iff_band x).mp (hb' x hx))).2
    rw [h, div_le_iff₀ (Nat.cast_pos.mpr hb)]
    rw [hab] at hA
    exact hA.trans (by simpa only [mul_comm] using hB)

-- Two multiples of the same vector have weights near the ends of the band.
private theorem ratios_close (c : ℝ) (hc : c < Real.sqrt 2) :
    ∃ r ∈ ratios exampleMonoid, c < r := by
  by_cases h : c < 1
  · exact ⟨1, Or.inl rfl, h⟩
  have hc0 : 0 ≤ c := by linarith
  let ε := min ((Real.sqrt 2 - 1) / 2) ((Real.sqrt 2 - c) / 3)
  have hε : 0 < ε := lt_min (by linarith [sqrt_bounds.1]) (by linarith)
  obtain ⟨v, hv0, hv⟩ := weight_arbitrarily_small hε
  let δ := weight v
  have hδ : 0 < δ := hv0
  have hδ1 : δ < (Real.sqrt 2 - 1) / 2 := hv.trans_le (min_le_left _ _)
  have hδ2 : δ < (Real.sqrt 2 - c) / 3 := hv.trans_le (min_le_right _ _)
  let m := ⌈(1 : ℝ) / δ⌉₊
  let n := ⌊Real.sqrt 2 / δ⌋₊
  have hmlo : 1 ≤ (m : ℝ) * δ :=
    (div_le_iff₀ hδ).mp (Nat.le_ceil (1 / δ))
  have hmhi : (m : ℝ) * δ < 1 + δ := by
    have hh := Nat.ceil_lt_add_one (div_nonneg (show 0 ≤ (1 : ℝ) by norm_num) hδ.le)
    calc
      _ < (1 / δ + 1) * δ := mul_lt_mul_of_pos_right hh hδ
      _ = _ := by field_simp
  have hnlo : Real.sqrt 2 - δ < (n : ℝ) * δ := by
    have hh := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (Real.sqrt 2 / δ))
    linarith
  have hnhi : (n : ℝ) * δ ≤ Real.sqrt 2 :=
    (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg (Real.sqrt_nonneg _) hδ.le))
  have hm : band (m • v) := by
    unfold band
    rw [weight_nsmul]
    exact ⟨hmlo, by linarith⟩
  have hn : band (n • v) := by
    unfold band
    rw [weight_nsmul]
    exact ⟨by linarith [sqrt_bounds.1], hnhi⟩
  have hmpos : 0 < m := by
    by_contra! h
    have heq : m = 0 := by omega
    norm_num [heq] at hmlo
  have hnpos : 0 < n := by
    by_contra! h
    have heq : n = 0 := by omega
    have hlo := hn.1
    rw [weight_nsmul] at hlo
    norm_num [heq] at hlo
  refine ⟨(n : ℝ) / (m : ℝ), Or.inr
    ⟨List.replicate n (m • v), List.replicate m (n • v), ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa using hnpos
  · simpa using hmpos
  · intro x hx
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hx
    exact (atom_iff_band _).mpr hm
  · intro x hx
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hx
    exact (atom_iff_band _).mpr hn
  · simp only [List.sum_replicate, ← mul_nsmul, mul_comm]
  · simp only [List.length_replicate]
  · rw [lt_div_iff₀ (Nat.cast_pos.mpr hmpos)]
    apply lt_of_mul_lt_mul_right _ hδ.le
    rw [mul_assoc]
    calc
      c * ((m : ℝ) * δ) ≤ c * (1 + δ) := mul_le_mul_of_nonneg_left hmhi.le hc0
      _ < Real.sqrt 2 - δ := by
        nlinarith [mul_pos (sub_pos.mpr (hc.trans sqrt_bounds.2)) hδ]
      _ < (n : ℝ) * δ := hnlo

private theorem example_lub : IsLUB (ratios exampleMonoid) (Real.sqrt 2) := by
  refine ⟨ratios_upper, ?_⟩
  intro c hc
  by_contra! h
  obtain ⟨r, hr, hcr⟩ := ratios_close c h
  exact (not_lt_of_ge (hc hr)) hcr

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_285971.main) := by
  intro h
  rcases h 2 exampleMonoid example_simple with h | ⟨q, hq⟩
  · exact h example_lub.bddAbove
  · exact irrational_sqrt_two ⟨q, hq.unique example_lub⟩
