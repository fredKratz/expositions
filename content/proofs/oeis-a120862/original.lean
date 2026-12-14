import OMAStatements.S_oeis_a120862
import Mathlib

namespace A120862

open OMA.S_oeis_a120862

/-- Largest integer below `sqrt 13 * n` with the parity of `n`. -/
def s (n : ℕ) : ℕ :=
  if (Nat.sqrt (13 * n * n) + n) % 2 = 0 then Nat.sqrt (13 * n * n)
  else Nat.sqrt (13 * n * n) - 1

def f (n : ℕ) : ℕ := (11 * n + 3 * s n) / 2

lemma not_sq {n r : ℕ} (hn : 0 < n) : r * r ≠ 13 * n * n := by
  intro h
  have hn' : n ≠ 0 := by omega
  have hr : r ≠ 0 := by
    rintro rfl
    have : 0 < 13 * n * n := by positivity
    omega
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have h1 : padicValNat 13 (r * r) = padicValNat 13 (13 * n * n) := by rw [h]
  rw [padicValNat.mul hr hr, padicValNat.mul (by positivity) hn',
    padicValNat.mul (by norm_num) hn', padicValNat_self] at h1
  omega

lemma s_spec {n : ℕ} (hn : 0 < n) :
    (s n + n) % 2 = 0 ∧ s n * s n < 13 * n * n ∧ 13 * n * n < (s n + 2) * (s n + 2) := by
  have h1 := Nat.sqrt_le (13 * n * n)
  have h2 := Nat.lt_succ_sqrt (13 * n * n)
  have h3 := not_sq (r := Nat.sqrt (13 * n * n)) hn
  have hN : 0 < 13 * n * n := by positivity
  unfold s
  generalize Nat.sqrt (13 * n * n) = r at *
  generalize 13 * n * n = N at *
  have h4 : r * r < N := lt_of_le_of_ne h1 h3
  split_ifs with h
  · refine ⟨h, h4, ?_⟩
    simp only [Nat.succ_eq_add_one] at h2
    nlinarith
  · rcases r with _ | t
    · simp at h2
      omega
    · simp only [Nat.succ_eq_add_one] at h2
      refine ⟨by omega, ?_, ?_⟩
      · simp only [Nat.add_sub_cancel]
        nlinarith
      · simp only [Nat.add_sub_cancel]
        exact h2

lemma s_unique {n t : ℕ} (hn : 0 < n) (hp : (t + n) % 2 = 0) (h1 : t * t < 13 * n * n)
    (h2 : 13 * n * n < (t + 2) * (t + 2)) : s n = t := by
  obtain ⟨p, a, b⟩ := s_spec hn
  rcases lt_trichotomy (s n) t with h | h | h
  · have h3 : s n + 2 ≤ t := by omega
    have := Nat.mul_le_mul h3 h3
    omega
  · exact h
  · have h3 : t + 2 ≤ s n := by omega
    have := Nat.mul_le_mul h3 h3
    omega

lemma two_f {n : ℕ} (hn : 0 < n) : 2 * f n = 11 * n + 3 * s n := by
  have := (s_spec hn).1
  unfold f
  omega

/-- The quantity `(13 n^2 - s^2)/4` is a positive integer at most `s`. -/
lemma jlem {n : ℕ} (hn : 0 < n) :
    ∃ j : ℤ, 13 * (n : ℤ) ^ 2 - (s n : ℤ) ^ 2 = 4 * j ∧ 0 < j ∧ j ≤ (s n : ℤ) := by
  obtain ⟨hp, h1, h2⟩ := s_spec hn
  obtain ⟨k, hk⟩ : ∃ k : ℕ, s n + n = 2 * k := ⟨(s n + n) / 2, by omega⟩
  have hk' : (s n : ℤ) = 2 * k - n := by omega
  have h1' : (s n : ℤ) * s n < 13 * n * n := by exact_mod_cast h1
  have h2' : 13 * (n : ℤ) * n < (s n + 2) * (s n + 2) := by exact_mod_cast h2
  refine ⟨3 * n * n + k * n - k * k, ?_, ?_, ?_⟩
  · rw [hk']; ring
  · have : 4 * (3 * (n : ℤ) * n + k * n - k * k) = 13 * n * n - s n * s n := by rw [hk']; ring
    linarith
  · have : 4 * (3 * (n : ℤ) * n + k * n - k * k) = 13 * n * n - s n * s n := by rw [hk']; ring
    have h3 : 4 * (3 * (n : ℤ) * n + k * n - k * k) < 4 * (s n + 1) := by nlinarith
    linarith

lemma f_pos {n : ℕ} (hn : 0 < n) : n < f n := by
  have := two_f hn
  omega

lemma two_sf {n : ℕ} (hn : 0 < n) : 2 * s (f n) = 11 * s n + 39 * n := by
  obtain ⟨hp, h1, h2⟩ := s_spec hn
  have hf := two_f hn
  obtain ⟨t, ht⟩ : ∃ t : ℕ, 2 * t = 11 * s n + 39 * n := ⟨(11 * s n + 39 * n) / 2, by omega⟩
  obtain ⟨j, hj, hj0, hjs⟩ := jlem hn
  have hfz : 2 * (f n : ℤ) = 11 * n + 3 * s n := by exact_mod_cast hf
  have htz : 2 * (t : ℤ) = 11 * s n + 39 * n := by exact_mod_cast ht
  have key : 13 * (f n : ℤ) * f n - t * t = 4 * j := by
    have : 4 * (13 * (f n : ℤ) * f n - t * t) = 4 * (13 * (n : ℤ) ^ 2 - (s n : ℤ) ^ 2) := by
      linear_combination (13 * (2 * (f n : ℤ) + (11 * n + 3 * s n))) * hfz
        - (2 * (t : ℤ) + (11 * s n + 39 * n)) * htz
    linarith
  have hst : (s n : ℤ) ≤ t := by
    have : (0 : ℤ) ≤ s n := by positivity
    have : (0 : ℤ) ≤ n := by positivity
    linarith
  have e : s (f n) = t := by
    apply s_unique (by have := f_pos hn; omega) (by omega)
    · have : (t : ℤ) * t < 13 * f n * f n := by linarith
      exact_mod_cast this
    · have : 13 * (f n : ℤ) * f n < (t + 2) * (t + 2) := by nlinarith
      exact_mod_cast this
  rw [e, ht]

lemma f_zero : f 0 = 0 := by
  simp [f, s]

lemma f_f (n : ℕ) : f (f n) = 11 * f n - n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [f_zero]
  · have h1 := two_f hn
    have h2 := two_sf hn
    have h3 := two_f (lt_trans hn (f_pos hn))
    omega

lemma s_succ {n : ℕ} (hn : 0 < n) : s n + 1 ≤ s (n + 1) := by
  obtain ⟨hp, h1, h2⟩ := s_spec hn
  obtain ⟨hp', h1', h2'⟩ := s_spec (show 0 < n + 1 by omega)
  by_contra hc
  have h3 : s (n + 1) + 2 ≤ s n + 1 := by omega
  have h4 := Nat.mul_le_mul h3 h3
  have h5 : 13 * n + 6 < s n := by nlinarith
  nlinarith

lemma f_gap (n : ℕ) : f n + 2 ≤ f (n + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := two_f (show 0 < 0 + 1 by omega)
    rw [f_zero]
    omega
  · have h1 := two_f hn
    have h2 := two_f (show 0 < n + 1 by omega)
    have h3 := s_succ hn
    omega

lemma f_strictMono : StrictMono f :=
  strictMono_nat_of_lt_succ (fun n => by have := f_gap n; omega)

lemma secondTerm_eq (n : ℕ) : secondTerm n = f n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [secondTerm, f_zero]
  obtain ⟨hp, h1, h2⟩ := s_spec hn
  have h2f := two_f hn
  obtain ⟨m, hm⟩ : ∃ m : ℕ, s n + n = 2 * m := ⟨(s n + n) / 2, by omega⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.sqrt 13 * (n : ℝ) := ⟨_, rfl⟩
  have hx2 : x * x = 13 * n * n := by
    rw [hx]
    nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 13 by norm_num)]
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hs0 : (0 : ℝ) ≤ s n := by positivity
  have h1' : (s n : ℝ) * s n < 13 * n * n := by exact_mod_cast h1
  have h2' : 13 * (n : ℝ) * n < (s n + 2) * (s n + 2) := by exact_mod_cast h2
  have hsx : (s n : ℝ) < x := by
    by_contra hc
    push Not at hc
    nlinarith
  have hxs : x < s n + 2 := by
    by_contra hc
    push Not at hc
    nlinarith
  have hm' : (s n : ℝ) + n = 2 * m := by exact_mod_cast hm
  have hf' : 2 * (f n : ℝ) = 11 * n + 3 * s n := by exact_mod_cast h2f
  have e1 : (1 + Real.sqrt 13) / 2 * (n : ℝ) = (x - s n) / 2 + ((m : ℤ) : ℝ) := by
    push_cast
    rw [hx]
    linarith
  have e2 : (11 + 3 * Real.sqrt 13) / 2 * (n : ℝ) = 3 * ((x - s n) / 2) + ((f n : ℤ) : ℝ) := by
    push_cast
    rw [hx]
    linarith
  unfold secondTerm
  rw [e1, e2, Int.fract_add_intCast, Int.floor_add_intCast,
    Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  simp

lemma row_eq (a : ℕ) : ∀ h, row a h = f^[h] a ∧ row a (h + 1) = f^[h + 1] a := by
  intro h
  induction h with
  | zero => exact ⟨by simp [row], by simp [row, secondTerm_eq]⟩
  | succ h ih =>
    refine ⟨ih.2, ?_⟩
    rw [row, ih.1, ih.2, Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', f_f]

lemma row_eq' (a h : ℕ) : row a h = f^[h] a := (row_eq a h).1

lemma seed_def (g : ℕ) : seed g =
    sInf {n : ℕ | 0 < n ∧ ∀ r : ℕ, r < g → ∀ h : ℕ, f^[h] (seed r) ≠ n} := by
  have := seed.eq_1 g
  simpa only [row_eq'] using this

lemma seed_bound (g : ℕ) : ∃ B, ∀ r, r < g → seed r < B := by
  induction g with
  | zero => exact ⟨0, fun r hr => absurd hr (Nat.not_lt_zero r)⟩
  | succ g ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max B (seed g + 1), fun r hr => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with h | rfl
    · exact lt_of_lt_of_le (hB r h) (le_max_left _ _)
    · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)

lemma not_image (B : ℕ) : ∀ m, f m ≠ f B + 1 := by
  intro m hm
  rcases Nat.lt_or_ge B m with h | h
  · have h1 := f_strictMono.monotone (Nat.succ_le_of_lt h)
    have h2 := f_gap B
    simp only [Nat.succ_eq_add_one] at h1
    omega
  · have h1 := f_strictMono.monotone h
    omega

lemma f_le (n : ℕ) : n ≤ f n := f_strictMono.id_le n

lemma U_nonempty (g : ℕ) :
    {n : ℕ | 0 < n ∧ ∀ r : ℕ, r < g → ∀ h : ℕ, f^[h] (seed r) ≠ n}.Nonempty := by
  obtain ⟨B, hB⟩ := seed_bound g
  refine ⟨f B + 1, Nat.succ_pos _, fun r hr h hh => ?_⟩
  rcases h with _ | h
  · simp only [Function.iterate_zero, id_eq] at hh
    have := hB r hr
    have := f_le B
    omega
  · rw [Function.iterate_succ_apply'] at hh
    exact not_image B _ hh

lemma seed_mem (g : ℕ) : 0 < seed g ∧ ∀ r : ℕ, r < g → ∀ h : ℕ, f^[h] (seed r) ≠ seed g := by
  have := Nat.sInf_mem (U_nonempty g)
  rw [← seed_def] at this
  exact this

lemma seed_le {g n : ℕ} (hn : 0 < n) (h : ∀ r : ℕ, r < g → ∀ h : ℕ, f^[h] (seed r) ≠ n) :
    seed g ≤ n := by
  rw [seed_def]
  exact Nat.sInf_le ⟨hn, h⟩

lemma seed_strictMono : StrictMono seed := by
  apply strictMono_nat_of_lt_succ
  intro g
  obtain ⟨h0, h1⟩ := seed_mem (g + 1)
  have h2 : seed g ≤ seed (g + 1) :=
    seed_le h0 (fun r hr h => h1 r (Nat.lt_succ_of_lt hr) h)
  have h3 := h1 g (Nat.lt_succ_self g) 0
  simp only [Function.iterate_zero, id_eq] at h3
  omega

lemma iter_pos {n : ℕ} (hn : 0 < n) (h : ℕ) : 0 < f^[h] n := by
  induction h with
  | zero => simpa using hn
  | succ h ih =>
    rw [Function.iterate_succ_apply']
    exact lt_trans ih (f_pos ih)

lemma seed_not_image (g m : ℕ) : f m ≠ seed g := by
  intro hm
  obtain ⟨h0, h1⟩ := seed_mem g
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · rw [f_zero] at hm; omega
    · exact h
  have hlt : m < seed g := by rw [← hm]; exact f_pos hm0
  by_cases hc : ∀ r : ℕ, r < g → ∀ h : ℕ, f^[h] (seed r) ≠ m
  · have := seed_le hm0 hc
    omega
  · push Not at hc
    obtain ⟨r, hr, h, hh⟩ := hc
    apply h1 r hr (h + 1)
    rw [Function.iterate_succ_apply', hh, hm]

lemma uniq_aux {g g' h h' : ℕ} (hle : h ≤ h') (e : f^[h] (seed g) = f^[h'] (seed g')) :
    g = g' ∧ h = h' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Function.iterate_add_apply] at e
  have e' := (f_strictMono.injective.iterate h) e
  rcases d with _ | d
  · simp only [Function.iterate_zero, id_eq] at e'
    exact ⟨seed_strictMono.injective e', by omega⟩
  · rw [Function.iterate_succ_apply'] at e'
    exact absurd e'.symm (seed_not_image g _)

lemma entry_eq (g h : ℕ) : entry g h = f^[h] (seed g) := row_eq' _ _

lemma D_f {n : ℕ} (hn : 0 < n) :
    13 * (f n : ℤ) ^ 2 - (s (f n) : ℤ) ^ 2 = 13 * (n : ℤ) ^ 2 - (s n : ℤ) ^ 2 := by
  have hfz : 2 * (f n : ℤ) = 11 * n + 3 * s n := by exact_mod_cast two_f hn
  have htz : 2 * (s (f n) : ℤ) = 11 * s n + 39 * n := by exact_mod_cast two_sf hn
  have : 4 * (13 * (f n : ℤ) ^ 2 - (s (f n) : ℤ) ^ 2)
      = 4 * (13 * (n : ℤ) ^ 2 - (s n : ℤ) ^ 2) := by
    linear_combination (13 * (2 * (f n : ℤ) + (11 * n + 3 * s n))) * hfz
      - (2 * (s (f n) : ℤ) + (11 * s n + 39 * n)) * htz
  linarith

lemma D_iter {n : ℕ} (hn : 0 < n) (h : ℕ) :
    13 * (f^[h] n : ℤ) ^ 2 - (s (f^[h] n) : ℤ) ^ 2 = 13 * (n : ℤ) ^ 2 - (s n : ℤ) ^ 2 := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Function.iterate_succ_apply', D_f (iter_pos hn h), ih]

end A120862

open OMA.S_oeis_a120862 A120862 in
theorem OMA.solution : type_of% @OMA.S_oeis_a120862.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g h
    rw [entry_eq]
    exact iter_pos (seed_mem g).1 h
  · intro a b hab
    simp only [entry_eq, Function.iterate_zero, id_eq]
    exact seed_strictMono hab
  · intro g
    apply strictMono_nat_of_lt_succ
    intro h
    rw [entry_eq, entry_eq, Function.iterate_succ_apply']
    exact f_pos (iter_pos (seed_mem g).1 h)
  · intro n hn
    have hex : ∃ r h : ℕ, f^[h] (seed r) = n := by
      by_contra hc
      push Not at hc
      have h1 : seed (n + 1) ≤ n := seed_le hn (fun r _ h => hc r h)
      have h2 : n + 1 ≤ seed (n + 1) := seed_strictMono.id_le (n + 1)
      omega
    obtain ⟨r, h, hrh⟩ := hex
    refine ⟨(r, h), by simpa only [entry_eq] using hrh, ?_⟩
    rintro ⟨r', h'⟩ e
    simp only [entry_eq] at e
    rw [← hrh] at e
    rcases le_total h' h with hle | hle
    · obtain ⟨a, b⟩ := uniq_aux hle e
      rw [a, b]
    · obtain ⟨a, b⟩ := uniq_aux hle e.symm
      rw [a, b]
  · intro g r i h h1 h2
    simp only [entry_eq] at *
    have a := f_strictMono h1
    have b := f_strictMono h2
    simp only [← Function.iterate_succ_apply'] at a b
    exact ⟨a, b⟩
  · intro g
    have hg := (seed_mem g).1
    obtain ⟨j, hj, hj0, -⟩ := jlem hg
    refine ⟨j, hj0, fun h => ?_⟩
    obtain ⟨j', hj', -, hle⟩ := jlem (iter_pos hg h)
    have hD := D_iter hg h
    have hjj : j' = j := by linarith
    rw [hjj] at hj' hle
    rw [entry_eq]
    refine ⟨(s (f^[h] (seed g)) : ℤ) + 1 - j, by linarith, ?_⟩
    linear_combination (-1 : ℤ) * hj'
