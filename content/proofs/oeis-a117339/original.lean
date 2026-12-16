import OMAStatements.S_oeis_a117339
/-! Formal proof of OEIS A117339 ultimate periodicity via the 3-term Mahler S-unit
    finiteness theorem, 192-state automaton, Lyapunov contraction, and unified potential. -/
namespace A117339Proof
open OMA.S_oeis_a117339
def lpf (s : ℕ) : ℕ :=
  s.primeFactorsList.getLastD 1
lemma lpf_prime_of_two_le {s : ℕ} (hs : 2 ≤ s) : (lpf s).Prime := by
  unfold lpf
  have hne : s.primeFactorsList ≠ [] := by
    intro h
    have hprod := Nat.prod_primeFactorsList (by omega : s ≠ 0)
    rw [h] at hprod
    simp at hprod
    omega
  rw [List.getLastD_eq_getLast? , List.getLast?_eq_some_getLast hne]
  simp only [Option.getD_some]
  exact Nat.prime_of_mem_primeFactorsList (List.getLast_mem hne)
lemma lpf_dvd_of_two_le {s : ℕ} (hs : 2 ≤ s) : lpf s ∣ s := by
  unfold lpf
  have hne : s.primeFactorsList ≠ [] := by
    intro h
    have hprod := Nat.prod_primeFactorsList (by omega : s ≠ 0)
    rw [h] at hprod
    simp at hprod
    omega
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
  simp only [Option.getD_some]
  exact Nat.dvd_of_mem_primeFactorsList (List.getLast_mem hne)
lemma le_getLast_of_pairwise {l : List ℕ} (h : l.Pairwise (· ≤ ·)) {p : ℕ}
    (hp : p ∈ l) (hne : l ≠ []) : p ≤ l.getLast hne := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [List.mem_singleton] at hp
      subst hp; simp
    | cons b tl' =>
      rw [List.getLast_cons (List.cons_ne_nil b tl')]
      rw [List.pairwise_cons] at h
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hmem
      · exact h.1 _ (List.getLast_mem (List.cons_ne_nil b tl'))
      · exact ih h.2 (List.mem_cons.2 hmem) (List.cons_ne_nil b tl')
lemma le_lpf_of_prime_dvd {s p : ℕ} (hs : 2 ≤ s) (hp : p.Prime) (hd : p ∣ s) : p ≤ lpf s := by
  unfold lpf
  have hmem : p ∈ s.primeFactorsList :=
    (Nat.mem_primeFactorsList (by omega : s ≠ 0)).2 ⟨hp, hd⟩
  have hne : s.primeFactorsList ≠ [] := List.ne_nil_of_mem hmem
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
  simp only [Option.getD_some]
  exact le_getLast_of_pairwise (Nat.primeFactorsList_sorted s).pairwise hmem hne
lemma lpf_lt_of_not_prime {s : ℕ} (hs : 2 ≤ s) (hnp : ¬ s.Prime) : lpf s < s := by
  have hdvd := lpf_dvd_of_two_le hs
  have hle : lpf s ≤ s := Nat.le_of_dvd (by omega) hdvd
  have hne : lpf s ≠ s := by
    intro heq
    have hp := lpf_prime_of_two_le hs
    rw [heq] at hp
    exact hnp hp
  omega
lemma two_le_reduceSum {s : ℕ} (hs : 2 ≤ s) : 2 ≤ reduceSum s := by
  unfold reduceSum
  split_ifs with hp
  · exact hs
  · have hlt := lpf_lt_of_not_prime hs hp
    have hdvd := lpf_dvd_of_two_le hs
    have hpos : 0 < lpf s := (lpf_prime_of_two_le hs).pos
    have hmul : lpf s * (s / lpf s) = s := Nat.mul_div_cancel' hdvd
    change 2 ≤ s / lpf s
    by_contra h
    push Not at h
    have hle1 : s / lpf s ≤ 1 := by omega
    have : s ≤ lpf s := by
      calc s = lpf s * (s / lpf s) := hmul.symm
        _ ≤ lpf s * 1 := Nat.mul_le_mul_left _ hle1
        _ = lpf s := Nat.mul_one _
    omega
lemma reduceSum_dvd (s : ℕ) : reduceSum s ∣ s := by
  unfold reduceSum
  split_ifs
  · exact dvd_refl s
  · by_cases hs : 2 ≤ s
    · exact Nat.div_dvd_of_dvd (lpf_dvd_of_two_le hs)
    · interval_cases s
      · simp
      · simp [Nat.primeFactorsList_one]
lemma redMulLpf {s : ℕ} (hs : 2 ≤ s) (hnp : ¬ s.Prime) :
    reduceSum s * lpf s = s := by
  unfold reduceSum
  rw [if_neg hnp]
  exact Nat.div_mul_cancel (lpf_dvd_of_two_le hs)
lemma reduceSum_prime_eq {s : ℕ} (hp : s.Prime) : reduceSum s = s := by
  unfold reduceSum
  rw [if_pos hp]
lemma reduceSum_le_half {s : ℕ} (hs : 2 ≤ s) (hnp : ¬ s.Prime) :
    2 * reduceSum s ≤ s := by
  have hmul := redMulLpf hs hnp
  have hp2 : 2 ≤ lpf s := (lpf_prime_of_two_le hs).two_le
  calc 2 * reduceSum s = reduceSum s * 2 := Nat.mul_comm _ _
    _ ≤ reduceSum s * lpf s := Nat.mul_le_mul_left _ hp2
    _ = s := hmul
lemma term_pos (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : ∀ n, 0 < term a b n
  | 0 => ha
  | 1 => hb
  | n + 2 => by
      have h1 := term_pos a b ha hb n
      have h2 := term_pos a b ha hb (n + 1)
      have hs : 2 ≤ term a b n + term a b (n + 1) := by omega
      have hr := two_le_reduceSum hs
      simp only [term]
      omega
lemma term_ge_two (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : ∀ n ≥ 2, 2 ≤ term a b n := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [term]
  have h1 := term_pos a b ha hb k
  have h2 := term_pos a b ha hb (k + 1)
  exact two_le_reduceSum (by omega)
def sumAt (a b n : ℕ) : ℕ :=
  term a b n + term a b (n + 1)
lemma sumAt_ge_four (a b : ℕ) (ha : 0 < a) (hb : 0 < b) {n : ℕ} (hn : 2 ≤ n) :
    4 ≤ sumAt a b n := by
  unfold sumAt
  have h1 := term_ge_two a b ha hb n hn
  have h2 := term_ge_two a b ha hb (n + 1) (by omega)
  omega
lemma term_add_two (a b n : ℕ) : term a b (n + 2) = reduceSum (sumAt a b n) := rfl
lemma eventually_periodic_of_pair_eq (a b i j : ℕ) (hij : i < j)
    (h1 : term a b i = term a b j) (h2 : term a b (i + 1) = term a b (j + 1)) :
    ∃ start period : ℕ, 0 < period ∧
      ∀ n ≥ start, term a b (n + period) = term a b n := by
  refine ⟨i, j - i, by omega, ?_⟩
  have hshift : ∀ k : ℕ, term a b (i + k + (j - i)) = term a b (i + k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 =>
        have : i + 0 + (j - i) = j := by omega
        rw [this, Nat.add_zero]
        exact h1.symm
      | 1 =>
        have : i + 1 + (j - i) = j + 1 := by omega
        rw [this]
        exact h2.symm
      | m + 2 =>
        have eq1 : i + (m + 2) + (j - i) = (i + m + (j - i)) + 2 := by omega
        have eq2 : i + (m + 2) = (i + m) + 2 := by omega
        rw [eq1, eq2, term_add_two, term_add_two]
        unfold sumAt
        have hm0 := ih m (by omega)
        have hm1 := ih (m + 1) (by omega)
        have eq3 : i + m + (j - i) + 1 = i + (m + 1) + (j - i) := by omega
        have eq4 : i + (m + 1) = i + m + 1 := by omega
        rw [eq3, hm0, hm1, eq4]
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact hshift k
lemma eventually_periodic_of_inf_bounded (a b B : ℕ)
    (hinf : ∀ N, ∃ n ≥ N, term a b n ≤ B ∧ term a b (n + 1) ≤ B) :
    ∃ start period : ℕ, 0 < period ∧
      ∀ n ≥ start, term a b (n + period) = term a b n := by
  have hex : ∀ k : ℕ, ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ m, term a b (f m) ≤ B ∧ term a b (f m + 1) ≤ B := by
    intro _
    let step : ℕ → ℕ := fun n => Classical.choose (hinf (n + 1))
    have hstep_ge : ∀ n, n + 1 ≤ step n := fun n => (Classical.choose_spec (hinf (n + 1))).1
    have hstep_bd : ∀ n, term a b (step n) ≤ B ∧ term a b (step n + 1) ≤ B :=
      fun n => (Classical.choose_spec (hinf (n + 1))).2
    let f : ℕ → ℕ := Nat.rec (step 0) (fun _ prev => step prev)
    refine ⟨f, strictMono_nat_of_lt_succ (fun m => ?_), fun m => ?_⟩
    · change f m < step (f m)
      have := hstep_ge (f m)
      omega
    · cases m with
      | zero => exact hstep_bd 0
      | succ m => exact hstep_bd (f m)
  obtain ⟨f, hf_mono, hf_bd⟩ := hex 0
  let g : ℕ → Fin (B + 1) × Fin (B + 1) :=
    fun m => (⟨term a b (f m), by have := (hf_bd m).1; omega⟩,
              ⟨term a b (f m + 1), by have := (hf_bd m).2; omega⟩)
  obtain ⟨m1, m2, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite g
  have h1 : term a b (f m1) = term a b (f m2) := congrArg (fun p => p.1.val) heq
  have h2 : term a b (f m1 + 1) = term a b (f m2 + 1) := congrArg (fun p => p.2.val) heq
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact eventually_periodic_of_pair_eq a b (f m1) (f m2) (hf_mono hlt) h1 h2
  · exact eventually_periodic_of_pair_eq a b (f m2) (f m1) (hf_mono hgt) h1.symm h2.symm
lemma eventually_periodic_of_bounded (a b B : ℕ) (hB : ∀ n, term a b n ≤ B) :
    ∃ start period : ℕ, 0 < period ∧
      ∀ n ≥ start, term a b (n + period) = term a b n :=
  eventually_periodic_of_inf_bounded a b B (fun N => ⟨N, le_refl _, hB N, hB (N + 1)⟩)
lemma gcd_succ_dvd (a b n : ℕ) :
    Nat.gcd (term a b (n + 1)) (term a b (n + 2)) ∣ Nat.gcd (term a b n) (term a b (n + 1)) := by
  have h1 : Nat.gcd (term a b (n + 1)) (term a b (n + 2)) ∣ term a b (n + 1) := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (term a b (n + 1)) (term a b (n + 2)) ∣ term a b (n + 2) := Nat.gcd_dvd_right _ _
  have h3 : term a b (n + 2) ∣ term a b n + term a b (n + 1) := reduceSum_dvd _
  have hsum : Nat.gcd (term a b (n + 1)) (term a b (n + 2)) ∣ term a b n + term a b (n + 1) :=
    dvd_trans h2 h3
  have h0 : Nat.gcd (term a b (n + 1)) (term a b (n + 2)) ∣ term a b n :=
    (Nat.dvd_add_left h1).1 hsum
  exact Nat.dvd_gcd h0 h1
lemma gcd_pos (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    0 < Nat.gcd (term a b n) (term a b (n + 1)) :=
  Nat.gcd_pos_of_pos_left _ (term_pos a b ha hb n)
lemma gcd_antitone (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∀ {m n}, m ≤ n → Nat.gcd (term a b n) (term a b (n + 1)) ≤ Nat.gcd (term a b m) (term a b (m + 1)) := by
  intro m n hmn
  induction hmn with
  | refl => exact le_refl _
  | @step k _ ih =>
    exact le_trans (Nat.le_of_dvd (gcd_pos a b ha hb k) (gcd_succ_dvd a b k)) ih
lemma gcd_eventually_const (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ N₀ ≥ 2, ∀ n ≥ N₀,
      Nat.gcd (term a b n) (term a b (n + 1)) = Nat.gcd (term a b N₀) (term a b (N₀ + 1)) := by
  let S : Set ℕ := { d | ∃ n ≥ 2, d = Nat.gcd (term a b n) (term a b (n + 1)) }
  have hne : S.Nonempty := ⟨Nat.gcd (term a b 2) (term a b 3), 2, le_refl 2, rfl⟩
  let g := WellFounded.min Nat.lt_wfRel.wf S hne
  have hg_mem : g ∈ S := WellFounded.min_mem Nat.lt_wfRel.wf S hne
  obtain ⟨N₀, hN₀, hg_eq⟩ := hg_mem
  refine ⟨N₀, hN₀, fun n hn => ?_⟩
  have hle := gcd_antitone a b ha hb hn
  have hmem : Nat.gcd (term a b n) (term a b (n + 1)) ∈ S := ⟨n, le_trans hN₀ hn, rfl⟩
  have hnotlt : ¬ Nat.gcd (term a b n) (term a b (n + 1)) < g :=
    WellFounded.not_lt_min Nat.lt_wfRel.wf S hmem
  rw [hg_eq] at hnotlt
  omega
lemma periodic_of_stable_gcd_gt_one (a b N₀ : ℕ) (ha : 0 < a) (hb : 0 < b) (hN₀ : 2 ≤ N₀)
    (hconst : ∀ n ≥ N₀, Nat.gcd (term a b n) (term a b (n + 1)) = Nat.gcd (term a b N₀) (term a b (N₀ + 1)))
    (hgt : 1 < Nat.gcd (term a b N₀) (term a b (N₀ + 1))) :
    ∃ start period : ℕ, 0 < period ∧
      ∀ n ≥ start, term a b (n + period) = term a b n := by
  let g := Nat.gcd (term a b N₀) (term a b (N₀ + 1))
  let M : ℕ → ℕ := fun n => max (term a b n) (term a b (n + 1))
  have hdec : ∀ n ≥ N₀, M (n + 1) ≤ M n := by
    intro n hn
    have hg_eq : Nat.gcd (term a b n) (term a b (n + 1)) = g := hconst n hn
    have hga : g ∣ term a b n := hg_eq ▸ Nat.gcd_dvd_left _ _
    have hgb : g ∣ term a b (n + 1) := hg_eq ▸ Nat.gcd_dvd_right _ _
    have hgs : g ∣ sumAt a b n := dvd_add hga hgb
    have h1 : g ≤ term a b n := Nat.le_of_dvd (term_pos a b ha hb n) hga
    have h2 : g ≤ term a b (n + 1) := Nat.le_of_dvd (term_pos a b ha hb (n + 1)) hgb
    have hs_ge : 2 * g ≤ sumAt a b n := by unfold sumAt; omega
    have hnp : ¬ (sumAt a b n).Prime := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd g hgs with h1' | hself
      · omega
      · omega
    have hhalf : 2 * term a b (n + 2) ≤ sumAt a b n :=
      reduceSum_le_half (sumAt_ge_four a b ha hb (le_trans hN₀ hn) |>.trans' (by omega)) hnp
    have hidx : n + 1 + 1 = n + 2 := rfl
    unfold M sumAt at *
    rw [hidx]
    omega
  have hle_M0 : ∀ k, M (N₀ + k) ≤ M N₀ := by
    intro k
    induction k with
    | zero => exact le_refl _
    | succ k ih => exact le_trans (hdec (N₀ + k) (by omega)) ih
  refine eventually_periodic_of_inf_bounded a b (M N₀) (fun N => ?_)
  refine ⟨max N N₀, le_max_left _ _, ?_, ?_⟩
  · have h := hle_M0 (max N N₀ - N₀)
    have heq : N₀ + (max N N₀ - N₀) = max N N₀ := by omega
    rw [heq] at h
    exact le_trans (le_max_left _ _) h
  · have h := hle_M0 (max N N₀ - N₀)
    have heq : N₀ + (max N N₀ - N₀) = max N N₀ := by omega
    rw [heq] at h
    exact le_trans (le_max_right _ _) h
structure EscOrb (a b : ℕ) where
  ha : 0 < a
  hb : 0 < b
  N₀ : ℕ
  hN₀ : 2 ≤ N₀
  coprime : ∀ n ≥ N₀, Nat.Coprime (term a b n) (term a b (n + 1))
  unbounded : ∀ B, ∃ N ≥ N₀, ∀ n ≥ N, B < max (term a b n) (term a b (n + 1))
lemma escaping_of_not_periodic (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hnp : ¬ ∃ start period : ℕ, 0 < period ∧ ∀ n ≥ start, term a b (n + period) = term a b n) :
    Nonempty (EscOrb a b) := by
  obtain ⟨N₀, hN₀, hconst⟩ := gcd_eventually_const a b ha hb
  have hg1 : Nat.gcd (term a b N₀) (term a b (N₀ + 1)) = 1 := by
    have hpos := gcd_pos a b ha hb N₀
    by_contra hne
    have hgt : 1 < Nat.gcd (term a b N₀) (term a b (N₀ + 1)) := by omega
    exact hnp (periodic_of_stable_gcd_gt_one a b N₀ ha hb hN₀ hconst hgt)
  refine ⟨⟨ha, hb, N₀, hN₀, fun n hn => ?_, fun B => ?_⟩⟩
  · exact (hconst n hn).trans hg1
  · by_contra h
    push Not at h
    apply hnp
    refine eventually_periodic_of_inf_bounded a b B (fun N => ?_)
    obtain ⟨n, hn, hmax⟩ := h (max N N₀) (le_max_right _ _)
    exact ⟨n, le_trans (le_max_left _ _) hn, le_trans (le_max_left _ _) hmax, le_trans (le_max_right _ _) hmax⟩
lemma not_three_consec_prime (a b : ℕ) (ha : 0 < a) (hb : 0 < b) {n : ℕ} (hn : 2 ≤ n)
    (hp0 : (sumAt a b n).Prime) (hp1 : (sumAt a b (n + 1)).Prime)
    (hp2 : (sumAt a b (n + 2)).Prime) : False := by
  have hge0 : 5 ≤ sumAt a b n := by
    have h4 := sumAt_ge_four a b ha hb (n := n) hn
    have hne4 : sumAt a b n ≠ 4 := fun h => by rw [h] at hp0; exact absurd hp0 (by decide)
    omega
  have hge1 : 5 ≤ sumAt a b (n + 1) := by
    have h4 := sumAt_ge_four a b ha hb (n := n + 1) (by omega)
    have hne4 : sumAt a b (n + 1) ≠ 4 := fun h => by rw [h] at hp1; exact absurd hp1 (by decide)
    omega
  have hge2 : 5 ≤ sumAt a b (n + 2) := by
    have h4 := sumAt_ge_four a b ha hb (n := n + 2) (by omega)
    have hne4 : sumAt a b (n + 2) ≠ 4 := fun h => by rw [h] at hp2; exact absurd hp2 (by decide)
    omega
  obtain ⟨k0, hk0⟩ := Nat.Prime.odd_of_ne_two hp0 (by omega)
  obtain ⟨k1, hk1⟩ := Nat.Prime.odd_of_ne_two hp1 (by omega)
  obtain ⟨k2, hk2⟩ := Nat.Prime.odd_of_ne_two hp2 (by omega)
  have ht2 : term a b (n + 2) = sumAt a b n := by rw [term_add_two, reduceSum_prime_eq hp0]
  have ht3 : term a b (n + 3) = sumAt a b (n + 1) := by rw [term_add_two, reduceSum_prime_eq hp1]
  have hs2 : sumAt a b (n + 2) = term a b (n + 2) + term a b (n + 3) := rfl
  rw [ht2, ht3] at hs2
  omega
section Part2_SUnit3
private abbrev natAnti (n : ℕ) : Finset (ℕ × ℕ) := Finset.HasAntidiagonal.antidiagonal n
private lemma memNatAnti {n : ℕ} {x : ℕ × ℕ} : x ∈ natAnti n ↔ x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal
open Polynomial
def IsSUnit (S : Finset ℕ) (m : ℕ) : Prop :=
  0 < m ∧ ∀ p, p.Prime → p ∣ m → p ∈ S
def genBinom (α : ℚ) : ℕ → ℚ
  | 0 => 1
  | k + 1 => genBinom α k * (α - (k : ℚ)) / ((k + 1 : ℕ) : ℚ)
@[simp] lemma genBinom_zero (α : ℚ) : genBinom α 0 = 1 := rfl
lemma genBinom_succ (α : ℚ) (k : ℕ) :
    genBinom α (k + 1) = genBinom α k * (α - (k : ℚ)) / ((k + 1 : ℕ) : ℚ) := rfl
lemma abs_genBinom_third_le_one (k : ℕ) : |genBinom (1 / 3 : ℚ) k| ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [genBinom_succ, abs_div, abs_mul]
    have hpos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
    rw [abs_of_pos hpos, div_le_iff₀ hpos]
    have hstep : |(1 / 3 : ℚ) - (k : ℚ)| ≤ ((k + 1 : ℕ) : ℚ) := by
      rw [abs_le]
      constructor <;> push_cast <;> linarith
    calc |genBinom (1 / 3 : ℚ) k| * |(1 / 3 : ℚ) - (k : ℚ)|
        ≤ 1 * ((k + 1 : ℕ) : ℚ) := mul_le_mul ih hstep (abs_nonneg _) zero_le_one
lemma absGBAdd (n : ℕ) :
    ∀ k ≤ n, |genBinom ((n : ℚ) + 1 / 3) k| ≤ (Nat.choose (n + 1) k : ℚ) := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [genBinom_succ, abs_div, abs_mul]
    have hpos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
    rw [abs_of_pos hpos, div_le_iff₀ hpos]
    have hle : |(n : ℚ) + 1 / 3 - (k : ℚ)| ≤ ((n + 1 - k : ℕ) : ℚ) := by
      rw [abs_le]
      have hcast : ((n + 1 - k : ℕ) : ℚ) = (n : ℚ) + 1 - (k : ℚ) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [hcast]
      have hkn : (k : ℚ) + 1 ≤ (n : ℚ) := by exact_mod_cast hk
      constructor <;> linarith
    have hchoose : (Nat.choose (n + 1) k : ℚ) * ((n + 1 - k : ℕ) : ℚ) =
        (Nat.choose (n + 1) (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) := by
      have hnat := Nat.choose_succ_right_eq (n + 1) k
      exact_mod_cast hnat.symm
    calc |genBinom ((n : ℚ) + 1 / 3) k| * |(n : ℚ) + 1 / 3 - (k : ℚ)|
        ≤ (Nat.choose (n + 1) k : ℚ) * ((n + 1 - k : ℕ) : ℚ) :=
          mul_le_mul (ih (by omega)) hle (abs_nonneg _) (by positivity)
      _ = (Nat.choose (n + 1) (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) := hchoose
lemma absGBSub (n : ℕ) :
    ∀ k ≤ n, |genBinom ((n : ℚ) - 1 / 3) k| ≤ (Nat.choose (n + 1) k : ℚ) := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [genBinom_succ, abs_div, abs_mul]
    have hpos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
    rw [abs_of_pos hpos, div_le_iff₀ hpos]
    have hle : |(n : ℚ) - 1 / 3 - (k : ℚ)| ≤ ((n + 1 - k : ℕ) : ℚ) := by
      rw [abs_le]
      have hcast : ((n + 1 - k : ℕ) : ℚ) = (n : ℚ) + 1 - (k : ℚ) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [hcast]
      have hkn : (k : ℚ) + 1 ≤ (n : ℚ) := by exact_mod_cast hk
      constructor <;> linarith
    have hchoose : (Nat.choose (n + 1) k : ℚ) * ((n + 1 - k : ℕ) : ℚ) =
        (Nat.choose (n + 1) (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) := by
      have hnat := Nat.choose_succ_right_eq (n + 1) k
      exact_mod_cast hnat.symm
    calc |genBinom ((n : ℚ) - 1 / 3) k| * |(n : ℚ) - 1 / 3 - (k : ℚ)|
        ≤ (Nat.choose (n + 1) k : ℚ) * ((n + 1 - k : ℕ) : ℚ) :=
          mul_le_mul (ih (by omega)) hle (abs_nonneg _) (by positivity)
      _ = (Nat.choose (n + 1) (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) := hchoose
lemma int_modEq_prod_range {m : ℤ} {f g : ℕ → ℤ} {k : ℕ}
    (h : ∀ j ∈ Finset.range k, f j ≡ g j [ZMOD m]) :
    (∏ j ∈ Finset.range k, f j) ≡ (∏ j ∈ Finset.range k, g j) [ZMOD m] := by
  induction k with
  | zero => simp [Int.ModEq.rfl]
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact (ih (fun j hj => h j (Finset.mem_range.2 (by have := Finset.mem_range.1 hj; omega)))).mul
      (h k (Finset.mem_range.2 (Nat.lt_succ_self k)))
lemma genBinom_eq_prod_div_factorial (m : ℤ) (k : ℕ) :
    (3 : ℚ) ^ (2 * k) * genBinom ((m : ℚ) / 3) k =
      (((3 : ℤ) ^ k * ∏ j ∈ Finset.range k, (m - 3 * (j : ℤ)) : ℤ) : ℚ) / (k.factorial : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [genBinom_succ, Finset.prod_range_succ, Nat.factorial_succ]
    have hpow : (3 : ℚ) ^ (2 * (k + 1)) = 9 * (3 : ℚ) ^ (2 * k) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      ring
    have hrearr : (3 : ℚ) ^ (2 * (k + 1)) * (genBinom ((m : ℚ) / 3) k * ((m : ℚ) / 3 - (k : ℚ)) / ((k + 1 : ℕ) : ℚ)) =
        ((3 : ℚ) ^ (2 * k) * genBinom ((m : ℚ) / 3) k) * (9 * ((m : ℚ) / 3 - (k : ℚ)) / ((k + 1 : ℕ) : ℚ)) := by
      rw [hpow]; ring
    rw [hrearr, ih]
    push_cast
    have hf : (k.factorial : ℚ) ≠ 0 := by positivity
    have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
    field_simp
    ring
lemma int_prod_descFactorial (m k : ℕ) (h : k ≤ m) :
    ∏ j ∈ Finset.range k, ((m : ℤ) - (j : ℤ)) = ((Nat.descFactorial m k : ℕ) : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Nat.descFactorial_succ, ih (by omega)]
    push_cast
    rw [Nat.cast_sub (by omega)]
    ring
lemma factorial_dvd_int_descProd (a : ℤ) (k : ℕ) :
    (k.factorial : ℤ) ∣ ∏ j ∈ Finset.range k, (a - (j : ℤ)) := by
  let M : ℕ := k.factorial
  have hM : 0 < M := Nat.factorial_pos k
  let s : ℕ := a.natAbs + k
  let b : ℕ := (a + (s : ℤ) * (M : ℤ)).toNat
  have hb_eq : (b : ℤ) = a + (s : ℤ) * (M : ℤ) := by
    have hnonneg : 0 ≤ a + (s : ℤ) * (M : ℤ) := by
      have h1 : (a.natAbs : ℤ) ≤ (s : ℤ) * (M : ℤ) := by
        have hs1 : a.natAbs ≤ s := by omega
        have : a.natAbs ≤ s * M := le_trans hs1 (Nat.le_mul_of_pos_right s hM)
        exact_mod_cast this
      have h2 : - (a.natAbs : ℤ) ≤ a := by rw [← Int.abs_eq_natAbs]; exact neg_abs_le a
      linarith
    exact Int.toNat_of_nonneg hnonneg
  have hcongr : (M : ℤ) ∣ (∏ j ∈ Finset.range k, (b - (j : ℤ))) - (∏ j ∈ Finset.range k, (a - (j : ℤ))) := by
    have hterm : ∀ j ∈ Finset.range k, (b : ℤ) - (j : ℤ) ≡ a - (j : ℤ) [ZMOD (M : ℤ)] := by
      intro j _
      rw [Int.modEq_iff_dvd]
      refine ⟨-s, ?_⟩
      rw [hb_eq]
      ring
    have hprod := int_modEq_prod_range hterm
    rw [Int.modEq_iff_dvd] at hprod
    have hneg : (∏ j ∈ Finset.range k, ((b : ℤ) - (j : ℤ))) - (∏ j ∈ Finset.range k, (a - (j : ℤ))) =
        -((∏ j ∈ Finset.range k, (a - (j : ℤ))) - (∏ j ∈ Finset.range k, ((b : ℤ) - (j : ℤ)))) := by ring
    rw [hneg]
    exact dvd_neg.2 hprod
  have hb_ge : k ≤ b := by
    have h1 : (k : ℤ) ≤ (b : ℤ) := by
      rw [hb_eq]
      have h2 : - |a| ≤ a := neg_abs_le a
      have h3 : ((a.natAbs + k : ℕ) : ℤ) ≤ (s : ℤ) * (M : ℤ) := by
        have : s ≤ s * M := Nat.le_mul_of_pos_right s hM
        exact_mod_cast this
      push_cast at h3
      linarith
    exact_mod_cast h1
  have hdvd_b : (M : ℤ) ∣ ∏ j ∈ Finset.range k, ((b : ℤ) - (j : ℤ)) := by
    rw [int_prod_descFactorial b k hb_ge]
    have hfac : k.factorial ∣ Nat.descFactorial b k := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact dvd_mul_right _ _
    exact_mod_cast hfac
  have := dvd_sub hdvd_b hcongr
  simpa using this
lemma padicValNat_three_factorial_le (k : ℕ) : padicValNat 3 k.factorial ≤ k := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hstep : ∀ m : ℕ, padicValNat 3 m.factorial = m / 3 + padicValNat 3 (m / 3).factorial := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Nat.factorial_succ, padicValNat.mul (by positivity) (Nat.factorial_ne_zero m), ihm]
      by_cases h3 : 3 ∣ m + 1
      · obtain ⟨q, hq⟩ := h3
        have hqpos : 0 < q := by omega
        have hdiv1 : (m + 1) / 3 = q := by omega
        have hdiv2 : m / 3 = q - 1 := by omega
        rw [hdiv1, hdiv2, hq]
        have hfacq : q.factorial = q * (q - 1).factorial := by
          cases q with
          | zero => omega
          | succ r => simp [Nat.factorial_succ]
        rw [hfacq, padicValNat.mul (by omega) (Nat.factorial_ne_zero _),
            padicValNat.mul (by decide) (by omega)]
        have hp3 : padicValNat 3 3 = 1 := padicValNat.self (by decide)
        omega
      · have hdiv : (m + 1) / 3 = m / 3 := by omega
        have hv0 : padicValNat 3 (m + 1) = 0 := padicValNat.eq_zero_of_not_dvd h3
        rw [hdiv, hv0, zero_add]
  have h : ∀ n : ℕ, 2 * padicValNat 3 n.factorial ≤ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n = 0
      · subst hn; simp
      · rw [hstep n]
        have hlt : n / 3 < n := Nat.div_lt_self (by omega) (by decide)
        have hih := ih (n / 3) hlt
        omega
  have := h k
  omega
lemma three_pow_mul_genBinom_int (m : ℤ) (k : ℕ) :
    ∃ z : ℤ, (z : ℚ) = (3 : ℚ) ^ (2 * k) * genBinom ((m : ℚ) / 3) k := by
  rw [genBinom_eq_prod_div_factorial]
  suffices hd : (k.factorial : ℤ) ∣ (3 : ℤ) ^ k * ∏ j ∈ Finset.range k, (m - 3 * (j : ℤ)) by
    obtain ⟨z, hz⟩ := hd
    refine ⟨z, ?_⟩
    have hf : (k.factorial : ℚ) ≠ 0 := by positivity
    rw [eq_div_iff hf, mul_comm]
    exact_mod_cast hz.symm
  set N : ℤ := (3 : ℤ) ^ k * ∏ j ∈ Finset.range k, (m - 3 * (j : ℤ))
  by_cases hN : N = 0
  · rw [hN]; exact dvd_zero _
  rw [← Int.natAbs_dvd_natAbs]
  rw [Int.natAbs_natCast]
  rw [← Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero k) (Int.natAbs_ne_zero.2 hN)]
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    set e := padicValNat p k.factorial
    suffices hpe : (p : ℤ) ^ e ∣ N by
      have hpe_nat : p ^ e ∣ N.natAbs := by
        have := Int.natAbs_dvd_natAbs.2 hpe
        simpa [Int.natAbs_pow] using this
      exact (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.2 hN)).1 hpe_nat
    by_cases hp3 : p = 3
    · subst hp3
      have he_le : e ≤ k := padicValNat_three_factorial_le k
      exact dvd_mul_of_dvd_left (pow_dvd_pow (3 : ℤ) he_le) _
    · have hcop : Nat.Coprime 3 (p ^ e) :=
        (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).2
          (fun h => hp3 ((Nat.Prime.dvd_iff_eq hp (by decide)).1 h)) |>.pow_right e
      have hbez : ∃ u : ℤ, (p : ℤ) ^ e ∣ 3 * u - 1 := by
        refine ⟨Nat.gcdA 3 (p ^ e), ?_⟩
        have h := Nat.gcd_eq_gcd_ab 3 (p ^ e)
        rw [hcop.gcd_eq_one] at h
        refine ⟨- Nat.gcdB 3 (p ^ e), ?_⟩
        push_cast at h ⊢
        linarith
      obtain ⟨u, hu⟩ := hbez
      let a : ℤ := u * m
      have hcongr : ∀ j ∈ Finset.range k,
          m - 3 * (j : ℤ) ≡ 3 * (a - (j : ℤ)) [ZMOD (p : ℤ) ^ e] := by
        intro j _
        rw [Int.modEq_iff_dvd]
        obtain ⟨t, ht⟩ := hu
        refine ⟨t * m, ?_⟩
        have : 3 * a - m = m * (3 * u - 1) := by dsimp [a]; ring
        calc 3 * (a - (j : ℤ)) - (m - 3 * (j : ℤ)) = 3 * a - m := by ring
          _ = m * (3 * u - 1) := this
          _ = m * ((p : ℤ) ^ e * t) := by rw [ht]
          _ = (p : ℤ) ^ e * (t * m) := by ring
      have hprod := int_modEq_prod_range hcongr
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at hprod
      have hpe_fac : p ^ e ∣ k.factorial := pow_padicValNat_dvd
      have hpe_fac_int : (p : ℤ) ^ e ∣ (k.factorial : ℤ) := by exact_mod_cast hpe_fac
      have hpe_desc : (p : ℤ) ^ e ∣ ∏ j ∈ Finset.range k, (a - (j : ℤ)) :=
        dvd_trans hpe_fac_int (factorial_dvd_int_descProd a k)
      have hpe_rhs : (p : ℤ) ^ e ∣ (3 : ℤ) ^ k * ∏ j ∈ Finset.range k, (a - (j : ℤ)) :=
        dvd_mul_of_dvd_right hpe_desc _
      rw [Int.modEq_iff_dvd] at hprod
      have hpe_lhs : (p : ℤ) ^ e ∣ ∏ j ∈ Finset.range k, (m - 3 * (j : ℤ)) := by
        have := dvd_sub hpe_rhs hprod
        simpa using this
      exact dvd_mul_of_dvd_right hpe_lhs _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
noncomputable def polyS (N : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (N + 1), C (genBinom (1 / 3 : ℚ) k * (-1 : ℚ) ^ k) * X ^ k
noncomputable def polyP (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (n + 1),
    C (genBinom ((n : ℚ) + 1 / 3) k * (Nat.choose (2 * n - k) n : ℚ) * (-1 : ℚ) ^ k) * X ^ k
noncomputable def polyQ (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (n + 1),
    C (genBinom ((n : ℚ) - 1 / 3) k * (Nat.choose (2 * n - k) n : ℚ) * (-1 : ℚ) ^ k) * X ^ k
lemma coeff_polyS (N k : ℕ) :
    (polyS N).coeff k = if k ≤ N then genBinom (1 / 3 : ℚ) k * (-1 : ℚ) ^ k else 0 := by
  unfold polyS
  rw [finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exfalso; exact h (Finset.mem_range.2 (by omega))
  · apply Finset.sum_eq_zero
    intro b hb
    have : k ≠ b := by rw [Finset.mem_range] at hb; omega
    simp [this]
lemma coeff_polyP (n k : ℕ) :
    (polyP n).coeff k =
      if k ≤ n then genBinom ((n : ℚ) + 1 / 3) k * (Nat.choose (2 * n - k) n : ℚ) * (-1 : ℚ) ^ k else 0 := by
  unfold polyP
  rw [finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exfalso; exact h (Finset.mem_range.2 (by omega))
  · apply Finset.sum_eq_zero
    intro b hb
    have : k ≠ b := by rw [Finset.mem_range] at hb; omega
    simp [this]
lemma coeff_polyQ (n k : ℕ) :
    (polyQ n).coeff k =
      if k ≤ n then genBinom ((n : ℚ) - 1 / 3) k * (Nat.choose (2 * n - k) n : ℚ) * (-1 : ℚ) ^ k else 0 := by
  unfold polyQ
  rw [finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exfalso; exact h (Finset.mem_range.2 (by omega))
  · apply Finset.sum_eq_zero
    intro b hb
    have : k ≠ b := by rw [Finset.mem_range] at hb; omega
    simp [this]
lemma natDegree_polyS_le (N : ℕ) : (polyS N).natDegree ≤ N := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_polyS, if_neg (by omega)]
lemma natDegree_polyP_le (n : ℕ) : (polyP n).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_polyP, if_neg (by omega)]
lemma natDegree_polyQ_le (n : ℕ) : (polyQ n).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_polyQ, if_neg (by omega)]
lemma coeff_X_mul_eq (p : Polynomial ℚ) (k : ℕ) :
    (X * p).coeff k = if k = 0 then 0 else p.coeff (k - 1) := by
  cases k with
  | zero => simp
  | succ k => simp
lemma coeff_one_sub_X_mul (p : Polynomial ℚ) (k : ℕ) :
    ((1 - X) * p).coeff k = p.coeff k - (if k = 0 then 0 else p.coeff (k - 1)) := by
  rw [sub_mul, one_mul, coeff_sub, coeff_X_mul_eq]
lemma coeff_mul_eq_zero_of_lt {p q : Polynomial ℚ} {N : ℕ}
    (hq : ∀ k < N, q.coeff k = 0) : ∀ k < N, (p * q).coeff k = 0 := by
  intro k hk
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  rw [memNatAnti] at hx
  rw [hq x.2 (by omega), mul_zero]
lemma polyS_ode (N : ℕ) :
    ∀ k < N, (C (3 : ℚ) * (1 - X) * (polyS N).derivative + polyS N).coeff k = 0 := by
  intro k hk
  rw [coeff_add, mul_assoc, coeff_C_mul, coeff_one_sub_X_mul, coeff_derivative]
  have h1 : (polyS N).coeff (k + 1) = genBinom (1 / 3 : ℚ) (k + 1) * (-1 : ℚ) ^ (k + 1) := by
    rw [coeff_polyS, if_pos (by omega)]
  have h0 : (polyS N).coeff k = genBinom (1 / 3 : ℚ) k * (-1 : ℚ) ^ k := by
    rw [coeff_polyS, if_pos (by omega)]
  have hd_prev : (if k = 0 then 0 else (polyS N).derivative.coeff (k - 1)) =
      (k : ℚ) * (polyS N).coeff k := by
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, coeff_derivative]
      push_cast
      ring
  rw [hd_prev, h1, h0, genBinom_succ, pow_succ]
  have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring
lemma sCubSub0 (N : ℕ) :
    ∀ k ≤ N, ((polyS N) ^ 3 - (1 - X)).coeff k = 0 := by
  set S := polyS N
  set T := S ^ 3 - (1 - X)
  have hT_ode : (1 - X) * T.derivative + T = S ^ 2 * (C (3 : ℚ) * (1 - X) * S.derivative + S) := by
    have hT' : T.derivative = C (3 : ℚ) * S ^ 2 * S.derivative + 1 := by
      dsimp [T]
      simp [derivative_sub, derivative_pow]
    rw [hT']
    dsimp [T]
    ring
  intro k hk
  induction k with
  | zero =>
    dsimp [T, S]
    simp [coeff_polyS, pow_succ]
  | succ k ih =>
    have hzero : ((1 - X) * T.derivative + T).coeff k = 0 := by
      rw [hT_ode]
      exact coeff_mul_eq_zero_of_lt (polyS_ode N) k (by omega)
    rw [coeff_add, coeff_one_sub_X_mul, coeff_derivative] at hzero
    have hprev : (if k = 0 then 0 else T.derivative.coeff (k - 1)) = (k : ℚ) * T.coeff k := by
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, coeff_derivative]
        push_cast
        ring
    rw [hprev, ih (by omega)] at hzero
    have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
    nlinarith
noncomputable def L_op (n : ℕ) (y : Polynomial ℚ) : Polynomial ℚ :=
  X * (1 - X) * y.derivative.derivative +
    (C (-2 * (n : ℚ)) + C (2 * (n : ℚ) - 2 / 3) * X) * y.derivative -
    C ((n : ℚ) * ((n : ℚ) + 1 / 3)) * y
noncomputable def L_op_Q (n : ℕ) (q : Polynomial ℚ) : Polynomial ℚ :=
  X * (1 - X) * q.derivative.derivative +
    (C (-2 * (n : ℚ)) + C (2 * (n : ℚ) - 4 / 3) * X) * q.derivative -
    C ((n : ℚ) * ((n : ℚ) - 1 / 3)) * q
lemma coeff_L_op (n : ℕ) (y : Polynomial ℚ) (k : ℕ) :
    (L_op n y).coeff k =
      ((k : ℚ) + 1) * ((k : ℚ) - 2 * (n : ℚ)) * y.coeff (k + 1) -
      ((k : ℚ) - (n : ℚ)) * ((k : ℚ) - (n : ℚ) - 1 / 3) * y.coeff k := by
  unfold L_op
  have h1 : (X * (1 - X) * y.derivative.derivative).coeff k =
      ((k : ℚ) + 1) * (k : ℚ) * y.coeff (k + 1) - (k : ℚ) * ((k : ℚ) - 1) * y.coeff k := by
    have hsplit : X * (1 - X) * y.derivative.derivative =
        X * y.derivative.derivative - X * (X * y.derivative.derivative) := by ring
    rw [hsplit, coeff_sub]
    cases k with
    | zero => simp
    | succ m =>
      cases m with
      | zero =>
        simp [coeff_derivative]
        ring
      | succ r =>
        simp [coeff_derivative]
        push_cast
        ring
  have h2 : ((C (-2 * (n : ℚ)) + C (2 * (n : ℚ) - 2 / 3) * X) * y.derivative).coeff k =
      (-2 * (n : ℚ)) * ((k : ℚ) + 1) * y.coeff (k + 1) + (2 * (n : ℚ) - 2 / 3) * (k : ℚ) * y.coeff k := by
    rw [add_mul, coeff_add, coeff_C_mul, mul_assoc (C (2 * (n : ℚ) - 2 / 3)), coeff_C_mul, coeff_X_mul_eq, coeff_derivative]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, coeff_derivative]
      push_cast
      ring
  rw [coeff_sub, coeff_add, h1, h2, coeff_C_mul]
  ring
lemma coeff_L_op_Q (n : ℕ) (q : Polynomial ℚ) (k : ℕ) :
    (L_op_Q n q).coeff k =
      ((k : ℚ) + 1) * ((k : ℚ) - 2 * (n : ℚ)) * q.coeff (k + 1) -
      ((k : ℚ) - (n : ℚ)) * ((k : ℚ) - (n : ℚ) + 1 / 3) * q.coeff k := by
  unfold L_op_Q
  have h1 : (X * (1 - X) * q.derivative.derivative).coeff k =
      ((k : ℚ) + 1) * (k : ℚ) * q.coeff (k + 1) - (k : ℚ) * ((k : ℚ) - 1) * q.coeff k := by
    have hsplit : X * (1 - X) * q.derivative.derivative =
        X * q.derivative.derivative - X * (X * q.derivative.derivative) := by ring
    rw [hsplit, coeff_sub]
    cases k with
    | zero => simp
    | succ m =>
      cases m with
      | zero => simp [coeff_derivative]; ring
      | succ r => simp [coeff_derivative]; push_cast; ring
  have h2 : ((C (-2 * (n : ℚ)) + C (2 * (n : ℚ) - 4 / 3) * X) * q.derivative).coeff k =
      (-2 * (n : ℚ)) * ((k : ℚ) + 1) * q.coeff (k + 1) + (2 * (n : ℚ) - 4 / 3) * (k : ℚ) * q.coeff k := by
    rw [add_mul, coeff_add, coeff_C_mul, mul_assoc (C (2 * (n : ℚ) - 4 / 3)), coeff_C_mul, coeff_X_mul_eq, coeff_derivative]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, coeff_derivative]
      push_cast
      ring
  rw [coeff_sub, coeff_add, h1, h2, coeff_C_mul]
  ring
lemma choose_shift_identity (n k : ℕ) (hk : k < n) :
    ((2 * n - k : ℕ) : ℚ) * (Nat.choose (2 * n - (k + 1)) n : ℚ) =
      ((n - k : ℕ) : ℚ) * (Nat.choose (2 * n - k) n : ℚ) := by
  have h1 : 2 * n - k = (2 * n - (k + 1)) + 1 := by omega
  have h2 : (2 * n - k) * Nat.choose (2 * n - (k + 1)) n = (2 * n - k - n) * Nat.choose (2 * n - k) n := by
    have hbase2 : (2 * n - (k + 1) + 1) * Nat.choose (2 * n - (k + 1)) n =
        (2 * n - (k + 1) + 1 - n) * Nat.choose (2 * n - (k + 1) + 1) n := by
      set m := 2 * n - (k + 1)
      have hmn : n ≤ m := by omega
      have hsub1 : m + 1 - n = (m - n) + 1 := by omega
      have hf1 := Nat.choose_mul_factorial_mul_factorial hmn
      have hf2 := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ m + 1)
      have hfact_m : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
      have hfact_sub : (m + 1 - n).factorial = (m + 1 - n) * (m - n).factorial := by
        rw [hsub1, Nat.factorial_succ]
      have hpos : 0 < n.factorial * (m - n).factorial := by positivity
      apply Nat.eq_of_mul_eq_mul_right hpos
      calc (m + 1) * m.choose n * (n.factorial * (m - n).factorial)
          = (m + 1) * (m.choose n * n.factorial * (m - n).factorial) := by ring
        _ = (m + 1) * m.factorial := by rw [hf1]
        _ = (m + 1).factorial := hfact_m.symm
        _ = (m + 1).choose n * n.factorial * (m + 1 - n).factorial := hf2.symm
        _ = (m + 1).choose n * n.factorial * ((m + 1 - n) * (m - n).factorial) := by rw [hfact_sub]
        _ = (m + 1 - n) * (m + 1).choose n * (n.factorial * (m - n).factorial) := by ring
    rw [← h1] at hbase2
    exact hbase2
  have hsub : 2 * n - k - n = n - k := by omega
  rw [hsub] at h2
  exact_mod_cast h2
lemma L_op_polyP_eq_zero (n : ℕ) : L_op n (polyP n) = 0 := by
  ext k
  rw [coeff_L_op, coeff_zero]
  by_cases hk : k < n
  · rw [coeff_polyP, if_pos (by omega), coeff_polyP, if_pos (by omega), genBinom_succ, pow_succ]
    have hch := choose_shift_identity n k hk
    have hsub1 : ((2 * n - k : ℕ) : ℚ) = 2 * (n : ℚ) - (k : ℚ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hsub2 : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := by
      rw [Nat.cast_sub (by omega)]
    rw [hsub1, hsub2] at hch
    have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hk1' : ((k : ℚ) + 1) ≠ 0 := by positivity
    calc ((k : ℚ) + 1) * ((k : ℚ) - 2 * (n : ℚ)) *
          (genBinom ((n : ℚ) + 1 / 3) k * ((n : ℚ) + 1 / 3 - (k : ℚ)) / ((k + 1 : ℕ) : ℚ) *
            (Nat.choose (2 * n - (k + 1)) n : ℚ) * ((-1 : ℚ) ^ k * -1)) -
          ((k : ℚ) - (n : ℚ)) * ((k : ℚ) - (n : ℚ) - 1 / 3) *
          (genBinom ((n : ℚ) + 1 / 3) k * (Nat.choose (2 * n - k) n : ℚ) * (-1 : ℚ) ^ k)
        = genBinom ((n : ℚ) + 1 / 3) k * (-1 : ℚ) ^ k * ((n : ℚ) + 1 / 3 - (k : ℚ)) *
          ((2 * (n : ℚ) - (k : ℚ)) * (Nat.choose (2 * n - (k + 1)) n : ℚ) -
            ((n : ℚ) - (k : ℚ)) * (Nat.choose (2 * n - k) n : ℚ)) := by
            push_cast; field_simp; ring
      _ = 0 := by rw [hch, sub_self, mul_zero]
  · by_cases hkn : k = n
    · subst hkn
      rw [coeff_polyP, if_neg (by omega), coeff_polyP, if_pos (le_refl _)]
      ring
    · rw [coeff_polyP, if_neg (by omega), coeff_polyP, if_neg (by omega)]
      ring
lemma L_op_Q_polyQ_eq_zero (n : ℕ) : L_op_Q n (polyQ n) = 0 := by
  ext k
  rw [coeff_L_op_Q, coeff_zero]
  by_cases hk : k < n
  · rw [coeff_polyQ, if_pos (by omega), coeff_polyQ, if_pos (by omega), genBinom_succ, pow_succ]
    have hch := choose_shift_identity n k hk
    have hsub1 : ((2 * n - k : ℕ) : ℚ) = 2 * (n : ℚ) - (k : ℚ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hsub2 : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := by
      rw [Nat.cast_sub (by omega)]
    rw [hsub1, hsub2] at hch
    have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hk1' : ((k : ℚ) + 1) ≠ 0 := by positivity
    calc ((k : ℚ) + 1) * ((k : ℚ) - 2 * (n : ℚ)) *
          (genBinom ((n : ℚ) - 1 / 3) k * ((n : ℚ) - 1 / 3 - (k : ℚ)) / ((k + 1 : ℕ) : ℚ) *
            (Nat.choose (2 * n - (k + 1)) n : ℚ) * ((-1 : ℚ) ^ k * -1)) -
          ((k : ℚ) - (n : ℚ)) * ((k : ℚ) - (n : ℚ) + 1 / 3) *
          (genBinom ((n : ℚ) - 1 / 3) k * (Nat.choose (2 * n - k) n : ℚ) * (-1 : ℚ) ^ k)
        = genBinom ((n : ℚ) - 1 / 3) k * (-1 : ℚ) ^ k * ((n : ℚ) - 1 / 3 - (k : ℚ)) *
          ((2 * (n : ℚ) - (k : ℚ)) * (Nat.choose (2 * n - (k + 1)) n : ℚ) -
            ((n : ℚ) - (k : ℚ)) * (Nat.choose (2 * n - k) n : ℚ)) := by
            push_cast; field_simp; ring
      _ = 0 := by rw [hch, sub_self, mul_zero]
  · by_cases hkn : k = n
    · subst hkn
      rw [coeff_polyQ, if_neg (by omega), coeff_polyQ, if_pos (le_refl _)]
      ring
    · rw [coeff_polyQ, if_neg (by omega), coeff_polyQ, if_neg (by omega)]
      ring
lemma three_mul_L_op_mul (n : ℕ) (S Q : Polynomial ℚ) :
    let E1 := C (3 : ℚ) * (1 - X) * S.derivative + S
    C (3 : ℚ) * L_op n (S * Q) =
      C (3 : ℚ) * S * L_op_Q n Q + X * Q * E1.derivative +
        C (2 : ℚ) * (X * Q.derivative - C (n : ℚ) * Q) * E1 := by
  intro E1
  have hE1' : E1.derivative = C (3 : ℚ) * (1 - X) * S.derivative.derivative - C (2 : ℚ) * S.derivative := by
    dsimp [E1]
    simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_sub, derivative_one, derivative_X, zero_sub]
    simp only [map_ofNat]
    ring
  have hSQ' : (S * Q).derivative = S.derivative * Q + S * Q.derivative := derivative_mul
  have hSQ'' : (S * Q).derivative.derivative =
      S.derivative.derivative * Q + C (2 : ℚ) * S.derivative * Q.derivative + S * Q.derivative.derivative := by
    rw [hSQ', derivative_add, derivative_mul, derivative_mul]
    simp only [map_ofNat]
    ring
  unfold L_op L_op_Q
  rw [hSQ'', hSQ', hE1']
  dsimp [E1]
  have hC3a : C (3 : ℚ) * C (2 * (n : ℚ) - 2 / 3) = C (6 * (n : ℚ) - 2) := by
    rw [← map_mul]; congr 1; ring
  have hC3b : C (3 : ℚ) * C (2 * (n : ℚ) - 4 / 3) = C (6 * (n : ℚ) - 4) := by
    rw [← map_mul]; congr 1; ring
  have hC3c : C (3 : ℚ) * C ((n : ℚ) * ((n : ℚ) + 1 / 3)) = C (3 * (n : ℚ) ^ 2 + (n : ℚ)) := by
    rw [← map_mul]; congr 1; ring
  have hC3d : C (3 : ℚ) * C ((n : ℚ) * ((n : ℚ) - 1 / 3)) = C (3 * (n : ℚ) ^ 2 - (n : ℚ)) := by
    rw [← map_mul]; congr 1; ring
  have h1 : C (2 * (n : ℚ) - 2 / 3) = C (2 * (n : ℚ)) - C (2 / 3 : ℚ) := map_sub _ _ _
  have h2 : C (2 * (n : ℚ) - 4 / 3) = C (2 * (n : ℚ)) - C (4 / 3 : ℚ) := map_sub _ _ _
  have h3 : C (-2 * (n : ℚ)) = -(2 : Polynomial ℚ) * C (n : ℚ) := by simp [map_neg, map_mul, map_ofNat]
  have h4 : C (2 * (n : ℚ)) = (2 : Polynomial ℚ) * C (n : ℚ) := by simp [map_mul, map_ofNat]
  have h5 : C (3 : ℚ) * C (2 / 3 : ℚ) = 2 := by
    rw [← map_mul, show (3 : ℚ) * (2 / 3) = 2 by norm_num, map_ofNat]
  have h6 : C (3 : ℚ) * C (4 / 3 : ℚ) = 4 := by
    rw [← map_mul, show (3 : ℚ) * (4 / 3) = 4 by norm_num, map_ofNat]
  have h7 : C (3 : ℚ) * C ((n : ℚ) * ((n : ℚ) + 1 / 3)) = 3 * C (n : ℚ) ^ 2 + C (n : ℚ) := by
    rw [hC3c]; simp [map_add, map_mul, map_pow, map_ofNat]
  have h8 : C (3 : ℚ) * C ((n : ℚ) * ((n : ℚ) - 1 / 3)) = 3 * C (n : ℚ) ^ 2 - C (n : ℚ) := by
    rw [hC3d]; simp [map_sub, map_mul, map_pow, map_ofNat]
  have h9 : C (3 : ℚ) = 3 := map_ofNat C 3
  have h10 : C (2 : ℚ) = 2 := map_ofNat C 2
  have h11 : C (3 : ℚ) * (C (2 * (n : ℚ) - 2 / 3) * X) = (6 * C (n : ℚ) - 2) * X := by
    rw [← mul_assoc, hC3a]; simp [map_sub, map_mul, map_ofNat]
  have h12 : C (3 : ℚ) * (C (2 * (n : ℚ) - 4 / 3) * X) = (6 * C (n : ℚ) - 4) * X := by
    rw [← mul_assoc, hC3b]; simp [map_sub, map_mul, map_ofNat]
  calc C (3 : ℚ) *
        (X * (1 - X) * (S.derivative.derivative * Q + C 2 * S.derivative * Q.derivative + S * Q.derivative.derivative) +
          (C (-2 * ↑n) + C (2 * ↑n - 2 / 3) * X) * (S.derivative * Q + S * Q.derivative) -
          C (↑n * (↑n + 1 / 3)) * (S * Q))
      = C 3 * (X * (1 - X) * (S.derivative.derivative * Q + C 2 * S.derivative * Q.derivative + S * Q.derivative.derivative)) +
        (C 3 * C (-2 * ↑n) + C 3 * (C (2 * ↑n - 2 / 3) * X)) * (S.derivative * Q + S * Q.derivative) -
        (C 3 * C (↑n * (↑n + 1 / 3))) * (S * Q) := by ring
    _ = 3 * (X * (1 - X) * (S.derivative.derivative * Q + 2 * S.derivative * Q.derivative + S * Q.derivative.derivative)) +
        (3 * (-(2 : Polynomial ℚ) * C (n : ℚ)) + (6 * C (n : ℚ) - 2) * X) * (S.derivative * Q + S * Q.derivative) -
        (3 * C (n : ℚ) ^ 2 + C (n : ℚ)) * (S * Q) := by rw [h11, h7, h3, h9, h10]
    _ = 3 * S * (X * (1 - X) * Q.derivative.derivative) +
        S * (3 * (-(2 : Polynomial ℚ) * C (n : ℚ)) + (6 * C (n : ℚ) - 4) * X) * Q.derivative -
        S * (3 * C (n : ℚ) ^ 2 - C (n : ℚ)) * Q +
        X * Q * (3 * (1 - X) * S.derivative.derivative - 2 * S.derivative) +
        2 * (X * Q.derivative - C (n : ℚ) * Q) * (3 * (1 - X) * S.derivative + S) := by ring
    _ = C 3 * S *
        (X * (1 - X) * Q.derivative.derivative + (C (-2 * ↑n) + C (2 * ↑n - 4 / 3) * X) * Q.derivative -
          C (↑n * (↑n - 1 / 3)) * Q) +
        X * Q * (C 3 * (1 - X) * S.derivative.derivative - C 2 * S.derivative) +
        C 2 * (X * Q.derivative - C ↑n * Q) * (C 3 * (1 - X) * S.derivative + S) := by
          rw [← h12, ← h8, ← h3, ← h9, ← h10]; ring
lemma pSubSQ0 (n : ℕ) :
    ∀ k ≤ 2 * n, (polyP n - polyS (2 * n) * polyQ n).coeff k = 0 := by
  set R := polyP n - polyS (2 * n) * polyQ n
  have hLR : ∀ k < 2 * n, (L_op n R).coeff k = 0 := by
    intro k hk
    have hlin : L_op n R = L_op n (polyP n) - L_op n (polyS (2 * n) * polyQ n) := by
      unfold L_op
      dsimp [R]
      simp only [derivative_sub]
      ring
    rw [hlin, L_op_polyP_eq_zero, zero_sub, coeff_neg]
    suffices h0 : (C (3 : ℚ) * L_op n (polyS (2 * n) * polyQ n)).coeff k = 0 by
      rw [coeff_C_mul] at h0
      linarith
    rw [three_mul_L_op_mul, L_op_Q_polyQ_eq_zero, mul_zero, zero_add]
    set E1 := C (3 : ℚ) * (1 - X) * (polyS (2 * n)).derivative + polyS (2 * n)
    have hE1 : ∀ j < 2 * n, E1.coeff j = 0 := polyS_ode (2 * n)
    have hXE1' : ∀ j < 2 * n, (X * E1.derivative).coeff j = 0 := by
      intro j hj
      rw [coeff_X_mul_eq]
      cases j with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, coeff_derivative]
        rw [hE1 (m + 1) (by omega), zero_mul]
    rw [coeff_add]
    have ht1 : (X * polyQ n * E1.derivative).coeff k = 0 := by
      have : X * polyQ n * E1.derivative = polyQ n * (X * E1.derivative) := by ring
      rw [this]
      exact coeff_mul_eq_zero_of_lt hXE1' k hk
    have ht2 : (C (2 : ℚ) * (X * (polyQ n).derivative - C (n : ℚ) * polyQ n) * E1).coeff k = 0 :=
      coeff_mul_eq_zero_of_lt hE1 k hk
    rw [ht1, ht2, add_zero]
  intro k hk
  induction k with
  | zero =>
    dsimp [R]
    rw [coeff_sub, mul_coeff_zero, coeff_polyP, coeff_polyS, coeff_polyQ]
    simp
  | succ k ih =>
    have h0 := hLR k (by omega)
    rw [coeff_L_op, ih (by omega), mul_zero, sub_zero] at h0
    have hne1 : ((k : ℚ) + 1) ≠ 0 := by positivity
    have hne2 : ((k : ℚ) - 2 * (n : ℚ)) ≠ 0 := by
      have : (k : ℚ) < 2 * (n : ℚ) := by exact_mod_cast (show k < 2 * n by omega)
      linarith
    rcases mul_eq_zero.1 h0 with h12 | hR
    · rcases mul_eq_zero.1 h12 with h1 | h2
      · exact absurd h1 hne1
      · exact absurd h2 hne2
    · exact hR
lemma genBinom_succ_succ (α : ℚ) (n : ℕ) :
    genBinom (α + 1) (n + 1) = (α + 1) / ((n + 1 : ℕ) : ℚ) * genBinom α n := by
  induction n with
  | zero =>
    simp [genBinom]
  | succ k ih =>
    rw [genBinom_succ, ih, genBinom_succ]
    have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hk2 : ((k + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
lemma genBinom_nat_add_third_pos (n : ℕ) : 0 < genBinom ((n : ℚ) + 1 / 3) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ((n + 1 : ℕ) : ℚ) + 1 / 3 = ((n : ℚ) + 1 / 3) + 1 := by push_cast; ring
    rw [h1, genBinom_succ_succ]
    positivity
lemma genBinom_nat_sub_third_pos (n : ℕ) : 0 < genBinom ((n : ℚ) - 1 / 3) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ((n + 1 : ℕ) : ℚ) - 1 / 3 = ((n : ℚ) - 1 / 3) + 1 := by push_cast; ring
    rw [h1, genBinom_succ_succ]
    have hpos : (0 : ℚ) < (n : ℚ) - 1 / 3 + 1 := by linarith [Nat.cast_nonneg (α := ℚ) n]
    positivity
lemma polyS_sub_coeff_eq_zero (n : ℕ) :
    ∀ k ≤ 2 * n, (polyS (2 * (n + 1)) - polyS (2 * n)).coeff k = 0 := by
  intro k hk
  rw [coeff_sub, coeff_polyS, coeff_polyS, if_pos (by omega), if_pos hk, sub_self]
lemma wronskian_eq_monomial (n : ℕ) :
    ∃ c : ℚ, 0 < c ∧
      polyP n * polyQ (n + 1) - polyP (n + 1) * polyQ n = C c * X ^ (2 * n + 1) := by
  set W := polyP n * polyQ (n + 1) - polyP (n + 1) * polyQ n
  have hdeg : W.natDegree ≤ 2 * n + 1 := by
    refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
    · refine le_trans (natDegree_mul_le) ?_
      have := natDegree_polyP_le n
      have := natDegree_polyQ_le (n + 1)
      omega
    · refine le_trans (natDegree_mul_le) ?_
      have := natDegree_polyP_le (n + 1)
      have := natDegree_polyQ_le n
      omega
  have hlow : ∀ k < 2 * n + 1, W.coeff k = 0 := by
    intro k hk
    have hdecomp : W =
        (polyP n - polyS (2 * n) * polyQ n) * polyQ (n + 1) -
        (polyP (n + 1) - polyS (2 * (n + 1)) * polyQ (n + 1)) * polyQ n -
        (polyS (2 * (n + 1)) - polyS (2 * n)) * (polyQ n * polyQ (n + 1)) := by
      dsimp [W]; ring
    rw [hdecomp, coeff_sub, coeff_sub]
    have ht1 : ((polyP n - polyS (2 * n) * polyQ n) * polyQ (n + 1)).coeff k = 0 := by
      rw [mul_comm]
      exact coeff_mul_eq_zero_of_lt (fun j hj => pSubSQ0 n j (by omega)) k hk
    have ht2 : ((polyP (n + 1) - polyS (2 * (n + 1)) * polyQ (n + 1)) * polyQ n).coeff k = 0 := by
      rw [mul_comm]
      exact coeff_mul_eq_zero_of_lt (fun j hj => pSubSQ0 (n + 1) j (by omega)) k hk
    have ht3 : ((polyS (2 * (n + 1)) - polyS (2 * n)) * (polyQ n * polyQ (n + 1))).coeff k = 0 := by
      rw [mul_comm]
      exact coeff_mul_eq_zero_of_lt (fun j hj => polyS_sub_coeff_eq_zero n j (by omega)) k hk
    rw [ht1, ht2, ht3]
    ring
  have htop : W.coeff (2 * n + 1) =
      (2 : ℚ) / (3 * ((n + 1 : ℕ) : ℚ)) *
        genBinom ((n : ℚ) + 1 / 3) n * genBinom ((n : ℚ) - 1 / 3) n := by
    dsimp [W]
    rw [coeff_sub, coeff_mul, coeff_mul]
    have hsum1 : ∑ x ∈ natAnti (2 * n + 1), (polyP n).coeff x.1 * (polyQ (n + 1)).coeff x.2 =
        (polyP n).coeff n * (polyQ (n + 1)).coeff (n + 1) := by
      rw [Finset.sum_eq_single (n, n + 1)]
      · intro b hb hne
        rw [memNatAnti] at hb
        by_cases h1 : b.1 ≤ n
        · have hne1 : b.1 ≠ n := fun h => hne (Prod.ext h (by omega))
          have h2 : n + 1 < b.2 := by omega
          rw [coeff_polyQ, if_neg (by omega), mul_zero]
        · rw [coeff_polyP, if_neg h1, zero_mul]
      · intro h; exfalso; exact h (memNatAnti.2 (by omega))
    have hsum2 : ∑ x ∈ natAnti (2 * n + 1), (polyP (n + 1)).coeff x.1 * (polyQ n).coeff x.2 =
        (polyP (n + 1)).coeff (n + 1) * (polyQ n).coeff n := by
      rw [Finset.sum_eq_single (n + 1, n)]
      · intro b hb hne
        rw [memNatAnti] at hb
        by_cases h1 : b.1 ≤ n + 1
        · have hne1 : b.1 ≠ n + 1 := fun h => hne (Prod.ext h (by omega))
          have h2 : n < b.2 := by omega
          rw [coeff_polyQ, if_neg (by omega), mul_zero]
        · rw [coeff_polyP, if_neg h1, zero_mul]
      · intro h; exfalso; exact h (memNatAnti.2 (by omega))
    rw [hsum1, hsum2, coeff_polyP, if_pos (le_refl _), coeff_polyQ, if_pos (le_refl _),
      coeff_polyP, if_pos (le_refl _), coeff_polyQ, if_pos (le_refl _)]
    have hc1 : 2 * n - n = n := by omega
    have hc2 : 2 * (n + 1) - (n + 1) = n + 1 := by omega
    rw [hc1, hc2, Nat.choose_self, Nat.choose_self]
    have hp1 : ((n + 1 : ℕ) : ℚ) + 1 / 3 = ((n : ℚ) + 1 / 3) + 1 := by push_cast; ring
    have hq1 : ((n + 1 : ℕ) : ℚ) - 1 / 3 = ((n : ℚ) - 1 / 3) + 1 := by push_cast; ring
    rw [hp1, hq1, genBinom_succ_succ, genBinom_succ_succ]
    have hpow : (-1 : ℚ) ^ n * (-1 : ℚ) ^ (n + 1) = -1 := by
      rw [← pow_add, show n + (n + 1) = 2 * n + 1 by omega, pow_succ, pow_mul]
      norm_num
    have hpow2 : (-1 : ℚ) ^ (n + 1) * (-1 : ℚ) ^ n = -1 := by rw [mul_comm, hpow]
    have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast
    calc genBinom ((n : ℚ) + 1 / 3) n * 1 * (-1 : ℚ) ^ n *
          (((n : ℚ) - 1 / 3 + 1) / ((n : ℚ) + 1) * genBinom ((n : ℚ) - 1 / 3) n * 1 * (-1 : ℚ) ^ (n + 1)) -
        (((n : ℚ) + 1 / 3 + 1) / ((n : ℚ) + 1) * genBinom ((n : ℚ) + 1 / 3) n * 1 * (-1 : ℚ) ^ (n + 1)) *
          (genBinom ((n : ℚ) - 1 / 3) n * 1 * (-1 : ℚ) ^ n)
        = ((-1 : ℚ) ^ n * (-1 : ℚ) ^ (n + 1)) *
          genBinom ((n : ℚ) + 1 / 3) n * genBinom ((n : ℚ) - 1 / 3) n *
          (((n : ℚ) - 1 / 3 + 1) / ((n : ℚ) + 1) - ((n : ℚ) + 1 / 3 + 1) / ((n : ℚ) + 1)) := by ring
      _ = 2 / (3 * ((n : ℚ) + 1)) * genBinom ((n : ℚ) + 1 / 3) n * genBinom ((n : ℚ) - 1 / 3) n := by
          rw [hpow]; field_simp; ring
  refine ⟨W.coeff (2 * n + 1), ?_, ?_⟩
  · rw [htop]
    have h1 := genBinom_nat_add_third_pos n
    have h2 := genBinom_nat_sub_third_pos n
    positivity
  · ext k
    rw [coeff_C_mul_X_pow]
    split_ifs with hk
    · subst hk; rfl
    · by_cases hlt : k < 2 * n + 1
      · exact hlow k hlt
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
lemma exists_pair_eval_ne_zero (n : ℕ) (p_val q_val : ℤ) (hq : q_val ≠ 0) (z : ℚ) (hz : z ≠ 0) :
    (q_val : ℚ) * (polyP n).eval z - (p_val : ℚ) * (polyQ n).eval z ≠ 0 ∨
    (q_val : ℚ) * (polyP (n + 1)).eval z - (p_val : ℚ) * (polyQ (n + 1)).eval z ≠ 0 := by
  by_contra h
  push_neg at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨c, hcpos, hW⟩ := wronskian_eq_monomial n
  have hev := congrArg (Polynomial.eval z) hW
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] at hev
  have hzero : (q_val : ℚ) * (c * z ^ (2 * n + 1)) = 0 := by
    rw [← hev]
    calc (q_val : ℚ) * ((polyP n).eval z * (polyQ (n + 1)).eval z -
          (polyP (n + 1)).eval z * (polyQ n).eval z)
        = ((q_val : ℚ) * (polyP n).eval z - (p_val : ℚ) * (polyQ n).eval z) * (polyQ (n + 1)).eval z -
          ((q_val : ℚ) * (polyP (n + 1)).eval z - (p_val : ℚ) * (polyQ (n + 1)).eval z) * (polyQ n).eval z := by ring
      _ = 0 := by rw [h1, h2]; ring
  have hq' : (q_val : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  have hcz : c * z ^ (2 * n + 1) ≠ 0 := mul_ne_zero hcpos.ne' (pow_ne_zero _ hz)
  exact mul_ne_zero hq' hcz hzero
noncomputable def polyR (n : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range n, C ((polyP n - polyS (2 * n) * polyQ n).coeff (2 * n + 1 + j)) * X ^ j
noncomputable def polyU (n : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (4 * n), C (((polyS (2 * n)) ^ 3 - (1 - X)).coeff (2 * n + 1 + j)) * X ^ j
lemma coeff_polyR (n j : ℕ) :
    (polyR n).coeff j = if j < n then (polyP n - polyS (2 * n) * polyQ n).coeff (2 * n + 1 + j) else 0 := by
  unfold polyR
  rw [finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exfalso; exact h (Finset.mem_range.2 hj)
  · apply Finset.sum_eq_zero
    intro b hb
    have : j ≠ b := by rw [Finset.mem_range] at hb; omega
    simp [this]
lemma coeff_polyU (n j : ℕ) :
    (polyU n).coeff j = if j < 4 * n then ((polyS (2 * n)) ^ 3 - (1 - X)).coeff (2 * n + 1 + j) else 0 := by
  unfold polyU
  rw [finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exfalso; exact h (Finset.mem_range.2 hj)
  · apply Finset.sum_eq_zero
    intro b hb
    have : j ≠ b := by rw [Finset.mem_range] at hb; omega
    simp [this]
lemma polyP_sub_SQ_eq (n : ℕ) (hn : 1 ≤ n) :
    polyP n - polyS (2 * n) * polyQ n = X ^ (2 * n + 1) * polyR n := by
  ext k
  rw [coeff_X_pow_mul']
  split_ifs with hk
  · rw [coeff_polyR]
    split_ifs with hlt
    · congr 1; omega
    · apply coeff_eq_zero_of_natDegree_lt
      have hdeg1 := natDegree_polyP_le n
      have hdeg2 : (polyS (2 * n) * polyQ n).natDegree ≤ 3 * n := by
        refine le_trans natDegree_mul_le ?_
        have := natDegree_polyS_le (2 * n)
        have := natDegree_polyQ_le n
        omega
      have hdeg : (polyP n - polyS (2 * n) * polyQ n).natDegree ≤ 3 * n :=
        le_trans (natDegree_sub_le _ _) (max_le (by omega) hdeg2)
      omega
  · exact pSubSQ0 n k (by omega)
lemma polyS_cube_sub_eq (n : ℕ) (hn : 1 ≤ n) :
    (polyS (2 * n)) ^ 3 - (1 - X) = X ^ (2 * n + 1) * polyU n := by
  ext k
  rw [coeff_X_pow_mul']
  split_ifs with hk
  · rw [coeff_polyU]
    split_ifs with hlt
    · congr 1; omega
    · apply coeff_eq_zero_of_natDegree_lt
      have hdegS := natDegree_polyS_le (2 * n)
      have hdeg1 : ((polyS (2 * n)) ^ 3).natDegree ≤ 6 * n := by
        refine le_trans (natDegree_pow_le) ?_
        omega
      have hdeg2 : (1 - X : Polynomial ℚ).natDegree ≤ 1 := by
        refine le_trans (natDegree_sub_le _ _) (max_le (by simp) (by simp))
      have hdeg : ((polyS (2 * n)) ^ 3 - (1 - X)).natDegree ≤ 6 * n :=
        le_trans (natDegree_sub_le _ _) (max_le hdeg1 (by omega))
      omega
  · exact sCubSub0 (2 * n) k (by omega)
def HasThreeDenom (e : ℕ) (p : Polynomial ℚ) : Prop :=
  ∀ k : ℕ, ∃ z : ℤ, (z : ℚ) = (3 : ℚ) ^ e * p.coeff k
lemma hasThreeDenom_mono {e1 e2 : ℕ} {p : Polynomial ℚ} (hle : e1 ≤ e2)
    (hp : HasThreeDenom e1 p) : HasThreeDenom e2 p := by
  intro k
  obtain ⟨z, hz⟩ := hp k
  refine ⟨(3 : ℤ) ^ (e2 - e1) * z, ?_⟩
  push_cast
  rw [hz, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
lemma hasThreeDenom_sub {e : ℕ} {p q : Polynomial ℚ}
    (hp : HasThreeDenom e p) (hq : HasThreeDenom e q) : HasThreeDenom e (p - q) := by
  intro k
  obtain ⟨zp, hzp⟩ := hp k
  obtain ⟨zq, hzq⟩ := hq k
  refine ⟨zp - zq, ?_⟩
  rw [coeff_sub, mul_sub, ← hzp, ← hzq]
  push_cast
  rfl
lemma hasThreeDenom_mul {e1 e2 : ℕ} {p q : Polynomial ℚ}
    (hp : HasThreeDenom e1 p) (hq : HasThreeDenom e2 q) : HasThreeDenom (e1 + e2) (p * q) := by
  intro k
  choose zp hzp using hp
  choose zq hzq using hq
  refine ⟨∑ x ∈ natAnti k, zp x.1 * zq x.2, ?_⟩
  rw [coeff_mul, Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  rw [hzp x.1, hzq x.2, pow_add]
  ring
lemma hasThreeDenom_polyP (n : ℕ) : HasThreeDenom (2 * n) (polyP n) := by
  intro k
  rw [coeff_polyP]
  split_ifs with hk
  · have harg : ((n : ℚ) + 1 / 3) = (((3 * (n : ℤ) + 1 : ℤ) : ℚ) / 3) := by push_cast; ring
    obtain ⟨z, hz⟩ := three_pow_mul_genBinom_int (3 * (n : ℤ) + 1) k
    refine ⟨(3 : ℤ) ^ (2 * n - 2 * k) * z * (Nat.choose (2 * n - k) n : ℤ) * (-1 : ℤ) ^ k, ?_⟩
    push_cast
    rw [hz, ← harg]
    have hpow : (3 : ℚ) ^ (2 * n - 2 * k) * (3 : ℚ) ^ (2 * k) = (3 : ℚ) ^ (2 * n) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [← hpow]
    ring
  · exact ⟨0, by simp⟩
lemma hasThreeDenom_polyQ (n : ℕ) : HasThreeDenom (2 * n) (polyQ n) := by
  intro k
  rw [coeff_polyQ]
  split_ifs with hk
  · have harg : ((n : ℚ) - 1 / 3) = (((3 * (n : ℤ) - 1 : ℤ) : ℚ) / 3) := by push_cast; ring
    obtain ⟨z, hz⟩ := three_pow_mul_genBinom_int (3 * (n : ℤ) - 1) k
    refine ⟨(3 : ℤ) ^ (2 * n - 2 * k) * z * (Nat.choose (2 * n - k) n : ℤ) * (-1 : ℤ) ^ k, ?_⟩
    push_cast
    rw [hz, ← harg]
    have hpow : (3 : ℚ) ^ (2 * n - 2 * k) * (3 : ℚ) ^ (2 * k) = (3 : ℚ) ^ (2 * n) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [← hpow]
    ring
  · exact ⟨0, by simp⟩
lemma hasThreeDenom_polyS (n : ℕ) : HasThreeDenom (4 * n) (polyS (2 * n)) := by
  intro k
  rw [coeff_polyS]
  split_ifs with hk
  · have harg : (1 / 3 : ℚ) = (((1 : ℤ) : ℚ) / 3) := by norm_num
    rw [harg]
    obtain ⟨z, hz⟩ := three_pow_mul_genBinom_int 1 k
    refine ⟨(3 : ℤ) ^ (4 * n - 2 * k) * z * (-1 : ℤ) ^ k, ?_⟩
    push_cast
    rw [hz]
    have hpow : (3 : ℚ) ^ (4 * n - 2 * k) * (3 : ℚ) ^ (2 * k) = (3 : ℚ) ^ (4 * n) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    calc (3 : ℚ) ^ (4 * n - 2 * k) * ((3 : ℚ) ^ (2 * k) * genBinom ((1 : ℚ) / 3) k) * (-1 : ℚ) ^ k
        = ((3 : ℚ) ^ (4 * n - 2 * k) * (3 : ℚ) ^ (2 * k)) * (genBinom ((1 : ℚ) / 3) k * (-1 : ℚ) ^ k) := by ring
      _ = (3 : ℚ) ^ (4 * n) * (genBinom ((1 : ℚ) / 3) k * (-1 : ℚ) ^ k) := by rw [hpow]
  · exact ⟨0, by simp⟩
lemma hasThreeDenom_polyR (n : ℕ) : HasThreeDenom (6 * n) (polyR n) := by
  have hsub : HasThreeDenom (6 * n) (polyP n - polyS (2 * n) * polyQ n) := by
    apply hasThreeDenom_sub
    · exact hasThreeDenom_mono (by omega) (hasThreeDenom_polyP n)
    · have h := hasThreeDenom_mul (hasThreeDenom_polyS n) (hasThreeDenom_polyQ n)
      exact hasThreeDenom_mono (by omega) h
  intro j
  rw [coeff_polyR]
  split_ifs
  · exact hsub (2 * n + 1 + j)
  · exact ⟨0, by simp⟩
lemma hasThreeDenom_polyU (n : ℕ) : HasThreeDenom (12 * n) (polyU n) := by
  have hS3 : HasThreeDenom (12 * n) ((polyS (2 * n)) ^ 3) := by
    have h1 := hasThreeDenom_mul (hasThreeDenom_polyS n) (hasThreeDenom_polyS n)
    have h2 := hasThreeDenom_mul h1 (hasThreeDenom_polyS n)
    rw [show polyS (2 * n) ^ 3 = polyS (2 * n) * polyS (2 * n) * polyS (2 * n) by ring]
    exact hasThreeDenom_mono (by omega) h2
  have h1X : HasThreeDenom (12 * n) (1 - X) := by
    intro k
    have hc : (1 - X : Polynomial ℚ).coeff k = if k = 0 then 1 else if k = 1 then -1 else 0 := by
      cases k with
      | zero => simp
      | succ m =>
        cases m with
        | zero => simp [coeff_one, coeff_X]
        | succ r => simp [coeff_one, coeff_X]
    rw [hc]
    split_ifs
    · exact ⟨(3 : ℤ) ^ (12 * n), by push_cast; ring⟩
    · exact ⟨-(3 : ℤ) ^ (12 * n), by push_cast; ring⟩
    · exact ⟨0, by simp⟩
  have hsub := hasThreeDenom_sub hS3 h1X
  intro j
  rw [coeff_polyU]
  split_ifs
  · exact hsub (2 * n + 1 + j)
  · exact ⟨0, by simp⟩
lemma abs_coeff_polyS_le_one (N k : ℕ) : |(polyS N).coeff k| ≤ 1 := by
  rw [coeff_polyS]
  split_ifs
  · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    exact abs_genBinom_third_le_one k
  · simp
lemma abs_coeff_polyP_le (n k : ℕ) (hn : 1 ≤ n) : |(polyP n).coeff k| ≤ (16 : ℚ) ^ n := by
  rw [coeff_polyP]
  split_ifs with hk
  · rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    have h1 := absGBAdd n k hk
    have h2 : (Nat.choose (n + 1) k : ℚ) ≤ (2 : ℚ) ^ (n + 1) := by
      exact_mod_cast Nat.choose_le_two_pow (n + 1) k
    have h3 : (Nat.choose (2 * n - k) n : ℚ) ≤ (2 : ℚ) ^ (2 * n) := by
      have hle : Nat.choose (2 * n - k) n ≤ Nat.choose (2 * n) n :=
        Nat.choose_le_choose n (by omega)
      exact_mod_cast le_trans hle (Nat.choose_le_two_pow (2 * n) n)
    have habs : |(Nat.choose (2 * n - k) n : ℚ)| = (Nat.choose (2 * n - k) n : ℚ) :=
      abs_of_nonneg (by positivity)
    rw [habs]
    calc |genBinom ((n : ℚ) + 1 / 3) k| * (Nat.choose (2 * n - k) n : ℚ)
        ≤ (2 : ℚ) ^ (n + 1) * (2 : ℚ) ^ (2 * n) :=
          mul_le_mul (le_trans h1 h2) h3 (by positivity) (by positivity)
      _ = (2 : ℚ) ^ (3 * n + 1) := by rw [← pow_add]; congr 1; omega
      _ ≤ (2 : ℚ) ^ (4 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = (16 : ℚ) ^ n := by rw [show (16 : ℚ) = 2 ^ 4 by norm_num, ← pow_mul]
  · simp
lemma abs_coeff_polyQ_le (n k : ℕ) (hn : 1 ≤ n) : |(polyQ n).coeff k| ≤ (16 : ℚ) ^ n := by
  rw [coeff_polyQ]
  split_ifs with hk
  · rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    have h1 := absGBSub n k hk
    have h2 : (Nat.choose (n + 1) k : ℚ) ≤ (2 : ℚ) ^ (n + 1) := by
      exact_mod_cast Nat.choose_le_two_pow (n + 1) k
    have h3 : (Nat.choose (2 * n - k) n : ℚ) ≤ (2 : ℚ) ^ (2 * n) := by
      have hle : Nat.choose (2 * n - k) n ≤ Nat.choose (2 * n) n :=
        Nat.choose_le_choose n (by omega)
      exact_mod_cast le_trans hle (Nat.choose_le_two_pow (2 * n) n)
    have habs : |(Nat.choose (2 * n - k) n : ℚ)| = (Nat.choose (2 * n - k) n : ℚ) :=
      abs_of_nonneg (by positivity)
    rw [habs]
    calc |genBinom ((n : ℚ) - 1 / 3) k| * (Nat.choose (2 * n - k) n : ℚ)
        ≤ (2 : ℚ) ^ (n + 1) * (2 : ℚ) ^ (2 * n) :=
          mul_le_mul (le_trans h1 h2) h3 (by positivity) (by positivity)
      _ = (2 : ℚ) ^ (3 * n + 1) := by rw [← pow_add]; congr 1; omega
      _ ≤ (2 : ℚ) ^ (4 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = (16 : ℚ) ^ n := by rw [show (16 : ℚ) = 2 ^ 4 by norm_num, ← pow_mul]
  · simp
lemma abs_eval_le_of_coeff_bound {p : Polynomial ℚ} {d : ℕ} {M : ℚ}
    (hdeg : p.natDegree ≤ d) (hM : 0 ≤ M) (hc : ∀ k, |p.coeff k| ≤ M)
    {z : ℚ} (hz : |z| ≤ 1) :
    |p.eval z| ≤ ((d + 1 : ℕ) : ℚ) * M := by
  rw [eval_eq_sum_range' (by omega : p.natDegree < d + 1)]
  calc |∑ k ∈ Finset.range (d + 1), p.coeff k * z ^ k|
      ≤ ∑ k ∈ Finset.range (d + 1), |p.coeff k * z ^ k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range (d + 1), M := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul, abs_pow]
        have hzpow : |z| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) hz
        calc |p.coeff k| * |z| ^ k ≤ M * 1 := mul_le_mul (hc k) hzpow (by positivity) hM
          _ = M := mul_one _
    _ = ((d + 1 : ℕ) : ℚ) * M := by simp
lemma abs_homog_eval_le {p : Polynomial ℚ} {n : ℕ} {M : ℚ}
    (hdeg : p.natDegree ≤ n) (hM : 0 ≤ M) (hc : ∀ k, |p.coeff k| ≤ M)
    {N D : ℤ} (hD : D ≠ 0) {H : ℚ} (hHN : |(N : ℚ)| ≤ H) (hHD : |(D : ℚ)| ≤ H) :
    |(D : ℚ) ^ n * p.eval ((N : ℚ) / (D : ℚ))| ≤ ((n + 1 : ℕ) : ℚ) * M * H ^ n := by
  have hH0 : 0 ≤ H := le_trans (abs_nonneg _) hHD
  have hD0 : (D : ℚ) ≠ 0 := Int.cast_ne_zero.2 hD
  rw [eval_eq_sum_range' (by omega : p.natDegree < n + 1), Finset.mul_sum]
  calc |∑ k ∈ Finset.range (n + 1), (D : ℚ) ^ n * (p.coeff k * ((N : ℚ) / (D : ℚ)) ^ k)|
      ≤ ∑ k ∈ Finset.range (n + 1), |(D : ℚ) ^ n * (p.coeff k * ((N : ℚ) / (D : ℚ)) ^ k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range (n + 1), M * H ^ n := by
        apply Finset.sum_le_sum
        intro k hk
        rw [Finset.mem_range] at hk
        have hrew : (D : ℚ) ^ n * (p.coeff k * ((N : ℚ) / (D : ℚ)) ^ k) =
            p.coeff k * (D : ℚ) ^ (n - k) * (N : ℚ) ^ k := by
          rw [div_pow]
          have hpow : (D : ℚ) ^ n = (D : ℚ) ^ (n - k) * (D : ℚ) ^ k := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          rw [hpow]
          field_simp
        rw [hrew, abs_mul, abs_mul, abs_pow, abs_pow]
        have h1 : |(D : ℚ)| ^ (n - k) ≤ H ^ (n - k) := pow_le_pow_left₀ (abs_nonneg _) hHD _
        have h2 : |(N : ℚ)| ^ k ≤ H ^ k := pow_le_pow_left₀ (abs_nonneg _) hHN _
        calc |p.coeff k| * |(D : ℚ)| ^ (n - k) * |(N : ℚ)| ^ k
            ≤ M * H ^ (n - k) * H ^ k := by
              have ha := mul_le_mul (hc k) h1 (by positivity) hM
              exact mul_le_mul ha h2 (by positivity) (by positivity)
          _ = M * H ^ n := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
    _ = ((n + 1 : ℕ) : ℚ) * (M * H ^ n) := by simp
    _ = ((n + 1 : ℕ) : ℚ) * M * H ^ n := by ring
lemma polyS_eval_ge_two_thirds (N : ℕ) {z : ℚ} (hz : |z| ≤ 1 / 4) :
    (2 / 3 : ℚ) ≤ (polyS N).eval z := by
  rw [eval_eq_sum_range' (by have := natDegree_polyS_le N; omega : (polyS N).natDegree < N + 1)]
  rw [Finset.sum_range_succ']
  have h0 : (polyS N).coeff 0 * z ^ 0 = 1 := by simp [coeff_polyS]
  rw [h0]
  have htail : |∑ k ∈ Finset.range N, (polyS N).coeff (k + 1) * z ^ (k + 1)| ≤ 1 / 3 := by
    calc |∑ k ∈ Finset.range N, (polyS N).coeff (k + 1) * z ^ (k + 1)|
        ≤ ∑ k ∈ Finset.range N, |(polyS N).coeff (k + 1) * z ^ (k + 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range N, (1 / 4 : ℚ) ^ (k + 1) := by
          apply Finset.sum_le_sum
          intro k _
          rw [abs_mul, abs_pow]
          calc |(polyS N).coeff (k + 1)| * |z| ^ (k + 1)
              ≤ 1 * (1 / 4 : ℚ) ^ (k + 1) :=
                mul_le_mul (abs_coeff_polyS_le_one N (k + 1)) (pow_le_pow_left₀ (abs_nonneg _) hz _)
                  (by positivity) zero_le_one
            _ = (1 / 4 : ℚ) ^ (k + 1) := one_mul _
      _ ≤ 1 / 3 := by
          have hgeom : ∀ M : ℕ, ∑ k ∈ Finset.range M, (1 / 4 : ℚ) ^ (k + 1) =
              (1 / 3 : ℚ) * (1 - (1 / 4 : ℚ) ^ M) := by
            intro M
            induction M with
            | zero => simp
            | succ m ih =>
              rw [Finset.sum_range_succ, ih, pow_succ]
              ring
          rw [hgeom N]
          have : (0 : ℚ) ≤ (1 / 4 : ℚ) ^ N := by positivity
          linarith
  have := (abs_le.1 htail).1
  linarith
lemma nat_sq_le_eight_pow (n : ℕ) (hn : 1 ≤ n) : (n + 1) * (n + 2) ≤ 8 ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => decide
    | succ r =>
      have hih := ih (by omega)
      have h8 : 8 ^ (r + 2) = 8 * 8 ^ (r + 1) := by rw [pow_succ]; ring
      nlinarith
lemma abs_eval_polyR_le (n : ℕ) (hn : 1 ≤ n) {z : ℚ} (hz : |z| ≤ 1) :
    |(polyR n).eval z| ≤ (128 : ℚ) ^ n := by
  have hdeg : (polyR n).natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_polyR, if_neg (by omega)]
  have hc : ∀ j, |(polyR n).coeff j| ≤ ((n + 2 : ℕ) : ℚ) * (16 : ℚ) ^ n := by
    intro j
    rw [coeff_polyR]
    split_ifs with hj
    · rw [coeff_sub, coeff_mul]
      have hP := abs_coeff_polyP_le n (2 * n + 1 + j) hn
      have hSQ : |∑ x ∈ natAnti (2 * n + 1 + j), (polyS (2 * n)).coeff x.1 * (polyQ n).coeff x.2| ≤
          ((n + 1 : ℕ) : ℚ) * (16 : ℚ) ^ n := by
        have hsub : (natAnti (2 * n + 1 + j)).filter (fun x => x.2 ≤ n) ⊆
            (Finset.range (n + 1)).image (fun b => (2 * n + 1 + j - b, b)) := by
          intro x hx
          rw [Finset.mem_filter, memNatAnti] at hx
          rw [Finset.mem_image]
          exact ⟨x.2, Finset.mem_range.2 (by omega), by ext <;> dsimp <;> omega⟩
        calc |∑ x ∈ natAnti (2 * n + 1 + j), (polyS (2 * n)).coeff x.1 * (polyQ n).coeff x.2|
            ≤ ∑ x ∈ natAnti (2 * n + 1 + j), |(polyS (2 * n)).coeff x.1 * (polyQ n).coeff x.2| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ x ∈ (natAnti (2 * n + 1 + j)).filter (fun x => x.2 ≤ n),
                |(polyS (2 * n)).coeff x.1 * (polyQ n).coeff x.2| := by
              rw [Finset.sum_filter]
              apply Finset.sum_congr rfl
              intro x _
              split_ifs with hx2
              · rfl
              · rw [coeff_polyQ, if_neg hx2, mul_zero, abs_zero]
          _ ≤ ∑ _x ∈ (natAnti (2 * n + 1 + j)).filter (fun x => x.2 ≤ n), (16 : ℚ) ^ n := by
              apply Finset.sum_le_sum
              intro x _
              rw [abs_mul]
              calc |(polyS (2 * n)).coeff x.1| * |(polyQ n).coeff x.2|
                  ≤ 1 * (16 : ℚ) ^ n := mul_le_mul (abs_coeff_polyS_le_one _ _) (abs_coeff_polyQ_le n _ hn) (abs_nonneg _) zero_le_one
                _ = (16 : ℚ) ^ n := one_mul _
          _ ≤ ((n + 1 : ℕ) : ℚ) * (16 : ℚ) ^ n := by
              rw [Finset.sum_const, nsmul_eq_mul]
              have hcard : ((natAnti (2 * n + 1 + j)).filter (fun x => x.2 ≤ n)).card ≤ n + 1 := by
                calc _ ≤ ((Finset.range (n + 1)).image (fun b => (2 * n + 1 + j - b, b))).card :=
                      Finset.card_le_card hsub
                  _ ≤ (Finset.range (n + 1)).card := Finset.card_image_le
                  _ = n + 1 := Finset.card_range _
              have hcard' : (((natAnti (2 * n + 1 + j)).filter (fun x => x.2 ≤ n)).card : ℚ) ≤ ((n + 1 : ℕ) : ℚ) := by
                exact_mod_cast hcard
              gcongr
      calc |(polyP n).coeff (2 * n + 1 + j) -
            ∑ x ∈ natAnti (2 * n + 1 + j), (polyS (2 * n)).coeff x.1 * (polyQ n).coeff x.2|
          ≤ |(polyP n).coeff (2 * n + 1 + j)| +
            |∑ x ∈ natAnti (2 * n + 1 + j), (polyS (2 * n)).coeff x.1 * (polyQ n).coeff x.2| := abs_sub _ _
        _ ≤ (16 : ℚ) ^ n + ((n + 1 : ℕ) : ℚ) * (16 : ℚ) ^ n := add_le_add hP hSQ
        _ = ((n + 2 : ℕ) : ℚ) * (16 : ℚ) ^ n := by push_cast; ring
    · simp; positivity
  have hbase := abs_eval_le_of_coeff_bound hdeg (by positivity) hc hz
  have hpoly : ((n + 1 : ℕ) : ℚ) * ((n + 2 : ℕ) : ℚ) ≤ (8 : ℚ) ^ n := by
    exact_mod_cast nat_sq_le_eight_pow n hn
  calc |(polyR n).eval z|
      ≤ ((n + 1 : ℕ) : ℚ) * (((n + 2 : ℕ) : ℚ) * (16 : ℚ) ^ n) := hbase
    _ = (((n + 1 : ℕ) : ℚ) * ((n + 2 : ℕ) : ℚ)) * (16 : ℚ) ^ n := by ring
    _ ≤ (8 : ℚ) ^ n * (16 : ℚ) ^ n := by gcongr
    _ = (128 : ℚ) ^ n := by rw [← mul_pow]; norm_num
lemma absCMul {p q : Polynomial ℚ} {dp : ℕ} {Mp Mq : ℚ}
    (hdp : p.natDegree ≤ dp) (hMp : 0 ≤ Mp) (hMq : 0 ≤ Mq)
    (hp : ∀ k, |p.coeff k| ≤ Mp) (hq : ∀ k, |q.coeff k| ≤ Mq) (m : ℕ) :
    |(p * q).coeff m| ≤ ((dp + 1 : ℕ) : ℚ) * Mp * Mq := by
  rw [coeff_mul]
  have hsub : (natAnti m).filter (fun x => x.1 ≤ dp) ⊆
      (Finset.range (dp + 1)).image (fun a => (a, m - a)) := by
    intro x hx
    rw [Finset.mem_filter, memNatAnti] at hx
    rw [Finset.mem_image]
    exact ⟨x.1, Finset.mem_range.2 (by omega), by ext <;> dsimp <;> omega⟩
  calc |∑ x ∈ natAnti m, p.coeff x.1 * q.coeff x.2|
      ≤ ∑ x ∈ natAnti m, |p.coeff x.1 * q.coeff x.2| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x ∈ (natAnti m).filter (fun x => x.1 ≤ dp), |p.coeff x.1 * q.coeff x.2| := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro x _
        split_ifs with hx1
        · rfl
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < x.1), zero_mul, abs_zero]
    _ ≤ ∑ _x ∈ (natAnti m).filter (fun x => x.1 ≤ dp), Mp * Mq := by
        apply Finset.sum_le_sum
        intro x _
        rw [abs_mul]
        exact mul_le_mul (hp x.1) (hq x.2) (abs_nonneg _) hMp
    _ ≤ ((dp + 1 : ℕ) : ℚ) * (Mp * Mq) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : ((natAnti m).filter (fun x => x.1 ≤ dp)).card ≤ dp + 1 := by
          calc _ ≤ ((Finset.range (dp + 1)).image (fun a => (a, m - a))).card := Finset.card_le_card hsub
            _ ≤ (Finset.range (dp + 1)).card := Finset.card_image_le
            _ = dp + 1 := Finset.card_range _
        have hcard' : (((natAnti m).filter (fun x => x.1 ≤ dp)).card : ℚ) ≤ ((dp + 1 : ℕ) : ℚ) := by
          exact_mod_cast hcard
        gcongr
    _ = ((dp + 1 : ℕ) : ℚ) * Mp * Mq := by ring
lemma abs_eval_polyU_le (n : ℕ) (hn : 1 ≤ n) {z : ℚ} (hz : |z| ≤ 1) :
    |(polyU n).eval z| ≤ (128 : ℚ) ^ n := by
  have hdegU : (polyU n).natDegree ≤ 4 * n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_polyU, if_neg (by omega)]
  have hS2 : ∀ m, |((polyS (2 * n)) * (polyS (2 * n))).coeff m| ≤ ((2 * n + 1 : ℕ) : ℚ) := by
    intro m
    have := absCMul (natDegree_polyS_le (2 * n)) zero_le_one zero_le_one
      (abs_coeff_polyS_le_one (2 * n)) (abs_coeff_polyS_le_one (2 * n)) m
    simpa using this
  have hS3 : ∀ m, |((polyS (2 * n)) ^ 3).coeff m| ≤ ((2 * n + 1 : ℕ) : ℚ) ^ 2 := by
    intro m
    rw [show (polyS (2 * n)) ^ 3 = polyS (2 * n) * (polyS (2 * n) * polyS (2 * n)) by ring]
    have := absCMul (natDegree_polyS_le (2 * n)) zero_le_one (by positivity)
      (abs_coeff_polyS_le_one (2 * n)) hS2 m
    simpa [sq] using this
  have hcU : ∀ j, |(polyU n).coeff j| ≤ ((2 * n + 1 : ℕ) : ℚ) ^ 2 + 1 := by
    intro j
    rw [coeff_polyU]
    split_ifs with hj
    · rw [coeff_sub]
      have h1X : |(1 - X : Polynomial ℚ).coeff (2 * n + 1 + j)| ≤ 1 := by
        have hgt : 1 < 2 * n + 1 + j := by omega
        have h0 : (1 - X : Polynomial ℚ).coeff (2 * n + 1 + j) = 0 := by
          apply coeff_eq_zero_of_natDegree_lt
          have : (1 - X : Polynomial ℚ).natDegree ≤ 1 :=
            le_trans (natDegree_sub_le _ _) (max_le (by simp) (by simp))
          omega
        rw [h0, abs_zero]
        norm_num
      calc |((polyS (2 * n)) ^ 3).coeff (2 * n + 1 + j) - (1 - X : Polynomial ℚ).coeff (2 * n + 1 + j)|
          ≤ |((polyS (2 * n)) ^ 3).coeff (2 * n + 1 + j)| + |(1 - X : Polynomial ℚ).coeff (2 * n + 1 + j)| := abs_sub _ _
        _ ≤ ((2 * n + 1 : ℕ) : ℚ) ^ 2 + 1 := add_le_add (hS3 _) h1X
    · simp; positivity
  have hbase := abs_eval_le_of_coeff_bound hdegU (by positivity) hcU hz
  have hnat : (4 * n + 1) * ((2 * n + 1) ^ 2 + 1) ≤ 128 ^ n := by
    clear hbase hcU hS3 hS2 hdegU hz
    induction n with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => decide
      | succ r =>
        have hih := ih (by omega)
        have h128 : 128 ^ (r + 2) = 128 * 128 ^ (r + 1) := by rw [pow_succ]; ring
        nlinarith
  calc |(polyU n).eval z|
      ≤ ((4 * n + 1 : ℕ) : ℚ) * (((2 * n + 1 : ℕ) : ℚ) ^ 2 + 1) := hbase
    _ ≤ (128 : ℚ) ^ n := by exact_mod_cast hnat
lemma eval_poly_scaled_int {p : Polynomial ℚ} {d e : ℕ} (hdeg : p.natDegree ≤ d)
    (hden : HasThreeDenom e p) (N D : ℤ) (hD : D ≠ 0) :
    ∃ w : ℤ, (w : ℚ) = (3 : ℚ) ^ e * (D : ℚ) ^ d * p.eval ((N : ℚ) / (D : ℚ)) := by
  choose c hc using hden
  refine ⟨∑ k ∈ Finset.range (d + 1), c k * D ^ (d - k) * N ^ k, ?_⟩
  rw [eval_eq_sum_range' (by omega : p.natDegree < d + 1), Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [hc k, div_pow]
  have hD0 : (D : ℚ) ≠ 0 := Int.cast_ne_zero.2 hD
  have hpow : (D : ℚ) ^ d = (D : ℚ) ^ (d - k) * (D : ℚ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [hpow]
  field_simp
lemma intDvdCopP {q : ℕ} (hq : q.Prime) {c x : ℤ} {m : ℕ}
    (hc : ¬ (q : ℤ) ∣ c) (hd : (q : ℤ) ^ m ∣ c * x) : (q : ℤ) ^ m ∣ x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have hq_int : Prime (q : ℤ) := Nat.prime_iff_prime_int.1 hq
    have hq_dvd_cx : (q : ℤ) ∣ c * x := dvd_trans (dvd_pow_self (q : ℤ) (Nat.succ_ne_zero m)) hd
    have hq_dvd_x : (q : ℤ) ∣ x := (hq_int.dvd_or_dvd hq_dvd_cx).resolve_left hc
    obtain ⟨y, rfl⟩ := hq_dvd_x
    have hd' : (q : ℤ) ^ m * (q : ℤ) ∣ (c * y) * (q : ℤ) := by
      have : c * ((q : ℤ) * y) = (c * y) * (q : ℤ) := by ring
      rw [← this, ← pow_succ]; exact hd
    have hqm : (q : ℤ) ^ m ∣ c * y := (mul_dvd_mul_iff_right hq_int.ne_zero).1 hd'
    have hqy : (q : ℤ) ^ m ∣ y := ih hqm
    rw [pow_succ, mul_comm ((q : ℤ) ^ m)]
    exact mul_dvd_mul_left (q : ℤ) hqy
lemma int_pow_sub_dvd_of_pow_mul_dvd {q : ℕ} (hq : q.Prime) {a b : ℕ} {x : ℤ}
    (hd : (q : ℤ) ^ b ∣ (q : ℤ) ^ a * x) : (q : ℤ) ^ (b - a) ∣ x := by
  by_cases hab : b ≤ a
  · rw [Nat.sub_eq_zero_of_le hab, pow_zero]; exact one_dvd x
  · have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
    obtain ⟨t, ht⟩ := hd
    refine ⟨t, ?_⟩
    have hpow : (q : ℤ) ^ b = (q : ℤ) ^ a * (q : ℤ) ^ (b - a) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hpow] at ht
    have hmul : (q : ℤ) ^ a * x = (q : ℤ) ^ a * ((q : ℤ) ^ (b - a) * t) := by linarith
    exact mul_left_cancel₀ (pow_ne_zero a hq0) hmul
lemma eval_polyS_scaled_int_ne_three (n : ℕ) {q : ℕ} (hq : q.Prime) (hq3 : q ≠ 3)
    {N0 D0 : ℤ} (hD0 : D0 ≠ 0) {e0 : ℕ} (he0 : 1 ≤ e0) (hN0 : (q : ℤ) ^ e0 ∣ N0) :
    ∃ A : ℤ, (A : ℚ) = (3 : ℚ) ^ (4 * n) * (D0 : ℚ) ^ (2 * n) * (polyS (2 * n)).eval ((N0 : ℚ) / (D0 : ℚ)) ∧
      (q : ℤ) ∣ A - (3 : ℤ) ^ (4 * n) * D0 ^ (2 * n) := by
  have hden := hasThreeDenom_polyS n
  choose c hc using hden
  let A : ℤ := ∑ k ∈ Finset.range (2 * n + 1), c k * D0 ^ (2 * n - k) * N0 ^ k
  have hA_eq : (A : ℚ) = (3 : ℚ) ^ (4 * n) * (D0 : ℚ) ^ (2 * n) * (polyS (2 * n)).eval ((N0 : ℚ) / (D0 : ℚ)) := by
    dsimp [A]
    rw [eval_eq_sum_range' (by have := natDegree_polyS_le (2 * n); omega : (polyS (2 * n)).natDegree < 2 * n + 1),
      Finset.mul_sum]
    push_cast
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [hc k, div_pow]
    have hD0' : (D0 : ℚ) ≠ 0 := Int.cast_ne_zero.2 hD0
    have hpow : (D0 : ℚ) ^ (2 * n) = (D0 : ℚ) ^ (2 * n - k) * (D0 : ℚ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hpow]
    field_simp
  refine ⟨A, hA_eq, ?_⟩
  have hc0 : c 0 = (3 : ℤ) ^ (4 * n) := by
    have h := hc 0
    rw [coeff_polyS] at h
    simp at h
    exact_mod_cast h
  have hsplit : A = c 0 * D0 ^ (2 * n) + ∑ k ∈ Finset.range (2 * n), c (k + 1) * D0 ^ (2 * n - (k + 1)) * N0 ^ (k + 1) := by
    dsimp [A]
    rw [Finset.sum_range_succ']
    simp [add_comm]
  rw [hsplit, hc0, add_sub_cancel_left]
  apply Finset.dvd_sum
  intro k _
  have hqN : (q : ℤ) ∣ N0 := dvd_trans (dvd_pow_self (q : ℤ) (by omega : e0 ≠ 0)) hN0
  have hqNk : (q : ℤ) ∣ N0 ^ (k + 1) := dvd_trans hqN (dvd_pow_self N0 (Nat.succ_ne_zero k))
  exact dvd_mul_of_dvd_right hqNk _
lemma eval_polyS_scaled_int_three (n : ℕ)
    {N0 D0 : ℤ} (hD0 : D0 ≠ 0) {e0 : ℕ} (he0 : 4 ≤ e0) (hN0 : (3 : ℤ) ^ e0 ∣ N0) :
    ∃ A : ℤ, (A : ℚ) = (D0 : ℚ) ^ (2 * n) * (polyS (2 * n)).eval ((N0 : ℚ) / (D0 : ℚ)) ∧
      (9 : ℤ) ∣ A - D0 ^ (2 * n) := by
  obtain ⟨M0, hM0⟩ := hN0
  have hc_int : ∀ k : ℕ, ∃ z : ℤ, (z : ℚ) = (3 : ℚ) ^ (2 * k) * (polyS (2 * n)).coeff k := by
    intro k
    rw [coeff_polyS]
    split_ifs with hk
    · have harg : (1 / 3 : ℚ) = (((1 : ℤ) : ℚ) / 3) := by norm_num
      rw [harg]
      obtain ⟨z, hz⟩ := three_pow_mul_genBinom_int 1 k
      refine ⟨z * (-1 : ℤ) ^ k, ?_⟩
      push_cast
      rw [hz]
      ring
    · exact ⟨0, by simp⟩
  choose c hc using hc_int
  let A : ℤ := ∑ k ∈ Finset.range (2 * n + 1), c k * (3 : ℤ) ^ (k * (e0 - 2)) * D0 ^ (2 * n - k) * M0 ^ k
  have hA_eq : (A : ℚ) = (D0 : ℚ) ^ (2 * n) * (polyS (2 * n)).eval ((N0 : ℚ) / (D0 : ℚ)) := by
    dsimp [A]
    rw [eval_eq_sum_range' (by have := natDegree_polyS_le (2 * n); omega : (polyS (2 * n)).natDegree < 2 * n + 1),
      Finset.mul_sum]
    push_cast
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [hc k, hM0]
    push_cast
    rw [mul_div_assoc, mul_pow, div_pow]
    have hD0' : (D0 : ℚ) ≠ 0 := Int.cast_ne_zero.2 hD0
    have hpowD : (D0 : ℚ) ^ (2 * n) = (D0 : ℚ) ^ (2 * n - k) * (D0 : ℚ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hpow3 : (3 : ℚ) ^ (2 * k) * (3 : ℚ) ^ (k * (e0 - 2)) = ((3 : ℚ) ^ e0) ^ k := by
      rw [← pow_add, ← pow_mul]
      congr 1
      have : 2 * k + k * (e0 - 2) = e0 * k := by
        have h1 : e0 = (e0 - 2) + 2 := by omega
        calc 2 * k + k * (e0 - 2) = ((e0 - 2) + 2) * k := by ring
          _ = e0 * k := by rw [← h1]
      exact this
    rw [hpowD]
    calc (3 : ℚ) ^ (2 * k) * (polyS (2 * n)).coeff k * (3 : ℚ) ^ (k * (e0 - 2)) *
          (D0 : ℚ) ^ (2 * n - k) * (M0 : ℚ) ^ k
        = ((3 : ℚ) ^ (2 * k) * (3 : ℚ) ^ (k * (e0 - 2))) * (polyS (2 * n)).coeff k *
          (D0 : ℚ) ^ (2 * n - k) * (M0 : ℚ) ^ k := by ring
      _ = ((3 : ℚ) ^ e0) ^ k * (polyS (2 * n)).coeff k * (D0 : ℚ) ^ (2 * n - k) * (M0 : ℚ) ^ k := by
          rw [hpow3]
      _ = (D0 : ℚ) ^ (2 * n - k) * (D0 : ℚ) ^ k *
          ((polyS (2 * n)).coeff k * (((3 : ℚ) ^ e0) ^ k * ((M0 : ℚ) ^ k / (D0 : ℚ) ^ k))) := by
          field_simp
  refine ⟨A, hA_eq, ?_⟩
  have hc0 : c 0 = 1 := by
    have h := hc 0
    rw [coeff_polyS] at h
    simp at h
    exact_mod_cast h
  have hsplit : A = D0 ^ (2 * n) +
      ∑ k ∈ Finset.range (2 * n), c (k + 1) * (3 : ℤ) ^ ((k + 1) * (e0 - 2)) * D0 ^ (2 * n - (k + 1)) * M0 ^ (k + 1) := by
    dsimp [A]
    rw [Finset.sum_range_succ', hc0]
    simp [add_comm]
  rw [hsplit, add_sub_cancel_left]
  apply Finset.dvd_sum
  intro k _
  have h2 : 2 ≤ (k + 1) * (e0 - 2) := by
    have he2 : 2 ≤ e0 - 2 := by omega
    calc 2 = 1 * 2 := by omega
      _ ≤ (k + 1) * (e0 - 2) := Nat.mul_le_mul (by omega) he2
  have h9 : (9 : ℤ) ∣ (3 : ℤ) ^ ((k + 1) * (e0 - 2)) := by
    have : (9 : ℤ) = (3 : ℤ) ^ 2 := by norm_num
    rw [this]
    exact pow_dvd_pow (3 : ℤ) h2
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h9 _) _) _
lemma prime_dvd_W {q : ℕ} (hq : q.Prime) {n : ℕ} (hn : 1 ≤ n)
    {N0 D0 N0r D0r N1r D1r P_pair Q_pair W : ℤ}
    (hD0 : D0 ≠ 0) (hD0r : D0r ≠ 0) (hD1r : D1r ≠ 0)
    (hqD0r : ¬ (q : ℤ) ∣ D0r) (hqD1r : ¬ (q : ℤ) ∣ D1r)
    (hz_eq : (N0 : ℚ) / (D0 : ℚ) = (N0r : ℚ) / (D0r : ℚ))
    (hD0_div : D0r ∣ D0)
    (hP : ¬ (q : ℤ) ∣ P_pair) (hQ : ¬ (q : ℤ) ∣ Q_pair)
    (hPQ_mod : (if q = 3 then (9 : ℤ) else (q : ℤ)) ∣ P_pair - Q_pair)
    (hrel : (Q_pair : ℚ) ^ 3 * (1 - (N0r : ℚ) / (D0r : ℚ)) - (P_pair : ℚ) ^ 3 =
      -(P_pair : ℚ) ^ 3 * ((N1r : ℚ) / (D1r : ℚ)))
    {e0 e1 : ℕ} (he0 : if q = 3 then 4 ≤ e0 else 1 ≤ e0)
    (hN0r : (q : ℤ) ^ e0 ∣ N0r) (hN1r : (q : ℤ) ^ e1 ∣ N1r)
    (hW : (W : ℚ) = (3 : ℚ) ^ (2 * n) * (D0 : ℚ) ^ n *
      ((Q_pair : ℚ) * (polyP n).eval ((N0 : ℚ) / (D0 : ℚ)) -
       (P_pair : ℚ) * (polyQ n).eval ((N0 : ℚ) / (D0 : ℚ)))) :
    (q : ℤ) ^ (if q = 3 then min ((2 * n + 1) * e0) e1 - (18 * n + 1) else min ((2 * n + 1) * e0) e1) ∣ W := by
  set z : ℚ := (N0r : ℚ) / (D0r : ℚ)
  have hW_z : (W : ℚ) = (3 : ℚ) ^ (2 * n) * (D0 : ℚ) ^ n *
      ((Q_pair : ℚ) * (polyP n).eval z - (P_pair : ℚ) * (polyQ n).eval z) := by
    rw [hW, hz_eq]
  obtain ⟨D0q, hD0q⟩ := hD0_div
  obtain ⟨Q_int, hQ_int⟩ := eval_poly_scaled_int (natDegree_polyQ_le n) (hasThreeDenom_polyQ n) N0r D0r hD0r
  have hdegR : (polyR n).natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]; intro k hk; rw [coeff_polyR, if_neg (by omega)]
  have hdegU : (polyU n).natDegree ≤ 4 * n := by
    rw [natDegree_le_iff_coeff_eq_zero]; intro k hk; rw [coeff_polyU, if_neg (by omega)]
  obtain ⟨R_int, hR_int⟩ := eval_poly_scaled_int hdegR (hasThreeDenom_polyR n) N0r D0r hD0r
  obtain ⟨U_int, hU_int⟩ := eval_poly_scaled_int hdegU (hasThreeDenom_polyU n) N0r D0r hD0r
  have hP_id : (polyP n).eval z - (polyS (2 * n)).eval z * (polyQ n).eval z =
      z ^ (2 * n + 1) * (polyR n).eval z := by
    have h := congrArg (Polynomial.eval z) (polyP_sub_SQ_eq n hn)
    simpa [eval_sub, eval_mul, eval_pow, eval_X] using h
  have hS_id : ((polyS (2 * n)).eval z) ^ 3 - (1 - z) = z ^ (2 * n + 1) * (polyU n).eval z := by
    have h := congrArg (Polynomial.eval z) (polyS_cube_sub_eq n hn)
    simpa [eval_sub, eval_pow, eval_one, eval_X, eval_mul] using h
  have hD0r_q : (D0r : ℚ) ≠ 0 := Int.cast_ne_zero.2 hD0r
  have hD1r_q : (D1r : ℚ) ≠ 0 := Int.cast_ne_zero.2 hD1r
  set M := min ((2 * n + 1) * e0) e1
  have hN0_pow : (q : ℤ) ^ M ∣ N0r ^ (2 * n + 1) := by
    have h1 : (q : ℤ) ^ ((2 * n + 1) * e0) ∣ N0r ^ (2 * n + 1) := by
      rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hN0r (2 * n + 1)
    exact dvd_trans (pow_dvd_pow (q : ℤ) (min_le_left _ _)) h1
  have hN1_pow : (q : ℤ) ^ M ∣ N1r :=
    dvd_trans (pow_dvd_pow (q : ℤ) (min_le_right _ _)) hN1r
  by_cases hq3 : q = 3
  ·
    simp only [hq3, ↓reduceIte] at he0 hPQ_mod ⊢
    subst hq3
    obtain ⟨A_int, hA_eq, hA_mod⟩ := eval_polyS_scaled_int_three n hD0r he0 hN0r
    set B_int : ℤ := D0r ^ (2 * n)
    have h3B : ¬ (3 : ℤ) ∣ B_int := fun h => hqD0r (Prime.dvd_of_dvd_pow (Nat.prime_iff_prime_int.1 (by decide)) h)
    set u := Q_pair * A_int
    set v := P_pair * B_int
    set F := u ^ 2 + u * v + v ^ 2
    have huv_mod : (9 : ℤ) ∣ u - v := by
      have h1 : u - v = Q_pair * (A_int - B_int) - B_int * (P_pair - Q_pair) := by dsimp [u, v]; ring
      rw [h1]
      exact dvd_sub (dvd_mul_of_dvd_right hA_mod _) (dvd_mul_of_dvd_right hPQ_mod _)
    have hF_not9 : ¬ (9 : ℤ) ∣ F := by
      have hF_id : F = (u - v) ^ 2 + 3 * (u - v) * v + 3 * v ^ 2 := by dsimp [F]; ring
      intro h9F
      have h9_1 : (9 : ℤ) ∣ (u - v) ^ 2 := dvd_trans huv_mod (dvd_pow_self _ (by decide))
      have h9_2 : (9 : ℤ) ∣ 3 * (u - v) * v := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right huv_mod _) _
      have h9_3 : (9 : ℤ) ∣ 3 * v ^ 2 := by
        have hrew : 3 * v ^ 2 = F - (u - v) ^ 2 - 3 * (u - v) * v := by rw [hF_id]; ring
        rw [hrew]; exact dvd_sub (dvd_sub h9F h9_1) h9_2
      have h3v2 : (3 : ℤ) ∣ v ^ 2 := by
        obtain ⟨t, ht⟩ := h9_3
        exact ⟨t, by linarith⟩
      have h3v : (3 : ℤ) ∣ v := Prime.dvd_of_dvd_pow (Nat.prime_iff_prime_int.1 (by decide)) h3v2
      rcases (Nat.prime_iff_prime_int.1 (by decide : Nat.Prime 3)).dvd_or_dvd h3v with h3P | h3B'
      · exact hP h3P
      · exact h3B h3B'
    have h3F : (3 : ℤ) ∣ F := by
      have hF_id : F = (u - v) ^ 2 + 3 * (u - v) * v + 3 * v ^ 2 := by dsimp [F]; ring
      rw [hF_id]
      have h3uv : (3 : ℤ) ∣ u - v := dvd_trans (by decide : (3 : ℤ) ∣ 9) huv_mod
      exact dvd_add (dvd_add (dvd_trans h3uv (dvd_pow_self _ (by decide))) (dvd_mul_of_dvd_left (dvd_mul_right 3 _) _))
        (dvd_mul_right 3 _)
    obtain ⟨F0, hF0⟩ := h3F
    have hF0_not3 : ¬ (3 : ℤ) ∣ F0 := fun h => hF_not9 (by obtain ⟨t, ht⟩ := h; exact ⟨t, by linarith⟩)
    have hcube_eq : (3 : ℤ) ^ (12 * n) * D0r ^ (6 * n + 1) * D1r * (u ^ 3 - v ^ 3) =
        Q_pair ^ 3 * N0r ^ (2 * n + 1) * (D0r ^ (6 * n) * D1r * U_int) -
        P_pair ^ 3 * N1r * ((3 : ℤ) ^ (12 * n) * D0r ^ (12 * n + 1)) := by
      have hq_cast : (((3 : ℤ) ^ (12 * n) * D0r ^ (6 * n + 1) * D1r * (u ^ 3 - v ^ 3) : ℤ) : ℚ) =
          (((Q_pair ^ 3 * N0r ^ (2 * n + 1) * (D0r ^ (6 * n) * D1r * U_int) -
            P_pair ^ 3 * N1r * ((3 : ℤ) ^ (12 * n) * D0r ^ (12 * n + 1)) : ℤ) : ℚ)) := by
        dsimp [u, v, B_int]
        push_cast
        rw [hA_eq, hU_int]
        have hstep : ((Q_pair : ℚ) * ((D0r : ℚ) ^ (2 * n) * (polyS (2 * n)).eval z)) ^ 3 -
            ((P_pair : ℚ) * (D0r : ℚ) ^ (2 * n)) ^ 3 =
            (D0r : ℚ) ^ (6 * n) * ((Q_pair : ℚ) ^ 3 * (((polyS (2 * n)).eval z) ^ 3 - (1 - z)) +
              ((Q_pair : ℚ) ^ 3 * (1 - z) - (P_pair : ℚ) ^ 3)) := by ring
        rw [hstep, hS_id, hrel]
        dsimp [z]
        have hDpow : (D0r : ℚ) ^ (6 * n + 1) * (D0r : ℚ) ^ (6 * n) * ((N0r : ℚ) / (D0r : ℚ)) ^ (2 * n + 1) =
            (D0r : ℚ) ^ (10 * n) * (N0r : ℚ) ^ (2 * n + 1) := by
          rw [div_pow, ← pow_add, show 6 * n + 1 + 6 * n = 10 * n + (2 * n + 1) by omega, pow_add]
          rw [mul_right_comm, mul_div_assoc', div_mul_cancel₀ _ (pow_ne_zero _ hD0r_q)]
        have hD1c : (D1r : ℚ) * ((N1r : ℚ) / (D1r : ℚ)) = (N1r : ℚ) := mul_div_cancel₀ _ hD1r_q
        calc (3 : ℚ) ^ (12 * n) * (D0r : ℚ) ^ (6 * n + 1) * (D1r : ℚ) *
              ((D0r : ℚ) ^ (6 * n) * ((Q_pair : ℚ) ^ 3 * (((N0r : ℚ) / (D0r : ℚ)) ^ (2 * n + 1) * (polyU n).eval ((N0r : ℚ) / (D0r : ℚ))) +
                -(P_pair : ℚ) ^ 3 * ((N1r : ℚ) / (D1r : ℚ))))
            = (3 : ℚ) ^ (12 * n) * (D1r : ℚ) * (Q_pair : ℚ) ^ 3 *
                ((D0r : ℚ) ^ (6 * n + 1) * (D0r : ℚ) ^ (6 * n) * ((N0r : ℚ) / (D0r : ℚ)) ^ (2 * n + 1)) *
                (polyU n).eval ((N0r : ℚ) / (D0r : ℚ)) -
              (3 : ℚ) ^ (12 * n) * (D0r : ℚ) ^ (6 * n + 1) * (D0r : ℚ) ^ (6 * n) * (P_pair : ℚ) ^ 3 *
                ((D1r : ℚ) * ((N1r : ℚ) / (D1r : ℚ))) := by ring
          _ = (3 : ℚ) ^ (12 * n) * (D1r : ℚ) * (Q_pair : ℚ) ^ 3 *
                ((D0r : ℚ) ^ (10 * n) * (N0r : ℚ) ^ (2 * n + 1)) *
                (polyU n).eval ((N0r : ℚ) / (D0r : ℚ)) -
              (3 : ℚ) ^ (12 * n) * (D0r : ℚ) ^ (6 * n + 1) * (D0r : ℚ) ^ (6 * n) * (P_pair : ℚ) ^ 3 * (N1r : ℚ) := by
              rw [hDpow, hD1c]
          _ = _ := by
              have h10 : (D0r : ℚ) ^ (10 * n) = (D0r : ℚ) ^ (6 * n) * (D0r : ℚ) ^ (4 * n) := by rw [← pow_add]; congr 1; omega
              have h12 : (D0r : ℚ) ^ (12 * n + 1) = (D0r : ℚ) ^ (6 * n + 1) * (D0r : ℚ) ^ (6 * n) := by rw [← pow_add]; congr 1; omega
              rw [h10, h12]; ring
      exact_mod_cast hq_cast
    have hdvd_cube : (3 : ℤ) ^ M ∣ (3 : ℤ) ^ (12 * n) * D0r ^ (6 * n + 1) * D1r * (u ^ 3 - v ^ 3) := by
      rw [hcube_eq]
      exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hN0_pow _) _)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hN1_pow _) _)
    have huv_fac : u ^ 3 - v ^ 3 = (u - v) * (3 * F0) := by
      have : u ^ 3 - v ^ 3 = (u - v) * F := by dsimp [F]; ring
      rw [this, hF0]
    rw [huv_fac] at hdvd_cube
    have hdvd_rearr : (3 : ℤ) ^ M ∣ (3 : ℤ) ^ (12 * n + 1) * (D0r ^ (6 * n + 1) * D1r * F0 * (u - v)) := by
      convert hdvd_cube using 1
      rw [pow_succ]; ring
    have hdvd_uv_prod := int_pow_sub_dvd_of_pow_mul_dvd (by decide : Nat.Prime 3) hdvd_rearr
    have hcop_coeff : ¬ (3 : ℤ) ∣ D0r ^ (6 * n + 1) * D1r * F0 := by
      intro h
      rcases (Nat.prime_iff_prime_int.1 (by decide : Nat.Prime 3)).dvd_or_dvd h with h12 | h3
      · rcases (Nat.prime_iff_prime_int.1 (by decide : Nat.Prime 3)).dvd_or_dvd h12 with h1 | h2
        · exact hqD0r (Prime.dvd_of_dvd_pow (Nat.prime_iff_prime_int.1 (by decide)) h1)
        · exact hqD1r h2
      · exact hF0_not3 h3
    have hdvd_uv : (3 : ℤ) ^ (M - (12 * n + 1)) ∣ u - v :=
      intDvdCopP (by decide : Nat.Prime 3) hcop_coeff hdvd_uv_prod
    have hW_rel : (3 : ℤ) ^ (6 * n) * D0r ^ (4 * n + 1) * W =
        (3 : ℤ) ^ (2 * n) * D0q ^ n *
          (Q_pair * N0r ^ (2 * n + 1) * (D0r ^ (2 * n) * R_int) +
           (3 : ℤ) ^ (4 * n) * D0r ^ (2 * n + 1) * Q_int * (u - v)) := by
      have hq_cast : (((3 : ℤ) ^ (6 * n) * D0r ^ (4 * n + 1) * W : ℤ) : ℚ) =
          (((3 : ℤ) ^ (2 * n) * D0q ^ n *
            (Q_pair * N0r ^ (2 * n + 1) * (D0r ^ (2 * n) * R_int) +
             (3 : ℤ) ^ (4 * n) * D0r ^ (2 * n + 1) * Q_int * (u - v)) : ℤ) : ℚ) := by
        dsimp [u, v, B_int]
        push_cast
        rw [hW_z, hD0q, hR_int, hQ_int, hA_eq]
        push_cast
        have hdecomp : (Q_pair : ℚ) * (polyP n).eval z - (P_pair : ℚ) * (polyQ n).eval z =
            (Q_pair : ℚ) * ((polyP n).eval z - (polyS (2 * n)).eval z * (polyQ n).eval z) +
            (polyQ n).eval z * ((Q_pair : ℚ) * (polyS (2 * n)).eval z - (P_pair : ℚ)) := by ring
        rw [hdecomp, hP_id]
        dsimp [z]
        have hDpow : (D0r : ℚ) ^ (4 * n + 1) * (D0r : ℚ) ^ n * ((N0r : ℚ) / (D0r : ℚ)) ^ (2 * n + 1) =
            (D0r : ℚ) ^ (3 * n) * (N0r : ℚ) ^ (2 * n + 1) := by
          rw [div_pow, ← pow_add, show 4 * n + 1 + n = 3 * n + (2 * n + 1) by omega, pow_add]
          rw [mul_right_comm, mul_div_assoc', div_mul_cancel₀ _ (pow_ne_zero _ hD0r_q)]
        have h3pow : (3 : ℚ) ^ (6 * n) * (3 : ℚ) ^ (2 * n) = (3 : ℚ) ^ (2 * n) * (3 : ℚ) ^ (6 * n) := by ring
        have h3pow2 : (3 : ℚ) ^ (2 * n) * (3 : ℚ) ^ (4 * n) * (3 : ℚ) ^ (2 * n) = (3 : ℚ) ^ (6 * n) * (3 : ℚ) ^ (2 * n) := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hD3 : (D0r : ℚ) ^ (3 * n) = (D0r : ℚ) ^ (2 * n) * (D0r : ℚ) ^ n := by rw [← pow_add]; congr 1; omega
        have hD5 : (D0r : ℚ) ^ (4 * n + 1) * (D0r : ℚ) ^ n = (D0r : ℚ) ^ (2 * n + 1) * (D0r : ℚ) ^ n * (D0r : ℚ) ^ (2 * n) := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        calc (3 : ℚ) ^ (6 * n) * (D0r : ℚ) ^ (4 * n + 1) *
              ((3 : ℚ) ^ (2 * n) * ((D0r : ℚ) * (D0q : ℚ)) ^ n *
                ((Q_pair : ℚ) * (((N0r : ℚ) / (D0r : ℚ)) ^ (2 * n + 1) * (polyR n).eval ((N0r : ℚ) / (D0r : ℚ))) +
                 (polyQ n).eval ((N0r : ℚ) / (D0r : ℚ)) * ((Q_pair : ℚ) * (polyS (2 * n)).eval ((N0r : ℚ) / (D0r : ℚ)) - (P_pair : ℚ))))
            = (3 : ℚ) ^ (6 * n) * (3 : ℚ) ^ (2 * n) * (D0q : ℚ) ^ n * (Q_pair : ℚ) *
                ((D0r : ℚ) ^ (4 * n + 1) * (D0r : ℚ) ^ n * ((N0r : ℚ) / (D0r : ℚ)) ^ (2 * n + 1)) *
                (polyR n).eval ((N0r : ℚ) / (D0r : ℚ)) +
              (3 : ℚ) ^ (6 * n) * (3 : ℚ) ^ (2 * n) * (D0q : ℚ) ^ n *
                ((D0r : ℚ) ^ (4 * n + 1) * (D0r : ℚ) ^ n) * (polyQ n).eval ((N0r : ℚ) / (D0r : ℚ)) *
                ((Q_pair : ℚ) * (polyS (2 * n)).eval ((N0r : ℚ) / (D0r : ℚ)) - (P_pair : ℚ)) := by rw [mul_pow]; ring
          _ = (3 : ℚ) ^ (6 * n) * (3 : ℚ) ^ (2 * n) * (D0q : ℚ) ^ n * (Q_pair : ℚ) *
                ((D0r : ℚ) ^ (2 * n) * (D0r : ℚ) ^ n * (N0r : ℚ) ^ (2 * n + 1)) *
                (polyR n).eval ((N0r : ℚ) / (D0r : ℚ)) +
              (3 : ℚ) ^ (2 * n) * (3 : ℚ) ^ (4 * n) * (3 : ℚ) ^ (2 * n) * (D0q : ℚ) ^ n *
                ((D0r : ℚ) ^ (2 * n + 1) * (D0r : ℚ) ^ n * (D0r : ℚ) ^ (2 * n)) *
                (polyQ n).eval ((N0r : ℚ) / (D0r : ℚ)) *
                ((Q_pair : ℚ) * (polyS (2 * n)).eval ((N0r : ℚ) / (D0r : ℚ)) - (P_pair : ℚ)) := by
              rw [hDpow, hD3, hD5, ← h3pow2]
          _ = _ := by ring
      exact_mod_cast hq_cast
    have hdvd_rhs : (3 : ℤ) ^ (M - (12 * n + 1)) ∣ (3 : ℤ) ^ (6 * n) * D0r ^ (4 * n + 1) * W := by
      rw [hW_rel]
      apply dvd_mul_of_dvd_right
      apply dvd_add
      · have hle : M - (12 * n + 1) ≤ M := Nat.sub_le _ _
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow 3 hle) hN0_pow) _) _
      · exact dvd_mul_of_dvd_right hdvd_uv _
    have hdvd_W1 : (3 : ℤ) ^ (M - (12 * n + 1) - 6 * n) ∣ D0r ^ (4 * n + 1) * W :=
      int_pow_sub_dvd_of_pow_mul_dvd (by decide : Nat.Prime 3) (by rw [← mul_assoc]; exact hdvd_rhs)
    have hsub_eq : M - (12 * n + 1) - 6 * n = M - (18 * n + 1) := by omega
    rw [hsub_eq] at hdvd_W1
    have hcop_D : ¬ (3 : ℤ) ∣ D0r ^ (4 * n + 1) :=
      fun h => hqD0r (Prime.dvd_of_dvd_pow (Nat.prime_iff_prime_int.1 (by decide)) h)
    exact intDvdCopP (by decide : Nat.Prime 3) hcop_D hdvd_W1
  ·
    simp only [hq3, ↓reduceIte] at he0 hPQ_mod ⊢
    have hq_not3 : ¬ (q : ℤ) ∣ (3 : ℤ) := by
      intro h
      have hnat : q ∣ 3 := by exact_mod_cast h
      have := (Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 3) hq.ne_one).1 hnat
      exact hq3 this.symm
    obtain ⟨A_int, hA_eq, hA_mod⟩ := eval_polyS_scaled_int_ne_three n hq hq3 hD0r he0 hN0r
    set B_int : ℤ := (3 : ℤ) ^ (4 * n) * D0r ^ (2 * n)
    have hqB : ¬ (q : ℤ) ∣ B_int := by
      intro h
      rcases (Nat.prime_iff_prime_int.1 hq).dvd_or_dvd h with h1 | h2
      · exact hq_not3 (Prime.dvd_of_dvd_pow (Nat.prime_iff_prime_int.1 hq) h1)
      · exact hqD0r (Prime.dvd_of_dvd_pow (Nat.prime_iff_prime_int.1 hq) h2)
    set u := Q_pair * A_int
    set v := P_pair * B_int
    set F := u ^ 2 + u * v + v ^ 2
    have huv_mod : (q : ℤ) ∣ u - v := by
      have h1 : u - v = Q_pair * (A_int - B_int) - B_int * (P_pair - Q_pair) := by dsimp [u, v]; ring
      rw [h1]
      exact dvd_sub (dvd_mul_of_dvd_right hA_mod _) (dvd_mul_of_dvd_right hPQ_mod _)
    have hqF : ¬ (q : ℤ) ∣ F := by
      have hF_id : F = (u - v) ^ 2 + 3 * (u - v) * v + 3 * v ^ 2 := by dsimp [F]; ring
      intro hqF'
      have hq1 : (q : ℤ) ∣ (u - v) ^ 2 := dvd_trans huv_mod (dvd_pow_self _ (by decide))
      have hq2 : (q : ℤ) ∣ 3 * (u - v) * v := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right huv_mod _) _
      have hq3v : (q : ℤ) ∣ 3 * v ^ 2 := by
        have hrew : 3 * v ^ 2 = F - (u - v) ^ 2 - 3 * (u - v) * v := by rw [hF_id]; ring
        rw [hrew]; exact dvd_sub (dvd_sub hqF' hq1) hq2
      rcases (Nat.prime_iff_prime_int.1 hq).dvd_or_dvd hq3v with h3 | hv2
      · exact hq_not3 h3
      · have hqv : (q : ℤ) ∣ v := Prime.dvd_of_dvd_pow (Nat.prime_iff_prime_int.1 hq) hv2
        rcases (Nat.prime_iff_prime_int.1 hq).dvd_or_dvd hqv with hP' | hB'
        · exact hP hP'
        · exact hqB hB'
    have hcube_eq : D0r ^ (6 * n + 1) * D1r * (u ^ 3 - v ^ 3) =
        Q_pair ^ 3 * N0r ^ (2 * n + 1) * (D0r ^ (6 * n) * D1r * U_int) -
        P_pair ^ 3 * N1r * ((3 : ℤ) ^ (12 * n) * D0r ^ (12 * n + 1)) := by
      have hq_cast : ((D0r ^ (6 * n + 1) * D1r * (u ^ 3 - v ^ 3) : ℤ) : ℚ) =
          (((Q_pair ^ 3 * N0r ^ (2 * n + 1) * (D0r ^ (6 * n) * D1r * U_int) -
            P_pair ^ 3 * N1r * ((3 : ℤ) ^ (12 * n) * D0r ^ (12 * n + 1)) : ℤ) : ℚ)) := by
        dsimp [u, v, B_int]
        push_cast
        rw [hA_eq, hU_int]
        have hstep : ((Q_pair : ℚ) * ((3 : ℚ) ^ (4 * n) * (D0r : ℚ) ^ (2 * n) * (polyS (2 * n)).eval z)) ^ 3 -
            ((P_pair : ℚ) * ((3 : ℚ) ^ (4 * n) * (D0r : ℚ) ^ (2 * n))) ^ 3 =
            (3 : ℚ) ^ (12 * n) * (D0r : ℚ) ^ (6 * n) *
              ((Q_pair : ℚ) ^ 3 * (((polyS (2 * n)).eval z) ^ 3 - (1 - z)) +
               ((Q_pair : ℚ) ^ 3 * (1 - z) - (P_pair : ℚ) ^ 3)) := by ring
        rw [hstep, hS_id, hrel]
        dsimp [z]
        have hDpow : (D0r : ℚ) ^ (6 * n + 1) * (D0r : ℚ) ^ (6 * n) * ((N0r : ℚ) / (D0r : ℚ)) ^ (2 * n + 1) =
            (D0r : ℚ) ^ (10 * n) * (N0r : ℚ) ^ (2 * n + 1) := by
          rw [div_pow, ← pow_add, show 6 * n + 1 + 6 * n = 10 * n + (2 * n + 1) by omega, pow_add]
          rw [mul_right_comm, mul_div_assoc', div_mul_cancel₀ _ (pow_ne_zero _ hD0r_q)]
        have hD1c : (D1r : ℚ) * ((N1r : ℚ) / (D1r : ℚ)) = (N1r : ℚ) := mul_div_cancel₀ _ hD1r_q
        calc (D0r : ℚ) ^ (6 * n + 1) * (D1r : ℚ) *
              ((3 : ℚ) ^ (12 * n) * (D0r : ℚ) ^ (6 * n) * ((Q_pair : ℚ) ^ 3 * (((N0r : ℚ) / (D0r : ℚ)) ^ (2 * n + 1) * (polyU n).eval ((N0r : ℚ) / (D0r : ℚ))) +
                -(P_pair : ℚ) ^ 3 * ((N1r : ℚ) / (D1r : ℚ))))
            = (3 : ℚ) ^ (12 * n) * (D1r : ℚ) * (Q_pair : ℚ) ^ 3 *
                ((D0r : ℚ) ^ (6 * n + 1) * (D0r : ℚ) ^ (6 * n) * ((N0r : ℚ) / (D0r : ℚ)) ^ (2 * n + 1)) *
                (polyU n).eval ((N0r : ℚ) / (D0r : ℚ)) -
              (3 : ℚ) ^ (12 * n) * (D0r : ℚ) ^ (6 * n + 1) * (D0r : ℚ) ^ (6 * n) * (P_pair : ℚ) ^ 3 *
                ((D1r : ℚ) * ((N1r : ℚ) / (D1r : ℚ))) := by ring
          _ = (3 : ℚ) ^ (12 * n) * (D1r : ℚ) * (Q_pair : ℚ) ^ 3 *
                ((D0r : ℚ) ^ (10 * n) * (N0r : ℚ) ^ (2 * n + 1)) *
                (polyU n).eval ((N0r : ℚ) / (D0r : ℚ)) -
              (3 : ℚ) ^ (12 * n) * (D0r : ℚ) ^ (6 * n + 1) * (D0r : ℚ) ^ (6 * n) * (P_pair : ℚ) ^ 3 * (N1r : ℚ) := by
              rw [hDpow, hD1c]
          _ = _ := by
              have h10 : (D0r : ℚ) ^ (10 * n) = (D0r : ℚ) ^ (6 * n) * (D0r : ℚ) ^ (4 * n) := by rw [← pow_add]; congr 1; omega
              have h12 : (D0r : ℚ) ^ (12 * n + 1) = (D0r : ℚ) ^ (6 * n + 1) * (D0r : ℚ) ^ (6 * n) := by rw [← pow_add]; congr 1; omega
              rw [h10, h12]; ring
      exact_mod_cast hq_cast
    have hdvd_cube : (q : ℤ) ^ M ∣ D0r ^ (6 * n + 1) * D1r * (u ^ 3 - v ^ 3) := by
      rw [hcube_eq]
      exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hN0_pow _) _)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hN1_pow _) _)
    have huv_fac : u ^ 3 - v ^ 3 = (u - v) * F := by dsimp [F]; ring
    rw [huv_fac] at hdvd_cube
    have hcop_coeff : ¬ (q : ℤ) ∣ D0r ^ (6 * n + 1) * D1r * F := by
      intro h
      rcases (Nat.prime_iff_prime_int.1 hq).dvd_or_dvd h with h12 | h3
      · rcases (Nat.prime_iff_prime_int.1 hq).dvd_or_dvd h12 with h1 | h2
        · exact hqD0r (Prime.dvd_of_dvd_pow (Nat.prime_iff_prime_int.1 hq) h1)
        · exact hqD1r h2
      · exact hqF h3
    have hdvd_uv : (q : ℤ) ^ M ∣ u - v :=
      intDvdCopP hq hcop_coeff (by convert hdvd_cube using 1; ring)
    have hW_rel : (3 : ℤ) ^ (6 * n) * D0r ^ (4 * n + 1) * W =
        (3 : ℤ) ^ (2 * n) * D0q ^ n *
          (Q_pair * N0r ^ (2 * n + 1) * (D0r ^ (2 * n) * R_int) +
           D0r ^ (2 * n + 1) * Q_int * (u - v)) := by
      have hq_cast : (((3 : ℤ) ^ (6 * n) * D0r ^ (4 * n + 1) * W : ℤ) : ℚ) =
          (((3 : ℤ) ^ (2 * n) * D0q ^ n *
            (Q_pair * N0r ^ (2 * n + 1) * (D0r ^ (2 * n) * R_int) +
             D0r ^ (2 * n + 1) * Q_int * (u - v)) : ℤ) : ℚ) := by
        dsimp [u, v, B_int]
        push_cast
        rw [hW_z, hD0q, hR_int, hQ_int, hA_eq]
        push_cast
        have hdecomp : (Q_pair : ℚ) * (polyP n).eval z - (P_pair : ℚ) * (polyQ n).eval z =
            (Q_pair : ℚ) * ((polyP n).eval z - (polyS (2 * n)).eval z * (polyQ n).eval z) +
            (polyQ n).eval z * ((Q_pair : ℚ) * (polyS (2 * n)).eval z - (P_pair : ℚ)) := by ring
        rw [hdecomp, hP_id]
        dsimp [z]
        have hDpow : (D0r : ℚ) ^ (4 * n + 1) * (D0r : ℚ) ^ n * ((N0r : ℚ) / (D0r : ℚ)) ^ (2 * n + 1) =
            (D0r : ℚ) ^ (3 * n) * (N0r : ℚ) ^ (2 * n + 1) := by
          rw [div_pow, ← pow_add, show 4 * n + 1 + n = 3 * n + (2 * n + 1) by omega, pow_add]
          rw [mul_right_comm, mul_div_assoc', div_mul_cancel₀ _ (pow_ne_zero _ hD0r_q)]
        have h3pow : (3 : ℚ) ^ (6 * n) * (3 : ℚ) ^ (2 * n) = (3 : ℚ) ^ (2 * n) * (3 : ℚ) ^ (6 * n) := by ring
        have h3pow2 : (3 : ℚ) ^ (2 * n) * (3 : ℚ) ^ (4 * n) * (3 : ℚ) ^ (2 * n) = (3 : ℚ) ^ (6 * n) * (3 : ℚ) ^ (2 * n) := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hD3 : (D0r : ℚ) ^ (3 * n) = (D0r : ℚ) ^ (2 * n) * (D0r : ℚ) ^ n := by rw [← pow_add]; congr 1; omega
        have hD5 : (D0r : ℚ) ^ (4 * n + 1) * (D0r : ℚ) ^ n = (D0r : ℚ) ^ (2 * n + 1) * (D0r : ℚ) ^ n * (D0r : ℚ) ^ (2 * n) := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        calc (3 : ℚ) ^ (6 * n) * (D0r : ℚ) ^ (4 * n + 1) *
              ((3 : ℚ) ^ (2 * n) * ((D0r : ℚ) * (D0q : ℚ)) ^ n *
                ((Q_pair : ℚ) * (((N0r : ℚ) / (D0r : ℚ)) ^ (2 * n + 1) * (polyR n).eval ((N0r : ℚ) / (D0r : ℚ))) +
                 (polyQ n).eval ((N0r : ℚ) / (D0r : ℚ)) * ((Q_pair : ℚ) * (polyS (2 * n)).eval ((N0r : ℚ) / (D0r : ℚ)) - (P_pair : ℚ))))
            = (3 : ℚ) ^ (6 * n) * (3 : ℚ) ^ (2 * n) * (D0q : ℚ) ^ n * (Q_pair : ℚ) *
                ((D0r : ℚ) ^ (4 * n + 1) * (D0r : ℚ) ^ n * ((N0r : ℚ) / (D0r : ℚ)) ^ (2 * n + 1)) *
                (polyR n).eval ((N0r : ℚ) / (D0r : ℚ)) +
              (3 : ℚ) ^ (6 * n) * (3 : ℚ) ^ (2 * n) * (D0q : ℚ) ^ n *
                ((D0r : ℚ) ^ (4 * n + 1) * (D0r : ℚ) ^ n) * (polyQ n).eval ((N0r : ℚ) / (D0r : ℚ)) *
                ((Q_pair : ℚ) * (polyS (2 * n)).eval ((N0r : ℚ) / (D0r : ℚ)) - (P_pair : ℚ)) := by rw [mul_pow]; ring
          _ = (3 : ℚ) ^ (6 * n) * (3 : ℚ) ^ (2 * n) * (D0q : ℚ) ^ n * (Q_pair : ℚ) *
                ((D0r : ℚ) ^ (2 * n) * (D0r : ℚ) ^ n * (N0r : ℚ) ^ (2 * n + 1)) *
                (polyR n).eval ((N0r : ℚ) / (D0r : ℚ)) +
              (3 : ℚ) ^ (2 * n) * (3 : ℚ) ^ (4 * n) * (3 : ℚ) ^ (2 * n) * (D0q : ℚ) ^ n *
                ((D0r : ℚ) ^ (2 * n + 1) * (D0r : ℚ) ^ n * (D0r : ℚ) ^ (2 * n)) *
                (polyQ n).eval ((N0r : ℚ) / (D0r : ℚ)) *
                ((Q_pair : ℚ) * (polyS (2 * n)).eval ((N0r : ℚ) / (D0r : ℚ)) - (P_pair : ℚ)) := by
              rw [hDpow, hD3, hD5, ← h3pow2]
          _ = _ := by ring
      exact_mod_cast hq_cast
    have hdvd_rhs : (q : ℤ) ^ M ∣ (3 : ℤ) ^ (6 * n) * D0r ^ (4 * n + 1) * W := by
      rw [hW_rel]
      apply dvd_mul_of_dvd_right
      exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hN0_pow _) _)
        (dvd_mul_of_dvd_right hdvd_uv _)
    have hcop_W : ¬ (q : ℤ) ∣ (3 : ℤ) ^ (6 * n) * D0r ^ (4 * n + 1) := by
      intro h
      rcases (Nat.prime_iff_prime_int.1 hq).dvd_or_dvd h with h1 | h2
      · exact hq_not3 (Prime.dvd_of_dvd_pow (Nat.prime_iff_prime_int.1 hq) h1)
      · exact hqD0r (Prime.dvd_of_dvd_pow (Nat.prime_iff_prime_int.1 hq) h2)
    exact intDvdCopP hq hcop_W hdvd_rhs
lemma arch_bound_W_trivial {n : ℕ} (hn : 1 ≤ n) {N0 D0 P_pair Q_pair W : ℤ}
    (hD0 : D0 ≠ 0) {H0 PQ_bd : ℚ}
    (hH0 : 0 ≤ H0) (hPQ_bd : 0 ≤ PQ_bd)
    (hN0 : |(N0 : ℚ)| ≤ H0) (hD0_le : |(D0 : ℚ)| ≤ H0)
    (hP : |(P_pair : ℚ)| ≤ PQ_bd) (hQ : |(Q_pair : ℚ)| ≤ PQ_bd)
    (hW : (W : ℚ) = (3 : ℚ) ^ (2 * n) * (D0 : ℚ) ^ n *
      ((Q_pair : ℚ) * (polyP n).eval ((N0 : ℚ) / (D0 : ℚ)) -
       (P_pair : ℚ) * (polyQ n).eval ((N0 : ℚ) / (D0 : ℚ)))) :
    |(W : ℚ)| ≤ (1024 : ℚ) ^ n * H0 ^ n * PQ_bd := by
  have hP_bd := abs_homog_eval_le (natDegree_polyP_le n) (by positivity)
    (fun k => abs_coeff_polyP_le n k hn) hD0 hN0 hD0_le
  have hQ_bd := abs_homog_eval_le (natDegree_polyQ_le n) (by positivity)
    (fun k => abs_coeff_polyQ_le n k hn) hD0 hN0 hD0_le
  have hrew : (W : ℚ) = (3 : ℚ) ^ (2 * n) *
      ((Q_pair : ℚ) * ((D0 : ℚ) ^ n * (polyP n).eval ((N0 : ℚ) / (D0 : ℚ))) -
       (P_pair : ℚ) * ((D0 : ℚ) ^ n * (polyQ n).eval ((N0 : ℚ) / (D0 : ℚ)))) := by
    rw [hW]; ring
  have h2n1 : 2 * ((n + 1 : ℕ) : ℚ) * (9 : ℚ) ^ n * (16 : ℚ) ^ n ≤ (1024 : ℚ) ^ n := by
    have hnat : 2 * (n + 1) ≤ 4 ^ n := by
      clear hW hrew hP_bd hQ_bd
      induction n with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => decide
        | succ r =>
          have hih := ih (by omega)
          have h4 : 4 ^ (r + 2) = 4 * 4 ^ (r + 1) := by rw [pow_succ]; ring
          nlinarith
    have hq : 2 * ((n + 1 : ℕ) : ℚ) ≤ (4 : ℚ) ^ n := by exact_mod_cast hnat
    calc 2 * ((n + 1 : ℕ) : ℚ) * (9 : ℚ) ^ n * (16 : ℚ) ^ n
        ≤ (4 : ℚ) ^ n * (9 : ℚ) ^ n * (16 : ℚ) ^ n := by gcongr
      _ = (576 : ℚ) ^ n := by rw [← mul_pow, ← mul_pow]; norm_num
      _ ≤ (1024 : ℚ) ^ n := by gcongr; norm_num
  rw [hrew, abs_mul]
  have h3pow : |(3 : ℚ) ^ (2 * n)| = (9 : ℚ) ^ n := by
    rw [abs_of_nonneg (by positivity), pow_mul]; norm_num
  rw [h3pow]
  have hsub : |(Q_pair : ℚ) * ((D0 : ℚ) ^ n * (polyP n).eval ((N0 : ℚ) / (D0 : ℚ))) -
      (P_pair : ℚ) * ((D0 : ℚ) ^ n * (polyQ n).eval ((N0 : ℚ) / (D0 : ℚ)))| ≤
      2 * (((n + 1 : ℕ) : ℚ) * (16 : ℚ) ^ n * H0 ^ n) * PQ_bd := by
    calc _ ≤ |(Q_pair : ℚ) * ((D0 : ℚ) ^ n * (polyP n).eval ((N0 : ℚ) / (D0 : ℚ)))| +
             |(P_pair : ℚ) * ((D0 : ℚ) ^ n * (polyQ n).eval ((N0 : ℚ) / (D0 : ℚ)))| := abs_sub _ _
      _ = |(Q_pair : ℚ)| * |(D0 : ℚ) ^ n * (polyP n).eval ((N0 : ℚ) / (D0 : ℚ))| +
          |(P_pair : ℚ)| * |(D0 : ℚ) ^ n * (polyQ n).eval ((N0 : ℚ) / (D0 : ℚ))| := by
            rw [abs_mul (Q_pair : ℚ), abs_mul (P_pair : ℚ)]
      _ ≤ PQ_bd * (((n + 1 : ℕ) : ℚ) * (16 : ℚ) ^ n * H0 ^ n) +
          PQ_bd * (((n + 1 : ℕ) : ℚ) * (16 : ℚ) ^ n * H0 ^ n) :=
            add_le_add (mul_le_mul hQ hP_bd (abs_nonneg _) hPQ_bd)
              (mul_le_mul hP hQ_bd (abs_nonneg _) hPQ_bd)
      _ = 2 * (((n + 1 : ℕ) : ℚ) * (16 : ℚ) ^ n * H0 ^ n) * PQ_bd := by ring
  calc (9 : ℚ) ^ n * |(Q_pair : ℚ) * ((D0 : ℚ) ^ n * (polyP n).eval ((N0 : ℚ) / (D0 : ℚ))) -
        (P_pair : ℚ) * ((D0 : ℚ) ^ n * (polyQ n).eval ((N0 : ℚ) / (D0 : ℚ)))|
      ≤ (9 : ℚ) ^ n * (2 * (((n + 1 : ℕ) : ℚ) * (16 : ℚ) ^ n * H0 ^ n) * PQ_bd) :=
        mul_le_mul_of_nonneg_left hsub (by positivity)
    _ = (2 * ((n + 1 : ℕ) : ℚ) * (9 : ℚ) ^ n * (16 : ℚ) ^ n) * H0 ^ n * PQ_bd := by ring
    _ ≤ (1024 : ℚ) ^ n * H0 ^ n * PQ_bd :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2n1 (by positivity)) hPQ_bd
lemma arch_bound_W_small_z {n : ℕ} (hn : 1 ≤ n) {N0 D0 N1 D1 P_pair Q_pair W : ℤ}
    (hD0 : D0 ≠ 0) (hD1 : D1 ≠ 0)
    (hPpos : 0 < P_pair) (hQpos : 0 < Q_pair)
    {H0 PQ_bd : ℚ} (hH0 : 0 ≤ H0) (hPQ_bd : 0 ≤ PQ_bd)
    (hD0_le : |(D0 : ℚ)| ≤ H0)
    (hP_le : (P_pair : ℚ) ≤ PQ_bd) (hQ_le : (Q_pair : ℚ) ≤ PQ_bd)
    (hPQ_ratio : (Q_pair : ℚ) ≤ 2 * (P_pair : ℚ))
    (hz_small : |(N0 : ℚ) / (D0 : ℚ)| ≤ 1 / 4)
    (hrel : (Q_pair : ℚ) ^ 3 * (1 - (N0 : ℚ) / (D0 : ℚ)) - (P_pair : ℚ) ^ 3 =
      -(P_pair : ℚ) ^ 3 * ((N1 : ℚ) / (D1 : ℚ)))
    (hW : (W : ℚ) = (3 : ℚ) ^ (2 * n) * (D0 : ℚ) ^ n *
      ((Q_pair : ℚ) * (polyP n).eval ((N0 : ℚ) / (D0 : ℚ)) -
       (P_pair : ℚ) * (polyQ n).eval ((N0 : ℚ) / (D0 : ℚ)))) :
    |(W : ℚ)| ≤ (1000000 : ℚ) ^ n * H0 ^ n * PQ_bd *
      max (|(N0 : ℚ) / (D0 : ℚ)| ^ (2 * n + 1)) (|(N1 : ℚ) / (D1 : ℚ)|) := by
  set z : ℚ := (N0 : ℚ) / (D0 : ℚ)
  set z1 : ℚ := (N1 : ℚ) / (D1 : ℚ)
  set α : ℚ := (polyS (2 * n)).eval z
  have hα_ge : (2 / 3 : ℚ) ≤ α := polyS_eval_ge_two_thirds (2 * n) hz_small
  have hPpos' : (0 : ℚ) < (P_pair : ℚ) := by exact_mod_cast hPpos
  have hQpos' : (0 : ℚ) < (Q_pair : ℚ) := by exact_mod_cast hQpos
  have hF_ge : (P_pair : ℚ) ^ 2 ≤ ((Q_pair : ℚ) * α) ^ 2 + ((Q_pair : ℚ) * α) * (P_pair : ℚ) + (P_pair : ℚ) ^ 2 := by
    have h1 : 0 ≤ ((Q_pair : ℚ) * α) ^ 2 := by positivity
    have h2 : 0 ≤ ((Q_pair : ℚ) * α) * (P_pair : ℚ) := by positivity
    linarith
  have hS_id : α ^ 3 - (1 - z) = z ^ (2 * n + 1) * (polyU n).eval z := by
    have h := congrArg (Polynomial.eval z) (polyS_cube_sub_eq n hn)
    simpa [eval_sub, eval_pow, eval_one, eval_X, eval_mul] using h
  have hP_id : (polyP n).eval z - α * (polyQ n).eval z = z ^ (2 * n + 1) * (polyR n).eval z := by
    have h := congrArg (Polynomial.eval z) (polyP_sub_SQ_eq n hn)
    simpa [eval_sub, eval_mul, eval_pow, eval_X] using h
  have hz1 : |z| ≤ 1 := le_trans hz_small (by norm_num)
  have hU_bd : |(polyU n).eval z| ≤ (128 : ℚ) ^ n := abs_eval_polyU_le n hn hz1
  have hR_bd : |(polyR n).eval z| ≤ (128 : ℚ) ^ n := abs_eval_polyR_le n hn hz1
  have hQ_bd : |(polyQ n).eval z| ≤ (32 : ℚ) ^ n := by
    have h := abs_eval_le_of_coeff_bound (natDegree_polyQ_le n) (by positivity)
      (fun k => abs_coeff_polyQ_le n k hn) hz1
    have hnat : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    have hq : ((n + 1 : ℕ) : ℚ) ≤ (2 : ℚ) ^ n := by exact_mod_cast hnat
    calc |(polyQ n).eval z| ≤ ((n + 1 : ℕ) : ℚ) * (16 : ℚ) ^ n := h
      _ ≤ (2 : ℚ) ^ n * (16 : ℚ) ^ n := by gcongr
      _ = (32 : ℚ) ^ n := by rw [← mul_pow]; norm_num
  set M := max (|z| ^ (2 * n + 1)) |z1|
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (le_max_right _ _)
  have hcube : ((Q_pair : ℚ) * α) ^ 3 - (P_pair : ℚ) ^ 3 =
      (Q_pair : ℚ) ^ 3 * (z ^ (2 * n + 1) * (polyU n).eval z) - (P_pair : ℚ) ^ 3 * z1 := by
    calc ((Q_pair : ℚ) * α) ^ 3 - (P_pair : ℚ) ^ 3
        = (Q_pair : ℚ) ^ 3 * (α ^ 3 - (1 - z)) + ((Q_pair : ℚ) ^ 3 * (1 - z) - (P_pair : ℚ) ^ 3) := by ring
      _ = (Q_pair : ℚ) ^ 3 * (z ^ (2 * n + 1) * (polyU n).eval z) + -(P_pair : ℚ) ^ 3 * z1 := by
          rw [hS_id, hrel]
      _ = _ := by ring
  have hQaP : |(Q_pair : ℚ) * α - (P_pair : ℚ)| ≤ 9 * (128 : ℚ) ^ n * PQ_bd * M := by
    have hfac : ((Q_pair : ℚ) * α) ^ 3 - (P_pair : ℚ) ^ 3 =
        ((Q_pair : ℚ) * α - (P_pair : ℚ)) * (((Q_pair : ℚ) * α) ^ 2 + ((Q_pair : ℚ) * α) * (P_pair : ℚ) + (P_pair : ℚ) ^ 2) := by
      ring
    have hFpos : 0 < ((Q_pair : ℚ) * α) ^ 2 + ((Q_pair : ℚ) * α) * (P_pair : ℚ) + (P_pair : ℚ) ^ 2 :=
      lt_of_lt_of_le (by positivity) hF_ge
    have hnum : |((Q_pair : ℚ) * α) ^ 3 - (P_pair : ℚ) ^ 3| ≤
        (P_pair : ℚ) ^ 2 * (9 * (128 : ℚ) ^ n * PQ_bd * M) := by
      rw [hcube]
      have hQ3 : (Q_pair : ℚ) ^ 3 ≤ 8 * (P_pair : ℚ) ^ 3 := by
        have h1 : (Q_pair : ℚ) ^ 3 ≤ (2 * (P_pair : ℚ)) ^ 3 := pow_le_pow_left₀ hQpos'.le hPQ_ratio 3
        linarith
      have ht1 : |(Q_pair : ℚ) ^ 3 * (z ^ (2 * n + 1) * (polyU n).eval z)| ≤
          8 * (P_pair : ℚ) ^ 3 * ((128 : ℚ) ^ n * M) := by
        rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hQpos']
        have hzpow : |z| ^ (2 * n + 1) ≤ M := le_max_left _ _
        calc (Q_pair : ℚ) ^ 3 * (|z| ^ (2 * n + 1) * |(polyU n).eval z|)
            ≤ (8 * (P_pair : ℚ) ^ 3) * (M * (128 : ℚ) ^ n) :=
              mul_le_mul hQ3 (mul_le_mul hzpow hU_bd (abs_nonneg _) hM0) (by positivity) (by positivity)
          _ = 8 * (P_pair : ℚ) ^ 3 * ((128 : ℚ) ^ n * M) := by ring
      have ht2 : |(P_pair : ℚ) ^ 3 * z1| ≤ (P_pair : ℚ) ^ 3 * ((128 : ℚ) ^ n * M) := by
        rw [abs_mul, abs_of_pos (pow_pos hPpos' 3)]
        have h1le : (1 : ℚ) ≤ (128 : ℚ) ^ n := one_le_pow₀ (by norm_num)
        calc (P_pair : ℚ) ^ 3 * |z1| ≤ (P_pair : ℚ) ^ 3 * (1 * M) := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
          _ ≤ (P_pair : ℚ) ^ 3 * ((128 : ℚ) ^ n * M) := by gcongr
      calc |(Q_pair : ℚ) ^ 3 * (z ^ (2 * n + 1) * (polyU n).eval z) - (P_pair : ℚ) ^ 3 * z1|
          ≤ |(Q_pair : ℚ) ^ 3 * (z ^ (2 * n + 1) * (polyU n).eval z)| + |(P_pair : ℚ) ^ 3 * z1| := abs_sub _ _
        _ ≤ 8 * (P_pair : ℚ) ^ 3 * ((128 : ℚ) ^ n * M) + (P_pair : ℚ) ^ 3 * ((128 : ℚ) ^ n * M) := add_le_add ht1 ht2
        _ = (P_pair : ℚ) ^ 2 * (9 * (128 : ℚ) ^ n * (P_pair : ℚ) * M) := by ring
        _ ≤ (P_pair : ℚ) ^ 2 * (9 * (128 : ℚ) ^ n * PQ_bd * M) := by gcongr
    have hmul_le : |(Q_pair : ℚ) * α - (P_pair : ℚ)| * (P_pair : ℚ) ^ 2 ≤
        (P_pair : ℚ) ^ 2 * (9 * (128 : ℚ) ^ n * PQ_bd * M) := by
      calc |(Q_pair : ℚ) * α - (P_pair : ℚ)| * (P_pair : ℚ) ^ 2
          ≤ |(Q_pair : ℚ) * α - (P_pair : ℚ)| *
            (((Q_pair : ℚ) * α) ^ 2 + ((Q_pair : ℚ) * α) * (P_pair : ℚ) + (P_pair : ℚ) ^ 2) :=
            mul_le_mul_of_nonneg_left hF_ge (abs_nonneg _)
        _ = |((Q_pair : ℚ) * α) ^ 3 - (P_pair : ℚ) ^ 3| := by
            rw [hfac, abs_mul, abs_of_pos hFpos]
        _ ≤ (P_pair : ℚ) ^ 2 * (9 * (128 : ℚ) ^ n * PQ_bd * M) := hnum
    have hP2pos : (0 : ℚ) < (P_pair : ℚ) ^ 2 := by positivity
    nlinarith
  have hdecomp : (Q_pair : ℚ) * (polyP n).eval z - (P_pair : ℚ) * (polyQ n).eval z =
      (Q_pair : ℚ) * (z ^ (2 * n + 1) * (polyR n).eval z) +
      (polyQ n).eval z * ((Q_pair : ℚ) * α - (P_pair : ℚ)) := by
    rw [← hP_id]; ring
  have hinner : |(Q_pair : ℚ) * (polyP n).eval z - (P_pair : ℚ) * (polyQ n).eval z| ≤
      10 * (4096 : ℚ) ^ n * PQ_bd * M := by
    rw [hdecomp]
    have ht1 : |(Q_pair : ℚ) * (z ^ (2 * n + 1) * (polyR n).eval z)| ≤
        (128 : ℚ) ^ n * PQ_bd * M := by
      rw [abs_mul, abs_mul, abs_pow, abs_of_pos hQpos']
      have hzpow : |z| ^ (2 * n + 1) ≤ M := le_max_left _ _
      calc (Q_pair : ℚ) * (|z| ^ (2 * n + 1) * |(polyR n).eval z|)
          ≤ PQ_bd * (M * (128 : ℚ) ^ n) :=
            mul_le_mul hQ_le (mul_le_mul hzpow hR_bd (abs_nonneg _) hM0) (by positivity) hPQ_bd
        _ = (128 : ℚ) ^ n * PQ_bd * M := by ring
    have ht2 : |(polyQ n).eval z * ((Q_pair : ℚ) * α - (P_pair : ℚ))| ≤
        9 * (4096 : ℚ) ^ n * PQ_bd * M := by
      rw [abs_mul]
      calc |(polyQ n).eval z| * |(Q_pair : ℚ) * α - (P_pair : ℚ)|
          ≤ (32 : ℚ) ^ n * (9 * (128 : ℚ) ^ n * PQ_bd * M) :=
            mul_le_mul hQ_bd hQaP (abs_nonneg _) (by positivity)
        _ = 9 * ((32 : ℚ) * 128) ^ n * PQ_bd * M := by rw [mul_pow]; ring
        _ = 9 * (4096 : ℚ) ^ n * PQ_bd * M := by norm_num
    have h128 : (128 : ℚ) ^ n ≤ (4096 : ℚ) ^ n := by gcongr; norm_num
    calc |(Q_pair : ℚ) * (z ^ (2 * n + 1) * (polyR n).eval z) +
          (polyQ n).eval z * ((Q_pair : ℚ) * α - (P_pair : ℚ))|
        ≤ |(Q_pair : ℚ) * (z ^ (2 * n + 1) * (polyR n).eval z)| +
          |(polyQ n).eval z * ((Q_pair : ℚ) * α - (P_pair : ℚ))| := abs_add_le _ _
      _ ≤ (128 : ℚ) ^ n * PQ_bd * M + 9 * (4096 : ℚ) ^ n * PQ_bd * M := add_le_add ht1 ht2
      _ ≤ (4096 : ℚ) ^ n * PQ_bd * M + 9 * (4096 : ℚ) ^ n * PQ_bd * M := by gcongr
      _ = 10 * (4096 : ℚ) ^ n * PQ_bd * M := by ring
  rw [hW, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos (by norm_num : (0 : ℚ) < 3)]
  have h3pow : (3 : ℚ) ^ (2 * n) = (9 : ℚ) ^ n := by rw [pow_mul]; norm_num
  rw [h3pow]
  have hDpow : |(D0 : ℚ)| ^ n ≤ H0 ^ n := pow_le_pow_left₀ (abs_nonneg _) hD0_le n
  have hconst : 10 * (9 : ℚ) ^ n * (4096 : ℚ) ^ n ≤ (1000000 : ℚ) ^ n := by
    have h10 : (10 : ℚ) ≤ (10 : ℚ) ^ n := le_self_pow₀ (by norm_num) (by omega)
    calc 10 * (9 : ℚ) ^ n * (4096 : ℚ) ^ n
        ≤ (10 : ℚ) ^ n * (9 : ℚ) ^ n * (4096 : ℚ) ^ n := by gcongr
      _ = (368640 : ℚ) ^ n := by rw [← mul_pow, ← mul_pow]; norm_num
      _ ≤ (1000000 : ℚ) ^ n := by gcongr; norm_num
  calc (9 : ℚ) ^ n * |(D0 : ℚ)| ^ n * |(Q_pair : ℚ) * (polyP n).eval z - (P_pair : ℚ) * (polyQ n).eval z|
      ≤ (9 : ℚ) ^ n * H0 ^ n * (10 * (4096 : ℚ) ^ n * PQ_bd * M) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hDpow (by positivity)) hinner (abs_nonneg _) (by positivity)
    _ = (10 * (9 : ℚ) ^ n * (4096 : ℚ) ^ n) * H0 ^ n * PQ_bd * M := by ring
    _ ≤ (1000000 : ℚ) ^ n * H0 ^ n * PQ_bd * M := by gcongr
lemma extract_subseq_of_finite {α : Type*} [Finite α] (f : ℕ → α) :
    ∃ a : α, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, f (φ k) = a := by
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber f
  have hinf : ∀ N : ℕ, ∃ n ≥ N, f n = a := by
    intro N
    by_contra h
    push Not at h
    have hsub : f ⁻¹' {a} ⊆ Set.Iio N := by
      intro n hn
      by_contra hlt
      exact h n (not_lt.1 hlt) hn
    exact (Set.infinite_coe_iff.1 ha) ((Set.finite_Iio N).subset hsub)
  let step : ℕ → ℕ := fun n => Classical.choose (hinf (n + 1))
  have hstep_ge : ∀ n, n + 1 ≤ step n := fun n => (Classical.choose_spec (hinf (n + 1))).1
  have hstep_eq : ∀ n, f (step n) = a := fun n => (Classical.choose_spec (hinf (n + 1))).2
  let φ : ℕ → ℕ := Nat.rec (step 0) (fun _ prev => step prev)
  refine ⟨a, φ, strictMono_nat_of_lt_succ (fun k => ?_), fun k => ?_⟩
  · change φ k < step (φ k)
    have := hstep_ge (φ k)
    omega
  · cases k with
    | zero => exact hstep_eq 0
    | succ k => exact hstep_eq (φ k)
lemma nat_prime_dvd_finset_prod {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℕ} {q : ℕ}
    (hq : q.Prime) (h : q ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, q ∣ f i := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at h
    exact absurd (Nat.le_of_dvd Nat.zero_lt_one h) (by have := hq.two_le; omega)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hq.dvd_mul.1 h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hid⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩
lemma nat_coprime_finset_prod {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℕ} {a : ℕ}
    (h : ∀ i ∈ s, Nat.Coprime a (f i)) : Nat.Coprime a (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    rw [Finset.prod_insert hb]
    exact (h b (Finset.mem_insert_self b s)).mul_right (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
lemma nat_finset_prod_dvd_of_coprime {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℕ} {n : ℕ}
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ n) : (∏ i ∈ s, f i) ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_a : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      nat_coprime_finset_prod fun i hi =>
        hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    exact hcop_a.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (fun i hi j hj hij => hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
          (fun i hi => hdvd i (Finset.mem_insert_of_mem hi)))
lemma nat_prod_factorization_eq_of_subset {S : Finset ℕ} {m : ℕ} (hm : 0 < m)
    (hsub : ∀ p, p.Prime → p ∣ m → p ∈ S) :
    m = ∏ p ∈ S, p ^ (m.factorization p) := by
  have hfac := Nat.factorization_prod_pow_eq_self hm.ne'
  have hsupp : m.factorization.support ⊆ S := by
    intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    exact hsub p hp.1 hp.2.1
  conv_lhs => rw [← hfac]; rw [Finsupp.prod]
  exact Finset.prod_subset hsupp (f := fun p => p ^ (m.factorization p)) (fun p _ hp => by
    have h0 : m.factorization p = 0 := Finsupp.notMem_support_iff.1 hp
    rw [h0, pow_zero])
lemma cube_decomp_of_isSUnit {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {m : ℕ} (hm : IsSUnit S m) :
    ∃ r t : ℕ, IsSUnit S r ∧ IsSUnit S t ∧ m = r * t ^ 3 ∧ r ≤ ∏ p ∈ S, p ^ 2 := by
  let r : ℕ := ∏ p ∈ S, p ^ (m.factorization p % 3)
  let t : ℕ := ∏ p ∈ S, p ^ (m.factorization p / 3)
  have hr_pos : 0 < r := Finset.prod_pos (fun p hp => pow_pos (hS p hp).pos _)
  have ht_pos : 0 < t := Finset.prod_pos (fun p hp => pow_pos (hS p hp).pos _)
  have hr_su : IsSUnit S r := by
    refine ⟨hr_pos, fun q hq hdvd => ?_⟩
    obtain ⟨p, hpS, hp_dvd⟩ := nat_prime_dvd_finset_prod hq hdvd
    have hqp := hq.dvd_of_dvd_pow hp_dvd
    rcases (hS p hpS).eq_one_or_self_of_dvd q hqp with h1 | heq
    · exact absurd h1 hq.ne_one
    · rw [heq]; exact hpS
  have ht_su : IsSUnit S t := by
    refine ⟨ht_pos, fun q hq hdvd => ?_⟩
    obtain ⟨p, hpS, hp_dvd⟩ := nat_prime_dvd_finset_prod hq hdvd
    have hqp := hq.dvd_of_dvd_pow hp_dvd
    rcases (hS p hpS).eq_one_or_self_of_dvd q hqp with h1 | heq
    · exact absurd h1 hq.ne_one
    · rw [heq]; exact hpS
  have hmul : m = r * t ^ 3 := by
    have hm_prod : m = ∏ p ∈ S, p ^ (m.factorization p) :=
      nat_prod_factorization_eq_of_subset hm.1 hm.2
    conv_lhs => rw [hm_prod]
    dsimp [r, t]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rw [← pow_mul, ← pow_add, mul_comm (m.factorization p / 3) 3, Nat.mod_add_div]
  have hr_le : r ≤ ∏ p ∈ S, p ^ 2 := by
    dsimp [r]
    apply Finset.prod_le_prod'
    intro p hp
    exact Nat.pow_le_pow_right (hS p hp).pos (by omega)
  exact ⟨r, t, hr_su, ht_su, hmul, hr_le⟩
lemma log_nat_eq_sum_factorization {S : Finset ℕ} {m : ℕ} (hm : 0 < m)
    (hsub : ∀ p, p.Prime → p ∣ m → p ∈ S) (hS : ∀ p ∈ S, p.Prime) :
    Real.log (m : ℝ) = ∑ p ∈ S, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hprod := nat_prod_factorization_eq_of_subset hm hsub
  have hcast : (m : ℝ) = ∏ p ∈ S, ((p : ℝ) ^ (m.factorization p)) := by
    conv_lhs => rw [hprod]
    push_cast
    rfl
  rw [hcast, Real.log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (hS p hp).ne_zero))]
  apply Finset.sum_congr rfl
  intro p _
  exact Real.log_pow (p : ℝ) (m.factorization p)
lemma int_eq_pow_mul_coprime (q : ℕ) (hq : q.Prime) (x : ℤ) (hx : x ≠ 0) :
    ∃ xr : ℤ, x = (q : ℤ) ^ (x.natAbs.factorization q) * xr ∧ ¬ (q : ℤ) ∣ xr ∧ xr ≠ 0 := by
  set v := x.natAbs.factorization q
  have hdvd_nat : q ^ v ∣ x.natAbs := Nat.ordProj_dvd x.natAbs q
  have hdvd : (q : ℤ) ^ v ∣ x :=
    Int.natAbs_dvd_natAbs.1 (by simpa [Int.natAbs_pow] using hdvd_nat : ((q : ℤ) ^ v).natAbs ∣ x.natAbs)
  obtain ⟨xr, hxr⟩ := hdvd
  have hxr_ne : xr ≠ 0 := fun h => hx (by rw [hxr, h, mul_zero])
  have hnotdvd : ¬ (q : ℤ) ∣ xr := by
    intro hqxr
    have hpow1 : (q : ℤ) ^ (v + 1) ∣ x := by
      rw [hxr, pow_succ]
      exact mul_dvd_mul_left _ hqxr
    have hpow1_nat : q ^ (v + 1) ∣ x.natAbs := by
      have := Int.natAbs_dvd_natAbs.2 hpow1
      simpa [Int.natAbs_pow] using this
    have hle := (hq.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.2 hx)).1 hpow1_nat
    omega
  exact ⟨xr, hxr, hnotdvd, hxr_ne⟩
lemma sunit3_log_contradiction {S1 : Finset ℕ} (hS1_prime : ∀ p ∈ S1, p.Prime)
    (h3_mem_S1 : 3 ∈ S1) {T_fin : Finset S1}
    {H0_v H1_v : ℕ} (hH0_ge2 : 2 ≤ H0_v) (hH1_ge2 : 2 ≤ H1_v)
    (hCbig_log : Real.log (10 ^ 20 : ℝ) ≤ Real.log (H0_v : ℝ) / 10)
    {N0 D0 N1 D1 P_pair Q_pair W : ℤ}
    (hD0_ne : D0 ≠ 0) (hD1_ne : D1 ≠ 0) (hN0_ne : N0 ≠ 0) (hN1_ne : N1 ≠ 0)
    (hP_pos : 0 < P_pair) (hQ_pos : 0 < Q_pair) (hW_ne : W ≠ 0)
    {PQ_bd : ℚ} (hPQ_bd_pos : (0 : ℝ) < (PQ_bd : ℝ))
    (hP_le_PQ : (P_pair : ℚ) ≤ PQ_bd) (hQ_le_PQ : (Q_pair : ℚ) ≤ PQ_bd)
    (hPQ_cub : (PQ_bd : ℝ) ^ 3 ≤ (H0_v : ℝ) * (H1_v : ℝ))
    (hN0_le : |(N0 : ℚ)| ≤ (H0_v : ℚ)) (hD0_le : |(D0 : ℚ)| ≤ (H0_v : ℚ))
    (hrel_PQ : (Q_pair : ℚ) ^ 3 * (1 - (N0 : ℚ) / (D0 : ℚ)) - (P_pair : ℚ) ^ 3 =
      -(P_pair : ℚ) ^ 3 * ((N1 : ℚ) / (D1 : ℚ)))
    {n_base n' : ℕ} (hn_ge50 : 50 ≤ n_base) (hn'_lo : n_base ≤ n') (hn'_hi : n' ≤ n_base + 1)
    (hn_upper : Real.log (H1_v : ℝ) ≤ (2 * (n_base : ℝ) + 2) * Real.log (H0_v : ℝ))
    (hn_lower : (2 * (n_base : ℝ)) * Real.log (H0_v : ℝ) ≤ Real.log (H1_v : ℝ))
    (hW_eq : (W : ℚ) = (3 : ℚ) ^ (2 * n') * (D0 : ℚ) ^ n' *
      ((Q_pair : ℚ) * (polyP n').eval ((N0 : ℚ) / (D0 : ℚ)) -
       (P_pair : ℚ) * (polyQ n').eval ((N0 : ℚ) / (D0 : ℚ))))
    {e0 e1 : S1 → ℕ} {lam_star : Option S1 → ℝ}
    (hlam_mem : ∀ v, 0 ≤ lam_star v)
    (hsum_star : ∑ v : Option S1, lam_star v = 1)
    (hT_fin : T_fin = Finset.univ.filter (fun p => 0 < lam_star (some p)))
    (hclose_p : ∀ p ∈ T_fin,
      (lam_star (some p) - 1 / (100 * (Fintype.card (Option S1) : ℝ))) * Real.log (H0_v : ℝ) ≤
        (e0 p : ℝ) * Real.log (p.1 : ℝ) ∧
      (lam_star (some p) - 1 / (100 * (Fintype.card (Option S1) : ℝ))) * Real.log (H1_v : ℝ) ≤
        (e1 p : ℝ) * Real.log (p.1 : ℝ))
    (hclose_none : 0 < lam_star none →
      |(N0 : ℚ) / (D0 : ℚ)| ≤ 1 / 4 ∧ |(N1 : ℚ) / (D1 : ℚ)| ≤ 1 / 4 ∧
      (H0_v : ℝ) / 2 ≤ (D0.natAbs : ℝ) ∧ (H1_v : ℝ) / 2 ≤ (D1.natAbs : ℝ) ∧
      (lam_star none - 1 / (100 * (Fintype.card (Option S1) : ℝ))) * Real.log (H0_v : ℝ) ≤
        Real.log (H0_v : ℝ) - Real.log (N0.natAbs : ℝ) ∧
      (lam_star none - 1 / (100 * (Fintype.card (Option S1) : ℝ))) * Real.log (H1_v : ℝ) ≤
        Real.log (H1_v : ℝ) - Real.log (N1.natAbs : ℝ))
    (hdvd_Tfin : ∀ p ∈ T_fin, (p.1 : ℤ) ^
      (if p.1 = 3 then min ((2 * n' + 1) * e0 p) (e1 p) - (18 * n' + 1)
       else min ((2 * n' + 1) * e0 p) (e1 p)) ∣ W) : False := by
  let s_card : ℕ := Fintype.card (Option S1)
  have hs_pos : 0 < s_card := Fintype.card_pos
  let δ : ℝ := 1 / (100 * (s_card : ℝ))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hn'_ge50 : 50 ≤ n' := le_trans hn_ge50 hn'_lo
  have hn'_ge1 : 1 ≤ n' := by omega
  have hH0p : (0 : ℝ) < (H0_v : ℝ) := by exact_mod_cast (show 0 < H0_v by omega)
  have hH1p : (0 : ℝ) < (H1_v : ℝ) := by exact_mod_cast (show 0 < H1_v by omega)
  have hlogH0 : 0 < Real.log (H0_v : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < H0_v by omega))
  have hlogH1 : 0 < Real.log (H1_v : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < H1_v by omega))
  let M_exp : S1 → ℕ := fun p =>
    if p.1 = 3 then min ((2 * n' + 1) * e0 p) (e1 p) - (18 * n' + 1)
    else min ((2 * n' + 1) * e0 p) (e1 p)
  have hprod_dvd_W : (∏ p ∈ T_fin, p.1 ^ (M_exp p)) ∣ W.natAbs := by
    apply nat_finset_prod_dvd_of_coprime
    · intro p _ q _ hne
      exact ((Nat.coprime_primes (hS1_prime p.1 p.2) (hS1_prime q.1 q.2)).2
        (fun h => hne (Subtype.ext h))).pow _ _
    · intro p hp
      have h1 : (p.1 : ℤ) ^ (M_exp p) ∣ W := hdvd_Tfin p hp
      have h2 := Int.natAbs_dvd_natAbs.2 h1
      simpa [Int.natAbs_pow] using h2
  have hprod_le_W : ((∏ p ∈ T_fin, p.1 ^ (M_exp p) : ℕ) : ℝ) ≤ (W.natAbs : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.2 hW_ne) hprod_dvd_W
  have hlog_lhs : ∑ p ∈ T_fin, (M_exp p : ℝ) * Real.log (p.1 : ℝ) ≤ Real.log (W.natAbs : ℝ) := by
    have h1 : Real.log ((∏ p ∈ T_fin, p.1 ^ (M_exp p) : ℕ) : ℝ) ≤ Real.log (W.natAbs : ℝ) :=
      Real.log_le_log (by exact_mod_cast Finset.prod_pos (fun (p : S1) _ => pow_pos (hS1_prime p.1 p.2).pos _)) hprod_le_W
    rw [Nat.cast_prod, Real.log_prod (fun (p : S1) _ => by exact_mod_cast (pow_pos (hS1_prime p.1 p.2).pos _).ne')] at h1
    simpa [Real.log_pow] using h1
  have h2n_nn : (0 : ℝ) ≤ 2 * (n' : ℝ) - 2 := by
    have h50 : (50 : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hn'_ge50
    linarith
  have h2n : (2 * (n' : ℝ) - 2) * Real.log (H0_v : ℝ) ≤ Real.log (H1_v : ℝ) := by
    have hle : (2 * (n' : ℝ) - 2) ≤ 2 * (n_base : ℝ) := by
      have hhi : (n' : ℝ) ≤ (n_base : ℝ) + 1 := by exact_mod_cast hn'_hi
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right hle hlogH0.le) hn_lower
  have hmin_ge : ∀ p ∈ T_fin,
      (2 * (n' : ℝ) - 2) * (lam_star (some p) - δ) * Real.log (H0_v : ℝ) ≤
        ((min ((2 * n' + 1) * e0 p) (e1 p) : ℕ) : ℝ) * Real.log (p.1 : ℝ) := by
    intro p hp
    have ⟨h0, h1⟩ := hclose_p p hp
    have hlogp_nn : 0 ≤ Real.log (p.1 : ℝ) := Real.log_nonneg (by exact_mod_cast (hS1_prime p.1 p.2).one_lt.le)
    rw [Nat.cast_min, min_mul_of_nonneg _ _ hlogp_nn]
    apply le_min
    · push_cast
      by_cases hsign : 0 ≤ lam_star (some p) - δ
      · have hprod_nn : 0 ≤ (lam_star (some p) - δ) * Real.log (H0_v : ℝ) := mul_nonneg hsign hlogH0.le
        have hstep : (2 * (n' : ℝ) - 2) * (lam_star (some p) - δ) * Real.log (H0_v : ℝ) ≤
            (2 * (n' : ℝ) + 1) * ((lam_star (some p) - δ) * Real.log (H0_v : ℝ)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) hprod_nn
        calc (2 * (n' : ℝ) - 2) * (lam_star (some p) - δ) * Real.log (H0_v : ℝ)
            ≤ (2 * (n' : ℝ) + 1) * ((lam_star (some p) - δ) * Real.log (H0_v : ℝ)) := hstep
          _ ≤ (2 * (n' : ℝ) + 1) * ((e0 p : ℝ) * Real.log (p.1 : ℝ)) :=
              mul_le_mul_of_nonneg_left h0 (by positivity)
          _ = _ := by ring
      · push Not at hsign
        have hpos_r : 0 ≤ (2 * (n' : ℝ) + 1) * (e0 p : ℝ) * Real.log (p.1 : ℝ) := by positivity
        have hneg : (2 * (n' : ℝ) - 2) * (lam_star (some p) - δ) * Real.log (H0_v : ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h2n_nn hsign.le) hlogH0.le
        exact le_trans hneg hpos_r
    · by_cases hsign : 0 ≤ lam_star (some p) - δ
      · calc (2 * (n' : ℝ) - 2) * (lam_star (some p) - δ) * Real.log (H0_v : ℝ)
            = (lam_star (some p) - δ) * ((2 * (n' : ℝ) - 2) * Real.log (H0_v : ℝ)) := by ring
          _ ≤ (lam_star (some p) - δ) * Real.log (H1_v : ℝ) := mul_le_mul_of_nonneg_left h2n hsign
          _ ≤ (e1 p : ℝ) * Real.log (p.1 : ℝ) := h1
      · push Not at hsign
        have hpos_r : 0 ≤ (e1 p : ℝ) * Real.log (p.1 : ℝ) := by positivity
        have hneg : (2 * (n' : ℝ) - 2) * (lam_star (some p) - δ) * Real.log (H0_v : ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h2n_nn hsign.le) hlogH0.le
        exact le_trans hneg hpos_r
  have hlhs_lower : (2 * (n' : ℝ) - 2) * (∑ p ∈ T_fin, (lam_star (some p) - δ)) * Real.log (H0_v : ℝ) -
      (18 * (n' : ℝ) + 1) * Real.log 3 ≤ ∑ p ∈ T_fin, (M_exp p : ℝ) * Real.log (p.1 : ℝ) := by
    have hsub_le : ∀ p ∈ T_fin,
        ((min ((2 * n' + 1) * e0 p) (e1 p) : ℕ) : ℝ) * Real.log (p.1 : ℝ) -
        (if p.1 = 3 then (18 * (n' : ℝ) + 1) * Real.log 3 else 0) ≤ (M_exp p : ℝ) * Real.log (p.1 : ℝ) := by
      intro p _
      dsimp [M_exp]
      split_ifs with hp3
      · rw [hp3]; simp only [Nat.cast_ofNat]
        have h1 : ((min ((2 * n' + 1) * e0 p) (e1 p) : ℕ) : ℝ) - (18 * (n' : ℝ) + 1) ≤
            ((min ((2 * n' + 1) * e0 p) (e1 p) - (18 * n' + 1) : ℕ) : ℝ) := by
          by_cases hle : 18 * n' + 1 ≤ min ((2 * n' + 1) * e0 p) (e1 p)
          · rw [Nat.cast_sub hle]; push_cast; linarith
          · push Not at hle
            have : min ((2 * n' + 1) * e0 p) (e1 p) - (18 * n' + 1) = 0 := Nat.sub_eq_zero_of_le hle.le
            rw [this, Nat.cast_zero]
            have hlt : ((min ((2 * n' + 1) * e0 p) (e1 p) : ℕ) : ℝ) < (18 * (n' : ℝ) + 1) := by exact_mod_cast hle
            linarith
        have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
        nlinarith only [h1, hlog3]
      · linarith
    have hsum_pen : ∑ p ∈ T_fin, (if p.1 = 3 then (18 * (n' : ℝ) + 1) * Real.log 3 else 0) ≤
        (18 * (n' : ℝ) + 1) * Real.log 3 := by
      have hsub : T_fin.filter (fun p : S1 => p.1 = 3) ⊆ {⟨3, h3_mem_S1⟩} := by
        intro p hp; rw [Finset.mem_filter] at hp; rw [Finset.mem_singleton]; exact Subtype.ext hp.2
      rw [← Finset.sum_filter]
      calc ∑ _p ∈ T_fin.filter (fun p : S1 => p.1 = 3), (18 * (n' : ℝ) + 1) * Real.log 3
          ≤ ∑ _p ∈ ({⟨3, h3_mem_S1⟩} : Finset S1), (18 * (n' : ℝ) + 1) * Real.log 3 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))
        _ = (18 * (n' : ℝ) + 1) * Real.log 3 := by simp
    have hsum1 := Finset.sum_le_sum hmin_ge
    have hsum2 := Finset.sum_le_sum hsub_le
    rw [Finset.sum_sub_distrib] at hsum2
    have hfac : ∑ p ∈ T_fin, ((2 * (n' : ℝ) - 2) * (lam_star (some p) - δ) * Real.log (H0_v : ℝ)) =
        (2 * (n' : ℝ) - 2) * (∑ p ∈ T_fin, (lam_star (some p) - δ)) * Real.log (H0_v : ℝ) := by
      rw [Finset.mul_sum, Finset.sum_mul]
    linarith only [hsum1, hsum2, hsum_pen, hfac]
  have hlog_PQ : Real.log (PQ_bd : ℝ) ≤ (Real.log (H0_v : ℝ) + Real.log (H1_v : ℝ)) / 3 := by
    have hlog3 : 3 * Real.log (PQ_bd : ℝ) ≤ Real.log (H0_v : ℝ) + Real.log (H1_v : ℝ) := by
      calc 3 * Real.log (PQ_bd : ℝ) = Real.log ((PQ_bd : ℝ) ^ 3) := (Real.log_pow _ 3).symm
        _ ≤ Real.log ((H0_v : ℝ) * (H1_v : ℝ)) := Real.log_le_log (by positivity) hPQ_cub
        _ = Real.log (H0_v : ℝ) + Real.log (H1_v : ℝ) := Real.log_mul hH0p.ne' hH1p.ne'
    linarith
  have hlog_W_ub : Real.log (W.natAbs : ℝ) ≤
      (n' : ℝ) * Real.log 1000000 + (n' : ℝ) * Real.log (H0_v : ℝ) +
      (Real.log (H0_v : ℝ) + Real.log (H1_v : ℝ)) / 3 -
      (if 0 < lam_star none then (2 * (n' : ℝ) - 2) * (lam_star none - δ) * Real.log (H0_v : ℝ) - (2 * (n' : ℝ) + 1) * Real.log 2 else 0) := by
    have hW_pos_r : (0 : ℝ) < (W.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 hW_ne
    have hPQ_nn : (0 : ℚ) ≤ PQ_bd := by exact_mod_cast hPQ_bd_pos.le
    split_ifs with hinf_pos
    · obtain ⟨hz0_sm, hz1_sm, hC0_ge, hC1_ge, hlam0, hlam1⟩ := hclose_none hinf_pos
      have hPQ_rat : (Q_pair : ℚ) ≤ 2 * (P_pair : ℚ) := by
        have hcube_rat : (Q_pair : ℚ) ^ 3 * (1 - (N0 : ℚ) / (D0 : ℚ)) = (P_pair : ℚ) ^ 3 * (1 - (N1 : ℚ) / (D1 : ℚ)) := by
          linarith [hrel_PQ]
        have h10_ge : (3 / 4 : ℚ) ≤ 1 - (N0 : ℚ) / (D0 : ℚ) := by linarith [(abs_le.1 hz0_sm).2]
        have h11_le : 1 - (N1 : ℚ) / (D1 : ℚ) ≤ 5 / 4 := by linarith [(abs_le.1 hz1_sm).1]
        have hPpos' : (0 : ℚ) < (P_pair : ℚ) := by exact_mod_cast hP_pos
        have hQpos' : (0 : ℚ) < (Q_pair : ℚ) := by exact_mod_cast hQ_pos
        have hcub_le : (Q_pair : ℚ) ^ 3 ≤ (2 * (P_pair : ℚ)) ^ 3 := by
          have hP3 : 0 < (P_pair : ℚ) ^ 3 := pow_pos hPpos' 3
          have hQ3 : 0 < (Q_pair : ℚ) ^ 3 := pow_pos hQpos' 3
          have h34 : (3 / 4 : ℚ) * (Q_pair : ℚ) ^ 3 ≤ (5 / 4 : ℚ) * (P_pair : ℚ) ^ 3 := by
            calc (3 / 4 : ℚ) * (Q_pair : ℚ) ^ 3
                ≤ (Q_pair : ℚ) ^ 3 * (1 - (N0 : ℚ) / (D0 : ℚ)) := by nlinarith only [h10_ge, hQ3]
              _ = (P_pair : ℚ) ^ 3 * (1 - (N1 : ℚ) / (D1 : ℚ)) := hcube_rat
              _ ≤ (5 / 4 : ℚ) * (P_pair : ℚ) ^ 3 := by nlinarith only [h11_le, hP3]
          have h8 : (2 * (P_pair : ℚ)) ^ 3 = 8 * (P_pair : ℚ) ^ 3 := by ring
          linarith only [h34, hP3, h8]
        by_contra hgt; push Not at hgt
        have hgt3 : (2 * (P_pair : ℚ)) ^ 3 < (Q_pair : ℚ) ^ 3 := pow_lt_pow_left₀ hgt (by positivity) (by decide)
        exact not_lt_of_ge hcub_le hgt3
      have hW_bd := arch_bound_W_small_z hn'_ge1 hD0_ne hD1_ne hP_pos hQ_pos
        (by positivity) hPQ_nn hD0_le hP_le_PQ hQ_le_PQ hPQ_rat hz0_sm hrel_PQ hW_eq
      have hW_bd_r : (W.natAbs : ℝ) ≤ (1000000 : ℝ) ^ n' * (H0_v : ℝ) ^ n' * (PQ_bd : ℝ) *
          max (|(N0 : ℝ) / (D0 : ℝ)| ^ (2 * n' + 1)) |(N1 : ℝ) / (D1 : ℝ)| := by
        have h1 : (W.natAbs : ℚ) = |(W : ℚ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [← h1] at hW_bd; exact_mod_cast hW_bd
      have hM_pos : 0 < max (|(N0 : ℝ) / (D0 : ℝ)| ^ (2 * n' + 1)) |(N1 : ℝ) / (D1 : ℝ)| :=
        lt_of_lt_of_le (abs_pos.2 (div_ne_zero (by exact_mod_cast hN1_ne) (by exact_mod_cast hD1_ne))) (le_max_right _ _)
      have hlog_W := Real.log_le_log hW_pos_r hW_bd_r
      rw [Real.log_mul (by positivity) hM_pos.ne', Real.log_mul (by positivity) hPQ_bd_pos.ne',
          Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog_W
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hN0_pos : (0 : ℝ) < (N0.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 hN0_ne
      have hN1_pos : (0 : ℝ) < (N1.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 hN1_ne
      have hD0_pos : (0 : ℝ) < (D0.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 hD0_ne
      have hD1_pos : (0 : ℝ) < (D1.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 hD1_ne
      have hlog_z0 : Real.log (|(N0 : ℝ) / (D0 : ℝ)| ^ (2 * n' + 1)) ≤
          (2 * (n' : ℝ) + 1) * Real.log 2 - (2 * (n' : ℝ) - 2) * (lam_star none - δ) * Real.log (H0_v : ℝ) := by
        by_cases hs : 0 ≤ lam_star none - δ
        · have hz0_le : |(N0 : ℝ) / (D0 : ℝ)| ≤ 2 * ((N0.natAbs : ℝ) / (H0_v : ℝ)) := by
            rw [abs_div, ← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs,
                Int.cast_natCast, Int.cast_natCast, div_le_iff₀ hD0_pos]
            calc (N0.natAbs : ℝ) = 2 * ((N0.natAbs : ℝ) / (H0_v : ℝ)) * ((H0_v : ℝ) / 2) := by field_simp
              _ ≤ 2 * ((N0.natAbs : ℝ) / (H0_v : ℝ)) * (D0.natAbs : ℝ) :=
                  mul_le_mul_of_nonneg_left hC0_ge (by positivity)
          have hpos_z0 : 0 < |(N0 : ℝ) / (D0 : ℝ)| := abs_pos.2 (div_ne_zero (by exact_mod_cast hN0_ne) (by exact_mod_cast hD0_ne))
          have hlog1 : Real.log |(N0 : ℝ) / (D0 : ℝ)| ≤ Real.log 2 + Real.log (N0.natAbs : ℝ) - Real.log (H0_v : ℝ) := by
            have h := Real.log_le_log hpos_z0 hz0_le
            rw [Real.log_mul (by norm_num) (div_ne_zero hN0_pos.ne' hH0p.ne'), Real.log_div hN0_pos.ne' hH0p.ne'] at h
            linarith only [h]
          rw [Real.log_pow]; push_cast
          have hlog1' : Real.log |(N0 : ℝ) / (D0 : ℝ)| ≤ Real.log 2 - (lam_star none - δ) * Real.log (H0_v : ℝ) := by
            linarith only [hlog1, hlam0]
          have h2n1_nn : (0 : ℝ) ≤ 2 * (n' : ℝ) + 1 := by positivity
          have hm1 : (2 * (n' : ℝ) + 1) * Real.log |(N0 : ℝ) / (D0 : ℝ)| ≤
              (2 * (n' : ℝ) + 1) * (Real.log 2 - (lam_star none - δ) * Real.log (H0_v : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog1' h2n1_nn
          have hprod_nn : 0 ≤ (lam_star none - δ) * Real.log (H0_v : ℝ) := mul_nonneg hs hlogH0.le
          have hm2 : (2 * (n' : ℝ) - 2) * ((lam_star none - δ) * Real.log (H0_v : ℝ)) ≤
              (2 * (n' : ℝ) + 1) * ((lam_star none - δ) * Real.log (H0_v : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) hprod_nn
          linarith only [hm1, hm2]
        · push Not at hs
          have hz0_lt1 : |(N0 : ℝ) / (D0 : ℝ)| ≤ 1 := by
            have : |(N0 : ℚ) / (D0 : ℚ)| ≤ 1 := le_trans hz0_sm (by norm_num)
            exact_mod_cast this
          have hlog_le0 : Real.log (|(N0 : ℝ) / (D0 : ℝ)| ^ (2 * n' + 1)) ≤ 0 := by
            rw [Real.log_pow]; exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (Real.log_nonpos (abs_nonneg _) hz0_lt1)
          have hneg : (2 * (n' : ℝ) - 2) * (lam_star none - δ) * Real.log (H0_v : ℝ) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h2n_nn hs.le) hlogH0.le
          have hpos2 : 0 ≤ (2 * (n' : ℝ) + 1) * Real.log 2 := by positivity
          linarith only [hlog_le0, hneg, hpos2]
      have hlog_z1 : Real.log |(N1 : ℝ) / (D1 : ℝ)| ≤
          (2 * (n' : ℝ) + 1) * Real.log 2 - (2 * (n' : ℝ) - 2) * (lam_star none - δ) * Real.log (H0_v : ℝ) := by
        by_cases hs : 0 ≤ lam_star none - δ
        · have hz1_le : |(N1 : ℝ) / (D1 : ℝ)| ≤ 2 * ((N1.natAbs : ℝ) / (H1_v : ℝ)) := by
            rw [abs_div, ← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs,
                Int.cast_natCast, Int.cast_natCast, div_le_iff₀ hD1_pos]
            calc (N1.natAbs : ℝ) = 2 * ((N1.natAbs : ℝ) / (H1_v : ℝ)) * ((H1_v : ℝ) / 2) := by field_simp
              _ ≤ 2 * ((N1.natAbs : ℝ) / (H1_v : ℝ)) * (D1.natAbs : ℝ) :=
                  mul_le_mul_of_nonneg_left hC1_ge (by positivity)
          have hpos_z1 : 0 < |(N1 : ℝ) / (D1 : ℝ)| := abs_pos.2 (div_ne_zero (by exact_mod_cast hN1_ne) (by exact_mod_cast hD1_ne))
          have hlog1 : Real.log |(N1 : ℝ) / (D1 : ℝ)| ≤ Real.log 2 + Real.log (N1.natAbs : ℝ) - Real.log (H1_v : ℝ) := by
            have h := Real.log_le_log hpos_z1 hz1_le
            rw [Real.log_mul (by norm_num) (div_ne_zero hN1_pos.ne' hH1p.ne'), Real.log_div hN1_pos.ne' hH1p.ne'] at h
            linarith only [h]
          have h2n_m : (2 * (n' : ℝ) - 2) * (lam_star none - δ) * Real.log (H0_v : ℝ) ≤ (lam_star none - δ) * Real.log (H1_v : ℝ) := by
            calc _ = (lam_star none - δ) * ((2 * (n' : ℝ) - 2) * Real.log (H0_v : ℝ)) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left h2n hs
          nlinarith only [hlog1, hlam1, h2n_m, hlog2_nn, h2n_nn]
        · push Not at hs
          have hz1_lt1 : |(N1 : ℝ) / (D1 : ℝ)| ≤ 1 := by
            have : |(N1 : ℚ) / (D1 : ℚ)| ≤ 1 := le_trans hz1_sm (by norm_num)
            exact_mod_cast this
          have hlog_le0 : Real.log |(N1 : ℝ) / (D1 : ℝ)| ≤ 0 := Real.log_nonpos (abs_nonneg _) hz1_lt1
          have hneg : (2 * (n' : ℝ) - 2) * (lam_star none - δ) * Real.log (H0_v : ℝ) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h2n_nn hs.le) hlogH0.le
          have hpos2 : 0 ≤ (2 * (n' : ℝ) + 1) * Real.log 2 := by positivity
          linarith only [hlog_le0, hneg, hpos2]
      have hlog_max : Real.log (max (|(N0 : ℝ) / (D0 : ℝ)| ^ (2 * n' + 1)) |(N1 : ℝ) / (D1 : ℝ)|) ≤
          (2 * (n' : ℝ) + 1) * Real.log 2 - (2 * (n' : ℝ) - 2) * (lam_star none - δ) * Real.log (H0_v : ℝ) := by
        rcases max_choice (|(N0 : ℝ) / (D0 : ℝ)| ^ (2 * n' + 1)) |(N1 : ℝ) / (D1 : ℝ)| with h | h <;> rw [h]
        · exact hlog_z0
        · exact hlog_z1
      linarith only [hlog_W, hlog_PQ, hlog_max]
    · have hW_bd := arch_bound_W_trivial hn'_ge1 hD0_ne (by positivity) hPQ_nn
        hN0_le hD0_le (by rw [abs_of_pos (by exact_mod_cast hP_pos)]; exact hP_le_PQ)
        (by rw [abs_of_pos (by exact_mod_cast hQ_pos)]; exact hQ_le_PQ) hW_eq
      have hW_bd_r : (W.natAbs : ℝ) ≤ (1000000 : ℝ) ^ n' * (H0_v : ℝ) ^ n' * (PQ_bd : ℝ) := by
        have h1 : (W.natAbs : ℚ) = |(W : ℚ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [← h1] at hW_bd
        have h1024 : (1024 : ℚ) ^ n' ≤ (1000000 : ℚ) ^ n' := by gcongr; norm_num
        have h2 : (W.natAbs : ℚ) ≤ (1000000 : ℚ) ^ n' * (H0_v : ℚ) ^ n' * PQ_bd :=
          le_trans hW_bd (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1024 (by positivity)) hPQ_nn)
        exact_mod_cast h2
      have hlog_W := Real.log_le_log hW_pos_r hW_bd_r
      rw [Real.log_mul (by positivity) hPQ_bd_pos.ne', Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow] at hlog_W
      linarith only [hlog_W, hlog_PQ]
  have hsum_active : 1 - (s_card : ℝ) * δ ≤
      (∑ p ∈ T_fin, (lam_star (some p) - δ)) + (if 0 < lam_star none then lam_star none - δ else 0) := by
    have hsplit : ∑ v : Option S1, lam_star v = lam_star none + ∑ p ∈ T_fin, lam_star (some p) := by
      rw [Fintype.sum_option]; congr 1
      rw [hT_fin, Finset.sum_subset (Finset.filter_subset _ _)]
      intro p _ hp
      rw [Finset.mem_filter] at hp
      have hnn : 0 ≤ lam_star (some p) := hlam_mem (some p)
      have hle0 : lam_star (some p) ≤ 0 := by
        by_contra hgt; push Not at hgt; exact hp ⟨Finset.mem_univ p, hgt⟩
      linarith only [hnn, hle0]
    have hnone_nn : 0 ≤ lam_star none := hlam_mem none
    have hcard_le : (T_fin.card : ℝ) + (if 0 < lam_star none then (1 : ℝ) else 0) ≤ (s_card : ℝ) := by
      have h1 : T_fin.card ≤ Fintype.card S1 := Finset.card_le_univ _
      have h2 : s_card = Fintype.card S1 + 1 := Fintype.card_option
      split_ifs
      · have : T_fin.card + 1 ≤ s_card := by omega
        exact_mod_cast this
      · have : T_fin.card ≤ s_card := by omega
        have hcast : (T_fin.card : ℝ) ≤ (s_card : ℝ) := by exact_mod_cast this
        linarith only [hcast]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    split_ifs with hinf_pos
    · have hcard1 : (T_fin.card : ℝ) + 1 ≤ (s_card : ℝ) := by simpa [hinf_pos] using hcard_le
      have hδle : (T_fin.card : ℝ) * δ + δ ≤ (s_card : ℝ) * δ := by nlinarith only [hcard1, hδ_pos]
      linarith only [hsum_star, hsplit, hδle]
    · have h0 : lam_star none = 0 := by linarith only [hnone_nn, hinf_pos]
      have hcard0 : (T_fin.card : ℝ) ≤ (s_card : ℝ) := by simpa [hinf_pos] using hcard_le
      have hδle : (T_fin.card : ℝ) * δ ≤ (s_card : ℝ) * δ := by nlinarith only [hcard0, hδ_pos]
      linarith only [hsum_star, hsplit, h0, hδle]
  have hsδ : (s_card : ℝ) * δ = 1 / 100 := by
    dsimp [δ]
    have hsne : (s_card : ℝ) ≠ 0 := by exact_mod_cast hs_pos.ne'
    field_simp
  have hcomb : (2 * (n' : ℝ) - 2) * (99 / 100 : ℝ) * Real.log (H0_v : ℝ) ≤
      (n' : ℝ) * Real.log 1000000 + (18 * (n' : ℝ) + 1) * Real.log 3 + (2 * (n' : ℝ) + 1) * Real.log 2 +
      (n' : ℝ) * Real.log (H0_v : ℝ) + (Real.log (H0_v : ℝ) + Real.log (H1_v : ℝ)) / 3 := by
    have h1 : (2 * (n' : ℝ) - 2) * (99 / 100 : ℝ) * Real.log (H0_v : ℝ) ≤
        (2 * (n' : ℝ) - 2) * ((∑ p ∈ T_fin, (lam_star (some p) - δ)) +
          (if 0 < lam_star none then lam_star none - δ else 0)) * Real.log (H0_v : ℝ) := by
      have h99 : (99 / 100 : ℝ) ≤ (∑ p ∈ T_fin, (lam_star (some p) - δ)) +
          (if 0 < lam_star none then lam_star none - δ else 0) := by linarith only [hsum_active, hsδ]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h99 h2n_nn) hlogH0.le
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    split_ifs at h1 hlog_W_ub with hinf_pos
    · linarith only [h1, hlhs_lower, hlog_lhs, hlog_W_ub]
    · have h2p : 0 ≤ (2 * (n' : ℝ) + 1) * Real.log 2 := by positivity
      linarith only [h1, hlhs_lower, hlog_lhs, hlog_W_ub, h2p]
  have hconst_log : (n' : ℝ) * Real.log 1000000 + (18 * (n' : ℝ) + 1) * Real.log 3 + (2 * (n' : ℝ) + 1) * Real.log 2 ≤
      (n' : ℝ) * Real.log (10 ^ 20 : ℝ) := by
    have hbig : (1000000 : ℝ) * (3 : ℝ) ^ 19 * (2 : ℝ) ^ 3 ≤ (10 ^ 20 : ℝ) := by norm_num
    have hlog_big : Real.log 1000000 + 19 * Real.log 3 + 3 * Real.log 2 ≤ Real.log (10 ^ 20 : ℝ) := by
      have h := Real.log_le_log (by positivity) hbig
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow] at h
      push_cast at h; linarith only [h]
    have hn'1 : (1 : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hn'_ge1
    have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith only [hlog_big, hn'1, hlog3_nn, hlog2_nn]
  have hn_hi_r : (n_base : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hn'_lo
  have hn'_50_r : (50 : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hn'_ge50
  have hn'_nn : (0 : ℝ) ≤ (n' : ℝ) := by linarith only [hn'_50_r]
  have hCbig_n : (n' : ℝ) * Real.log (10 ^ 20 : ℝ) ≤ (n' : ℝ) * (Real.log (H0_v : ℝ) / 10) :=
    mul_le_mul_of_nonneg_left hCbig_log hn'_nn
  have hH1_n : Real.log (H1_v : ℝ) ≤ (2 * (n' : ℝ) + 2) * Real.log (H0_v : ℝ) :=
    le_trans hn_upper (mul_le_mul_of_nonneg_right (by linarith only [hn_hi_r]) hlogH0.le)
  have hcoeff : (53 / 30 * (n' : ℝ) + 1) < (2 * (n' : ℝ) - 2) * (99 / 100 : ℝ) := by
    linarith only [hn'_50_r]
  have hstrict : (53 / 30 * (n' : ℝ) + 1) * Real.log (H0_v : ℝ) <
      (2 * (n' : ℝ) - 2) * (99 / 100 : ℝ) * Real.log (H0_v : ℝ) :=
    mul_lt_mul_of_pos_right hcoeff hlogH0
  have hlt_contra : (2 * (n' : ℝ) - 2) * (99 / 100 : ℝ) * Real.log (H0_v : ℝ) <
      (2 * (n' : ℝ) - 2) * (99 / 100 : ℝ) * Real.log (H0_v : ℝ) := by
    calc (2 * (n' : ℝ) - 2) * (99 / 100 : ℝ) * Real.log (H0_v : ℝ)
        ≤ ((n' : ℝ) * Real.log 1000000 + (18 * (n' : ℝ) + 1) * Real.log 3 + (2 * (n' : ℝ) + 1) * Real.log 2) +
          (n' : ℝ) * Real.log (H0_v : ℝ) + (Real.log (H0_v : ℝ) + Real.log (H1_v : ℝ)) / 3 := hcomb
      _ ≤ (n' : ℝ) * (Real.log (H0_v : ℝ) / 10) +
          (n' : ℝ) * Real.log (H0_v : ℝ) + (Real.log (H0_v : ℝ) + (2 * (n' : ℝ) + 2) * Real.log (H0_v : ℝ)) / 3 := by
            have h1 := le_trans hconst_log hCbig_n
            have h2 : (Real.log (H0_v : ℝ) + Real.log (H1_v : ℝ)) / 3 ≤
                (Real.log (H0_v : ℝ) + (2 * (n' : ℝ) + 2) * Real.log (H0_v : ℝ)) / 3 :=
              div_le_div_of_nonneg_right (add_le_add le_rfl hH1_n) (by norm_num)
            exact add_le_add (add_le_add h1 le_rfl) h2
      _ = (53 / 30 * (n' : ℝ) + 1) * Real.log (H0_v : ℝ) := by ring
      _ < (2 * (n' : ℝ) - 2) * (99 / 100 : ℝ) * Real.log (H0_v : ℝ) := hstrict
  exact lt_irrefl _ hlt_contra
private def redPart (m q : ℕ) : ℕ := m / q ^ m.factorization q
private lemma sunit3_pair_contra {S1 : Finset ℕ} (hS1_prime : ∀ p ∈ S1, p.Prime) (h3_mem_S1 : 3 ∈ S1)
    {A B C_int : ℤ} (hA_ne : A ≠ 0) (hC_ne : C_int ≠ 0)
    {x0 y0 z0 x1 y1 z1 H0_v H1_v : ℕ}
    (hx0_pos : 0 < x0) (hz0_pos : 0 < z0) (hx1_pos : 0 < x1) (hz1_pos : 0 < z1)
    (heq0 : A * (x0 : ℤ) ^ 3 + B * (y0 : ℤ) ^ 3 = C_int * (z0 : ℤ) ^ 3)
    (heq1 : A * (x1 : ℤ) ^ 3 + B * (y1 : ℤ) ^ 3 = C_int * (z1 : ℤ) ^ 3)
    (hH0_ge2 : 2 ≤ H0_v) (hH1_ge2 : 2 ≤ H1_v) (hH1_huge : H0_v ^ 100 ≤ H1_v)
    (hCbig_log : Real.log (10 ^ 20 : ℝ) ≤ Real.log (H0_v : ℝ) / 10)
    (hBY0_pos : 0 < (B * (y0 : ℤ) ^ 3).natAbs) (hCZ0_pos : 0 < (C_int * (z0 : ℤ) ^ 3).natAbs)
    (hBY1_pos : 0 < (B * (y1 : ℤ) ^ 3).natAbs) (hCZ1_pos : 0 < (C_int * (z1 : ℤ) ^ 3).natAbs)
    (hH0_bd : (A * (x0 : ℤ) ^ 3).natAbs ≤ H0_v ∧ (B * (y0 : ℤ) ^ 3).natAbs ≤ H0_v ∧ (C_int * (z0 : ℤ) ^ 3).natAbs ≤ H0_v)
    (hH1_bd : (A * (x1 : ℤ) ^ 3).natAbs ≤ H1_v ∧ (B * (y1 : ℤ) ^ 3).natAbs ≤ H1_v ∧ (C_int * (z1 : ℤ) ^ 3).natAbs ≤ H1_v)
    {lam_star : Option S1 → ℝ} (hlam_nn : ∀ v, 0 ≤ lam_star v) (hsum_star : ∑ v : Option S1, lam_star v = 1)
    {T_fin : Finset S1} (hT_fin : T_fin = Finset.univ.filter (fun p : S1 => 0 < lam_star (some p)))
    {e0 e1 : S1 → ℕ}
    (hvX_eq : ∀ p ∈ T_fin, x0.factorization p.1 = x1.factorization p.1)
    (hvZ_eq : ∀ p ∈ T_fin, z0.factorization p.1 = z1.factorization p.1)
    (hredX_eq : ∀ p ∈ T_fin, ((redPart x0 p.1 : ℕ) : ZMod (9 * p.1)) = ((redPart x1 p.1 : ℕ) : ZMod (9 * p.1)))
    (hredZ_eq : ∀ p ∈ T_fin, ((redPart z0 p.1 : ℕ) : ZMod (9 * p.1)) = ((redPart z1 p.1 : ℕ) : ZMod (9 * p.1)))
    (he_fac : ∀ p ∈ T_fin,
      (C_int * (z0 : ℤ) ^ 3).natAbs.factorization p.1 + e0 p = (B * (y0 : ℤ) ^ 3).natAbs.factorization p.1 ∧
      (C_int * (z1 : ℤ) ^ 3).natAbs.factorization p.1 + e1 p = (B * (y1 : ℤ) ^ 3).natAbs.factorization p.1 ∧
      4 ≤ e0 p)
    (hfin_lb : ∀ p ∈ T_fin,
      (lam_star (some p) - 1 / (100 * (Fintype.card (Option S1) : ℝ))) * Real.log (H0_v : ℝ) ≤ (e0 p : ℝ) * Real.log (p.1 : ℝ) ∧
      (lam_star (some p) - 1 / (100 * (Fintype.card (Option S1) : ℝ))) * Real.log (H1_v : ℝ) ≤ (e1 p : ℝ) * Real.log (p.1 : ℝ))
    (hinf_lb : 0 < lam_star none →
      |((B * (y0 : ℤ) ^ 3 : ℤ) : ℚ) / ((C_int * (z0 : ℤ) ^ 3 : ℤ) : ℚ)| ≤ 1 / 4 ∧
      |((B * (y1 : ℤ) ^ 3 : ℤ) : ℚ) / ((C_int * (z1 : ℤ) ^ 3 : ℤ) : ℚ)| ≤ 1 / 4 ∧
      (H0_v : ℝ) / 2 ≤ ((C_int * (z0 : ℤ) ^ 3).natAbs : ℝ) ∧
      (H1_v : ℝ) / 2 ≤ ((C_int * (z1 : ℤ) ^ 3).natAbs : ℝ) ∧
      (lam_star none - 1 / (100 * (Fintype.card (Option S1) : ℝ))) * Real.log (H0_v : ℝ) ≤
        Real.log (H0_v : ℝ) - Real.log ((B * (y0 : ℤ) ^ 3).natAbs : ℝ) ∧
      (lam_star none - 1 / (100 * (Fintype.card (Option S1) : ℝ))) * Real.log (H1_v : ℝ) ≤
        Real.log (H1_v : ℝ) - Real.log ((B * (y1 : ℤ) ^ 3).natAbs : ℝ)) :
    False := by
  set N0 : ℤ := B * (y0 : ℤ) ^ 3
  set D0 : ℤ := C_int * (z0 : ℤ) ^ 3
  set N1 : ℤ := B * (y1 : ℤ) ^ 3
  set D1 : ℤ := C_int * (z1 : ℤ) ^ 3
  have hD0_ne : D0 ≠ 0 := Int.natAbs_ne_zero.1 hCZ0_pos.ne'
  have hD1_ne : D1 ≠ 0 := Int.natAbs_ne_zero.1 hCZ1_pos.ne'
  have hN0_ne : N0 ≠ 0 := Int.natAbs_ne_zero.1 hBY0_pos.ne'
  have hN1_ne : N1 ≠ 0 := Int.natAbs_ne_zero.1 hBY1_pos.ne'
  have hlogH0 : 0 < Real.log (H0_v : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < H0_v by omega))
  have hlogH1 : 0 < Real.log (H1_v : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < H1_v by omega))
  let denom_T : ℕ := ∏ p ∈ T_fin, p.1 ^ (x0.factorization p.1 + z0.factorization p.1)
  have hdenom_dvd_P : denom_T ∣ x0 * z1 := by
    dsimp [denom_T]
    apply nat_finset_prod_dvd_of_coprime
    · intro p _ q _ hne
      exact ((Nat.coprime_primes (hS1_prime p.1 p.2) (hS1_prime q.1 q.2)).2
        (fun h => hne (Subtype.ext h))).pow _ _
    · intro p hp; rw [pow_add, hvZ_eq p hp]; exact mul_dvd_mul (Nat.ordProj_dvd _ _) (Nat.ordProj_dvd _ _)
  have hdenom_dvd_Q : denom_T ∣ z0 * x1 := by
    dsimp [denom_T]
    apply nat_finset_prod_dvd_of_coprime
    · intro p _ q _ hne
      exact ((Nat.coprime_primes (hS1_prime p.1 p.2) (hS1_prime q.1 q.2)).2
        (fun h => hne (Subtype.ext h))).pow _ _
    · intro p hp; rw [pow_add, mul_comm (p.1 ^ _), hvX_eq p hp]; exact mul_dvd_mul (Nat.ordProj_dvd _ _) (Nat.ordProj_dvd _ _)
  let P_nat : ℕ := x0 * z1 / denom_T
  let Q_nat : ℕ := z0 * x1 / denom_T
  let P_pair : ℤ := (P_nat : ℤ)
  let Q_pair : ℤ := (Q_nat : ℤ)
  have hP_mul : denom_T * P_nat = x0 * z1 := Nat.mul_div_cancel' hdenom_dvd_P
  have hQ_mul : denom_T * Q_nat = z0 * x1 := Nat.mul_div_cancel' hdenom_dvd_Q
  have hP_pos : 0 < P_pair := by
    have hP_nat_pos : 0 < P_nat := by
      have hprod_pos : 0 < x0 * z1 := Nat.mul_pos hx0_pos hz1_pos
      by_contra h0
      have hP0 : P_nat = 0 := Nat.eq_zero_of_not_pos h0
      rw [hP0, mul_zero] at hP_mul
      exact hprod_pos.ne hP_mul
    dsimp only [P_pair]; exact_mod_cast hP_nat_pos
  have hQ_pos : 0 < Q_pair := by
    have hQ_nat_pos : 0 < Q_nat := by
      have hprod_pos : 0 < z0 * x1 := Nat.mul_pos hz0_pos hx1_pos
      by_contra h0
      have hQ0 : Q_nat = 0 := Nat.eq_zero_of_not_pos h0
      rw [hQ0, mul_zero] at hQ_mul
      exact hprod_pos.ne hQ_mul
    dsimp only [Q_pair]; exact_mod_cast hQ_nat_pos
  have hPQ_cross : (P_pair : ℚ) * ((z0 : ℚ) * (x1 : ℚ)) = (Q_pair : ℚ) * ((x0 : ℚ) * (z1 : ℚ)) := by
    have hnat : P_nat * (z0 * x1) = Q_nat * (x0 * z1) := by rw [← hQ_mul, ← hP_mul]; ring
    dsimp only [P_pair, Q_pair]; exact_mod_cast hnat
  have hrel_PQ : (Q_pair : ℚ) ^ 3 * (1 - (N0 : ℚ) / (D0 : ℚ)) - (P_pair : ℚ) ^ 3 =
      -(P_pair : ℚ) ^ 3 * ((N1 : ℚ) / (D1 : ℚ)) := by
    have hD0_q : (D0 : ℚ) ≠ 0 := Int.cast_ne_zero.2 hD0_ne
    have hD1_q : (D1 : ℚ) ≠ 0 := Int.cast_ne_zero.2 hD1_ne
    have h10 : 1 - (N0 : ℚ) / (D0 : ℚ) = (A : ℚ) * (x0 : ℚ) ^ 3 / (D0 : ℚ) := by
      have heq0q : (A : ℚ) * (x0 : ℚ) ^ 3 + (N0 : ℚ) = (D0 : ℚ) := by exact_mod_cast heq0
      field_simp; linarith
    have h11 : 1 - (N1 : ℚ) / (D1 : ℚ) = (A : ℚ) * (x1 : ℚ) ^ 3 / (D1 : ℚ) := by
      have heq1q : (A : ℚ) * (x1 : ℚ) ^ 3 + (N1 : ℚ) = (D1 : ℚ) := by exact_mod_cast heq1
      field_simp; linarith
    have hZ0_q : (z0 : ℚ) ≠ 0 := by exact_mod_cast hz0_pos.ne'
    have hZ1_q : (z1 : ℚ) ≠ 0 := by exact_mod_cast hz1_pos.ne'
    have hratio : (Q_pair : ℚ) * (x0 : ℚ) / (z0 : ℚ) = (P_pair : ℚ) * (x1 : ℚ) / (z1 : ℚ) := by
      field_simp; linarith
    rw [h10]
    have hlhs : (Q_pair : ℚ) ^ 3 * ((A : ℚ) * (x0 : ℚ) ^ 3 / (D0 : ℚ)) =
        (P_pair : ℚ) ^ 3 * ((A : ℚ) * (x1 : ℚ) ^ 3 / (D1 : ℚ)) := by
      have hD0_def : (D0 : ℚ) = (C_int : ℚ) * (z0 : ℚ) ^ 3 := by dsimp [D0]; push_cast; rfl
      have hD1_def : (D1 : ℚ) = (C_int : ℚ) * (z1 : ℚ) ^ 3 := by dsimp [D1]; push_cast; rfl
      rw [hD0_def, hD1_def]
      calc (Q_pair : ℚ) ^ 3 * ((A : ℚ) * (x0 : ℚ) ^ 3 / ((C_int : ℚ) * (z0 : ℚ) ^ 3))
          = ((A : ℚ) / (C_int : ℚ)) * ((Q_pair : ℚ) * (x0 : ℚ) / (z0 : ℚ)) ^ 3 := by ring
        _ = ((A : ℚ) / (C_int : ℚ)) * ((P_pair : ℚ) * (x1 : ℚ) / (z1 : ℚ)) ^ 3 := by rw [hratio]
        _ = (P_pair : ℚ) ^ 3 * ((A : ℚ) * (x1 : ℚ) ^ 3 / ((C_int : ℚ) * (z1 : ℚ) ^ 3)) := by ring
    rw [hlhs, ← h11]; ring
  have hPQ_Tfin : ∀ p ∈ T_fin, ¬ (p.1 : ℤ) ∣ P_pair ∧ ¬ (p.1 : ℤ) ∣ Q_pair ∧
      ((if p.1 = 3 then (9 : ℤ) else (p.1 : ℤ)) ∣ P_pair - Q_pair) := by
    intro p hp
    have hp_prime := hS1_prime p.1 p.2
    let rest_denom : ℕ := ∏ q ∈ T_fin.erase p, q.1 ^ (x0.factorization q.1 + z0.factorization q.1)
    have hdenom_split : denom_T = p.1 ^ (x0.factorization p.1 + z0.factorization p.1) * rest_denom := by
      dsimp [denom_T, rest_denom]; exact (Finset.mul_prod_erase T_fin _ hp).symm
    have hp_not_rest : ¬ p.1 ∣ rest_denom := by
      intro hd
      obtain ⟨q, hq_mem, hq_dvd⟩ := nat_prime_dvd_finset_prod hp_prime hd
      have hqp := hp_prime.dvd_of_dvd_pow hq_dvd
      have hne : q ≠ p := (Finset.mem_erase.1 hq_mem).1
      rcases (hS1_prime q.1 q.2).eq_one_or_self_of_dvd p.1 hqp with h1 | heq
      · exact hp_prime.ne_one h1
      · exact hne (Subtype.ext heq.symm)
    have hX0_split : x0 = p.1 ^ (x0.factorization p.1) * redPart x0 p.1 :=
      (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
    have hZ1_split : z1 = p.1 ^ (z1.factorization p.1) * redPart z1 p.1 :=
      (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
    have hZ0_split : z0 = p.1 ^ (z0.factorization p.1) * redPart z0 p.1 :=
      (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
    have hX1_split : x1 = p.1 ^ (x1.factorization p.1) * redPart x1 p.1 :=
      (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
    have hrest_P : rest_denom * P_nat = redPart x0 p.1 * redPart z1 p.1 := by
      have h1 := hP_mul
      conv_lhs at h1 => rw [hdenom_split]
      conv_rhs at h1 => rw [hX0_split, hZ1_split]
      rw [← hvZ_eq p hp] at h1
      have hpow_pos : 0 < p.1 ^ (x0.factorization p.1 + z0.factorization p.1) := pow_pos hp_prime.pos _
      apply Nat.eq_of_mul_eq_mul_left hpow_pos
      calc _ = p.1 ^ (x0.factorization p.1 + z0.factorization p.1) * rest_denom * P_nat := by ring
        _ = _ := by rw [h1, pow_add]; ring
    have hrest_Q : rest_denom * Q_nat = redPart z0 p.1 * redPart x1 p.1 := by
      have h1 := hQ_mul
      conv_lhs at h1 => rw [hdenom_split]
      conv_rhs at h1 => rw [hZ0_split, hX1_split]
      rw [← hvX_eq p hp] at h1
      have hpow_pos : 0 < p.1 ^ (x0.factorization p.1 + z0.factorization p.1) := pow_pos hp_prime.pos _
      apply Nat.eq_of_mul_eq_mul_left hpow_pos
      calc _ = p.1 ^ (x0.factorization p.1 + z0.factorization p.1) * rest_denom * Q_nat := by ring
        _ = _ := by rw [h1, pow_add]; ring
    have hnot_red : ∀ m, 0 < m → ¬ p.1 ∣ redPart m p.1 := fun m hm h => by
      have hpow1 : p.1 ^ (m.factorization p.1 + 1) ∣ m := by
        rw [pow_succ]
        conv_rhs => rw [← Nat.mul_div_cancel' (Nat.ordProj_dvd m p.1)]
        exact mul_dvd_mul_left _ h
      have := (hp_prime.pow_dvd_iff_le_factorization hm.ne').1 hpow1; omega
    have hnotP : ¬ (p.1 : ℤ) ∣ P_pair := by
      intro h; dsimp only [P_pair] at h; have hn : p.1 ∣ P_nat := by exact_mod_cast h
      have hmul : p.1 ∣ redPart x0 p.1 * redPart z1 p.1 := by rw [← hrest_P]; exact dvd_mul_of_dvd_right hn _
      rcases hp_prime.dvd_mul.1 hmul with h1 | h2
      · exact hnot_red x0 hx0_pos h1
      · exact hnot_red z1 hz1_pos h2
    have hnotQ : ¬ (p.1 : ℤ) ∣ Q_pair := by
      intro h; dsimp only [Q_pair] at h; have hn : p.1 ∣ Q_nat := by exact_mod_cast h
      have hmul : p.1 ∣ redPart z0 p.1 * redPart x1 p.1 := by rw [← hrest_Q]; exact dvd_mul_of_dvd_right hn _
      rcases hp_prime.dvd_mul.1 hmul with h1 | h2
      · exact hnot_red z0 hz0_pos h1
      · exact hnot_red x1 hx1_pos h2
    have h9p_dvd : (9 * (p.1 : ℤ)) ∣ (rest_denom : ℤ) * (P_pair - Q_pair) := by
      have hzmod : (((rest_denom * P_nat : ℕ) : ZMod (9 * p.1))) = ((rest_denom * Q_nat : ℕ) : ZMod (9 * p.1)) := by
        rw [hrest_P, hrest_Q]; push_cast; rw [hredX_eq p hp, hredZ_eq p hp]; ring
      have hmod : rest_denom * P_nat ≡ rest_denom * Q_nat [MOD 9 * p.1] :=
        (ZMod.natCast_eq_natCast_iff _ _ _).1 hzmod
      have hmod_int : ((rest_denom * P_nat : ℕ) : ℤ) ≡ ((rest_denom * Q_nat : ℕ) : ℤ) [ZMOD (9 * p.1 : ℤ)] := by
        exact_mod_cast hmod
      rw [Int.modEq_iff_dvd] at hmod_int
      have hsub_eq : (rest_denom : ℤ) * (P_pair - Q_pair) =
          -(((rest_denom * Q_nat : ℕ) : ℤ) - ((rest_denom * P_nat : ℕ) : ℤ)) := by
        dsimp [P_pair, Q_pair]; push_cast; ring
      rw [hsub_eq]; exact dvd_neg.2 hmod_int
    refine ⟨hnotP, hnotQ, ?_⟩
    split_ifs with hp3
    · have h9_dvd : (3 : ℤ) ^ 2 ∣ (rest_denom : ℤ) * (P_pair - Q_pair) :=
        dvd_trans ⟨(p.1 : ℤ), by ring⟩ h9p_dvd
      have h3_not_rest : ¬ (3 : ℤ) ∣ (rest_denom : ℤ) := fun h => by
        have h3eq : (3 : ℤ) = (p.1 : ℤ) := by exact_mod_cast hp3.symm
        rw [h3eq] at h; exact hp_not_rest (by exact_mod_cast h)
      simpa using intDvdCopP (by decide : Nat.Prime 3) h3_not_rest h9_dvd
    · have hp_dvd : (p.1 : ℤ) ^ 1 ∣ (rest_denom : ℤ) * (P_pair - Q_pair) :=
        dvd_trans ⟨9, by ring⟩ h9p_dvd
      have hp_not_rest' : ¬ (p.1 : ℤ) ∣ (rest_denom : ℤ) := fun h => hp_not_rest (by exact_mod_cast h)
      simpa using intDvdCopP hp_prime hp_not_rest' hp_dvd
  let n_base : ℕ := Nat.floor (Real.log (H1_v : ℝ) / (2 * Real.log (H0_v : ℝ)))
  have hn_ge50 : 50 ≤ n_base := by
    dsimp only [n_base]
    apply Nat.le_floor
    have hlog_ge : 100 * Real.log (H0_v : ℝ) ≤ Real.log (H1_v : ℝ) := by
      have hcast : ((H0_v : ℝ) ^ 100) ≤ (H1_v : ℝ) := by exact_mod_cast hH1_huge
      calc 100 * Real.log (H0_v : ℝ) = Real.log ((H0_v : ℝ) ^ 100) := (Real.log_pow _ _).symm
        _ ≤ Real.log (H1_v : ℝ) := Real.log_le_log (by positivity) hcast
    push_cast
    rw [le_div_iff₀ (by linarith)]; linarith
  have hn_upper : Real.log (H1_v : ℝ) ≤ (2 * (n_base : ℝ) + 2) * Real.log (H0_v : ℝ) := by
    have hlt : Real.log (H1_v : ℝ) / (2 * Real.log (H0_v : ℝ)) < (n_base : ℝ) + 1 :=
      Nat.lt_floor_add_one (Real.log (H1_v : ℝ) / (2 * Real.log (H0_v : ℝ)))
    rw [div_lt_iff₀ (by linarith)] at hlt; linarith
  have hn_lower : (2 * (n_base : ℝ)) * Real.log (H0_v : ℝ) ≤ Real.log (H1_v : ℝ) := by
    have hle : (n_base : ℝ) ≤ Real.log (H1_v : ℝ) / (2 * Real.log (H0_v : ℝ)) :=
      Nat.floor_le (div_nonneg hlogH1.le (by linarith))
    rw [le_div_iff₀ (by linarith)] at hle; linarith
  have hz_ne : (N0 : ℚ) / (D0 : ℚ) ≠ 0 := div_ne_zero (Int.cast_ne_zero.2 hN0_ne) (Int.cast_ne_zero.2 hD0_ne)
  have hne_or := exists_pair_eval_ne_zero n_base P_pair Q_pair hQ_pos.ne' ((N0 : ℚ) / (D0 : ℚ)) hz_ne
  obtain ⟨n', hn'_lo, hn'_hi, hW_eval_ne⟩ : ∃ n' : ℕ, n_base ≤ n' ∧ n' ≤ n_base + 1 ∧
      (Q_pair : ℚ) * (polyP n').eval ((N0 : ℚ) / (D0 : ℚ)) -
      (P_pair : ℚ) * (polyQ n').eval ((N0 : ℚ) / (D0 : ℚ)) ≠ 0 := by
    rcases hne_or with h1 | h2
    · exact ⟨n_base, le_refl _, Nat.le_succ _, h1⟩
    · exact ⟨n_base + 1, Nat.le_succ _, le_refl _, h2⟩
  have hn'_ge1 : 1 ≤ n' := by omega
  obtain ⟨WP, hWP⟩ := eval_poly_scaled_int (natDegree_polyP_le n') (hasThreeDenom_polyP n') N0 D0 hD0_ne
  obtain ⟨WQ, hWQ⟩ := eval_poly_scaled_int (natDegree_polyQ_le n') (hasThreeDenom_polyQ n') N0 D0 hD0_ne
  let W : ℤ := Q_pair * WP - P_pair * WQ
  have hW_eq : (W : ℚ) = (3 : ℚ) ^ (2 * n') * (D0 : ℚ) ^ n' *
      ((Q_pair : ℚ) * (polyP n').eval ((N0 : ℚ) / (D0 : ℚ)) -
       (P_pair : ℚ) * (polyQ n').eval ((N0 : ℚ) / (D0 : ℚ))) := by
    dsimp [W]; push_cast; rw [hWP, hWQ]; ring
  have hW_ne : W ≠ 0 := by
    intro h0
    have hq0 : (W : ℚ) = 0 := by exact_mod_cast h0
    rw [hW_eq] at hq0
    have h1 : (3 : ℚ) ^ (2 * n') * (D0 : ℚ) ^ n' ≠ 0 :=
      mul_ne_zero (by positivity) (pow_ne_zero _ (Int.cast_ne_zero.2 hD0_ne))
    exact hW_eval_ne ((mul_eq_zero.1 hq0).resolve_left h1)
  let M_exp : S1 → ℕ := fun p =>
    if p.1 = 3 then min ((2 * n' + 1) * e0 p) (e1 p) - (18 * n' + 1)
    else min ((2 * n' + 1) * e0 p) (e1 p)
  have hdvd_Tfin : ∀ p ∈ T_fin, (p.1 : ℤ) ^ (M_exp p) ∣ W := by
    intro p hp
    have hp_prime := hS1_prime p.1 p.2
    set v0 := D0.natAbs.factorization p.1
    set v1 := D1.natAbs.factorization p.1
    obtain ⟨D0r, hD0_fac, hnot_D0r, hD0r_ne⟩ := int_eq_pow_mul_coprime p.1 hp_prime D0 hD0_ne
    obtain ⟨D1r, hD1_fac, hnot_D1r, hD1r_ne⟩ := int_eq_pow_mul_coprime p.1 hp_prime D1 hD1_ne
    have hD0_fac' : D0 = (p.1 : ℤ) ^ v0 * D0r := hD0_fac
    have hD1_fac' : D1 = (p.1 : ℤ) ^ v1 * D1r := hD1_fac
    have hfp := he_fac p hp
    have hv0_le : v0 ≤ N0.natAbs.factorization p.1 := by have := hfp.1; omega
    have hv1_le : v1 ≤ N1.natAbs.factorization p.1 := by have := hfp.2.1; omega
    have hN0_div : (p.1 : ℤ) ^ v0 ∣ N0 :=
      Int.natAbs_dvd_natAbs.1 (by simpa [Int.natAbs_pow] using (hp_prime.pow_dvd_iff_le_factorization hBY0_pos.ne').2 hv0_le)
    have hN1_div : (p.1 : ℤ) ^ v1 ∣ N1 :=
      Int.natAbs_dvd_natAbs.1 (by simpa [Int.natAbs_pow] using (hp_prime.pow_dvd_iff_le_factorization hBY1_pos.ne').2 hv1_le)
    obtain ⟨N0r, hN0_fac⟩ := hN0_div
    obtain ⟨N1r, hN1_fac⟩ := hN1_div
    have hz0_eq : (N0 : ℚ) / (D0 : ℚ) = (N0r : ℚ) / (D0r : ℚ) := by
      rw [hN0_fac, hD0_fac']
      have hqpow : ((p.1 : ℚ) ^ v0) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp_prime.ne_zero)
      push_cast; rw [mul_div_mul_left _ _ hqpow]
    have hz1_eq : (N1 : ℚ) / (D1 : ℚ) = (N1r : ℚ) / (D1r : ℚ) := by
      rw [hN1_fac, hD1_fac']
      have hqpow : ((p.1 : ℚ) ^ v1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp_prime.ne_zero)
      push_cast; rw [mul_div_mul_left _ _ hqpow]
    have hN0r_dvd : (p.1 : ℤ) ^ (e0 p) ∣ N0r := by
      have hfull : (p.1 : ℤ) ^ (v0 + e0 p) ∣ N0 := by
        rw [hfp.1]; exact Int.natAbs_dvd_natAbs.1 (by simpa [Int.natAbs_pow] using Nat.ordProj_dvd N0.natAbs p.1)
      rw [hN0_fac, pow_add] at hfull
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp_prime.ne_zero))).1 hfull
    have hN1r_dvd : (p.1 : ℤ) ^ (e1 p) ∣ N1r := by
      have hfull : (p.1 : ℤ) ^ (v1 + e1 p) ∣ N1 := by
        rw [hfp.2.1]; exact Int.natAbs_dvd_natAbs.1 (by simpa [Int.natAbs_pow] using Nat.ordProj_dvd N1.natAbs p.1)
      rw [hN1_fac, pow_add] at hfull
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp_prime.ne_zero))).1 hfull
    have he0_ge : if p.1 = 3 then 4 ≤ e0 p else 1 ≤ e0 p := by
      have h4 := hfp.2.2; split_ifs <;> omega
    have hPQ_p := hPQ_Tfin p hp
    have hrel_r : (Q_pair : ℚ) ^ 3 * (1 - (N0r : ℚ) / (D0r : ℚ)) - (P_pair : ℚ) ^ 3 =
        -(P_pair : ℚ) ^ 3 * ((N1r : ℚ) / (D1r : ℚ)) := by
      rw [← hz0_eq, ← hz1_eq]; exact hrel_PQ
    exact prime_dvd_W hp_prime hn'_ge1 hD0_ne hD0r_ne hD1r_ne hnot_D0r hnot_D1r
      hz0_eq ⟨(p.1 : ℤ) ^ v0, by rw [hD0_fac', mul_comm]⟩
      hPQ_p.1 hPQ_p.2.1 hPQ_p.2.2 hrel_r he0_ge hN0r_dvd hN1r_dvd hW_eq
  let PQ_bd : ℚ := ((max (x0 * z1) (z0 * x1) : ℕ) : ℚ)
  have hPQ_bd_pos : (0 : ℝ) < (PQ_bd : ℝ) := by
    dsimp [PQ_bd]; push_cast
    exact_mod_cast lt_of_lt_of_le (Nat.mul_pos hx0_pos hz1_pos) (le_max_left _ _)
  have hP_le_PQ : (P_pair : ℚ) ≤ PQ_bd := by
    have hle : P_nat ≤ x0 * z1 := Nat.div_le_self _ _
    dsimp only [P_pair, PQ_bd]; exact_mod_cast le_trans hle (le_max_left _ _)
  have hQ_le_PQ : (Q_pair : ℚ) ≤ PQ_bd := by
    have hle : Q_nat ≤ z0 * x1 := Nat.div_le_self _ _
    dsimp only [Q_pair, PQ_bd]; exact_mod_cast le_trans hle (le_max_right _ _)
  have hPQ_cub : (PQ_bd : ℝ) ^ 3 ≤ (H0_v : ℝ) * (H1_v : ℝ) := by
    have hx0 : x0 ^ 3 ≤ H0_v := by
      have h1 : x0 ^ 3 ≤ A.natAbs * x0 ^ 3 := Nat.le_mul_of_pos_left _ (Int.natAbs_pos.2 hA_ne)
      have h2 : A.natAbs * x0 ^ 3 = (A * (x0 : ℤ) ^ 3).natAbs := by simp [Int.natAbs_mul, Int.natAbs_pow]
      exact le_trans h1 (h2 ▸ hH0_bd.1)
    have hz0 : z0 ^ 3 ≤ H0_v := by
      have h1 : z0 ^ 3 ≤ C_int.natAbs * z0 ^ 3 := Nat.le_mul_of_pos_left _ (Int.natAbs_pos.2 hC_ne)
      have h2 : C_int.natAbs * z0 ^ 3 = (C_int * (z0 : ℤ) ^ 3).natAbs := by simp [Int.natAbs_mul, Int.natAbs_pow]
      exact le_trans h1 (h2 ▸ hH0_bd.2.2)
    have hx1 : x1 ^ 3 ≤ H1_v := by
      have h1 : x1 ^ 3 ≤ A.natAbs * x1 ^ 3 := Nat.le_mul_of_pos_left _ (Int.natAbs_pos.2 hA_ne)
      have h2 : A.natAbs * x1 ^ 3 = (A * (x1 : ℤ) ^ 3).natAbs := by simp [Int.natAbs_mul, Int.natAbs_pow]
      exact le_trans h1 (h2 ▸ hH1_bd.1)
    have hz1 : z1 ^ 3 ≤ H1_v := by
      have h1 : z1 ^ 3 ≤ C_int.natAbs * z1 ^ 3 := Nat.le_mul_of_pos_left _ (Int.natAbs_pos.2 hC_ne)
      have h2 : C_int.natAbs * z1 ^ 3 = (C_int * (z1 : ℤ) ^ 3).natAbs := by simp [Int.natAbs_mul, Int.natAbs_pow]
      exact le_trans h1 (h2 ▸ hH1_bd.2.2)
    have hmax3 : (max (x0 * z1) (z0 * x1)) ^ 3 ≤ H0_v * H1_v := by
      rcases max_choice (x0 * z1) (z0 * x1) with h | h <;> rw [h, mul_pow]
      · exact Nat.mul_le_mul hx0 hz1
      · exact Nat.mul_le_mul hz0 hx1
    dsimp [PQ_bd]; push_cast; exact_mod_cast hmax3
  have hN0_le : |(N0 : ℚ)| ≤ (H0_v : ℚ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast hH0_bd.2.1
  have hD0_le : |(D0 : ℚ)| ≤ (H0_v : ℚ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast hH0_bd.2.2
  exact sunit3_log_contradiction hS1_prime h3_mem_S1 hH0_ge2 hH1_ge2 hCbig_log
    hD0_ne hD1_ne hN0_ne hN1_ne hP_pos hQ_pos hW_ne hPQ_bd_pos hP_le_PQ hQ_le_PQ hPQ_cub
    hN0_le hD0_le hrel_PQ hn_ge50 hn'_lo hn'_hi hn_upper hn_lower hW_eq
    hlam_nn hsum_star hT_fin hfin_lb hinf_lb hdvd_Tfin
theorem sunit3_finite (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (a b c : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (G : ℕ) (hG : 0 < G) :
    { t : ℕ × ℕ × ℕ | IsSUnit S t.1 ∧ IsSUnit S t.2.1 ∧ IsSUnit S t.2.2 ∧
      a * (t.1 : ℤ) + b * (t.2.1 : ℤ) = c * (t.2.2 : ℤ) ∧
      Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) ≤ G }.Finite := by
  by_contra hinf
  have hinf' : { t : ℕ × ℕ × ℕ | IsSUnit S t.1 ∧ IsSUnit S t.2.1 ∧ IsSUnit S t.2.2 ∧
      a * (t.1 : ℤ) + b * (t.2.1 : ℤ) = c * (t.2.2 : ℤ) ∧
      Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) ≤ G }.Infinite := hinf
  let emb := hinf'.natEmbedding
  let seq : ℕ → ℕ × ℕ × ℕ := fun k => (emb k).1
  have hseq_inj : Function.Injective seq := fun i j hij => emb.injective (Subtype.ext hij)
  have hseq_mem : ∀ k, IsSUnit S (seq k).1 ∧ IsSUnit S (seq k).2.1 ∧ IsSUnit S (seq k).2.2 ∧
      a * ((seq k).1 : ℤ) + b * ((seq k).2.1 : ℤ) = c * ((seq k).2.2 : ℤ) ∧
      Nat.gcd (seq k).1 (Nat.gcd (seq k).2.1 (seq k).2.2) ≤ G :=
    fun k => (emb k).2
  have hcube1 : ∀ k, ∃ r t, IsSUnit S r ∧ IsSUnit S t ∧ (seq k).1 = r * t ^ 3 ∧ r ≤ ∏ p ∈ S, p ^ 2 :=
    fun k => cube_decomp_of_isSUnit hS (hseq_mem k).1
  have hcube2 : ∀ k, ∃ r t, IsSUnit S r ∧ IsSUnit S t ∧ (seq k).2.1 = r * t ^ 3 ∧ r ≤ ∏ p ∈ S, p ^ 2 :=
    fun k => cube_decomp_of_isSUnit hS (hseq_mem k).2.1
  have hcube3 : ∀ k, ∃ r t, IsSUnit S r ∧ IsSUnit S t ∧ (seq k).2.2 = r * t ^ 3 ∧ r ≤ ∏ p ∈ S, p ^ 2 :=
    fun k => cube_decomp_of_isSUnit hS (hseq_mem k).2.2.1
  let Rmax : ℕ := ∏ p ∈ S, p ^ 2
  let coset : ℕ → Fin (Rmax + 1) × Fin (Rmax + 1) × Fin (Rmax + 1) := fun k =>
    (⟨Classical.choose (hcube1 k), by have := (Classical.choose_spec (Classical.choose_spec (hcube1 k))).2.2.2; omega⟩,
     ⟨Classical.choose (hcube2 k), by have := (Classical.choose_spec (Classical.choose_spec (hcube2 k))).2.2.2; omega⟩,
     ⟨Classical.choose (hcube3 k), by have := (Classical.choose_spec (Classical.choose_spec (hcube3 k))).2.2.2; omega⟩)
  obtain ⟨⟨rx, ry, rz⟩, φ1, hφ1_mono, hφ1_eq⟩ := extract_subseq_of_finite coset
  let A : ℤ := a * (rx.val : ℤ)
  let B : ℤ := b * (ry.val : ℤ)
  let C_int : ℤ := c * (rz.val : ℤ)
  have hrx_pos : 0 < rx.val := by
    have h0 := congrArg (fun p => p.1.val) (hφ1_eq 0)
    have hsu := (Classical.choose_spec (Classical.choose_spec (hcube1 (φ1 0)))).1
    rw [← h0]; exact hsu.1
  have hry_pos : 0 < ry.val := by
    have h0 := congrArg (fun p => p.2.1.val) (hφ1_eq 0)
    have hsu := (Classical.choose_spec (Classical.choose_spec (hcube2 (φ1 0)))).1
    rw [← h0]; exact hsu.1
  have hrz_pos : 0 < rz.val := by
    have h0 := congrArg (fun p => p.2.2.val) (hφ1_eq 0)
    have hsu := (Classical.choose_spec (Classical.choose_spec (hcube3 (φ1 0)))).1
    rw [← h0]; exact hsu.1
  have hA_ne : A ≠ 0 := mul_ne_zero ha (by exact_mod_cast hrx_pos.ne')
  have hB_ne : B ≠ 0 := mul_ne_zero hb (by exact_mod_cast hry_pos.ne')
  have hC_ne : C_int ≠ 0 := mul_ne_zero hc (by exact_mod_cast hrz_pos.ne')
  let X0 : ℕ → ℕ := fun k => Classical.choose (Classical.choose_spec (hcube1 (φ1 k)))
  let Y0 : ℕ → ℕ := fun k => Classical.choose (Classical.choose_spec (hcube2 (φ1 k)))
  let Z0 : ℕ → ℕ := fun k => Classical.choose (Classical.choose_spec (hcube3 (φ1 k)))
  have hX0_su : ∀ k, IsSUnit S (X0 k) := fun k => (Classical.choose_spec (Classical.choose_spec (hcube1 (φ1 k)))).2.1
  have hY0_su : ∀ k, IsSUnit S (Y0 k) := fun k => (Classical.choose_spec (Classical.choose_spec (hcube2 (φ1 k)))).2.1
  have hZ0_su : ∀ k, IsSUnit S (Z0 k) := fun k => (Classical.choose_spec (Classical.choose_spec (hcube3 (φ1 k)))).2.1
  have hX0_eq : ∀ k, (seq (φ1 k)).1 = rx.val * (X0 k) ^ 3 := fun k => by
    have heq : Classical.choose (hcube1 (φ1 k)) = rx.val := congrArg (fun p => p.1.val) (hφ1_eq k)
    have h := (Classical.choose_spec (Classical.choose_spec (hcube1 (φ1 k)))).2.2.1
    rw [← heq]; exact h
  have hY0_eq : ∀ k, (seq (φ1 k)).2.1 = ry.val * (Y0 k) ^ 3 := fun k => by
    have heq : Classical.choose (hcube2 (φ1 k)) = ry.val := congrArg (fun p => p.2.1.val) (hφ1_eq k)
    have h := (Classical.choose_spec (Classical.choose_spec (hcube2 (φ1 k)))).2.2.1
    rw [← heq]; exact h
  have hZ0_eq : ∀ k, (seq (φ1 k)).2.2 = rz.val * (Z0 k) ^ 3 := fun k => by
    have heq : Classical.choose (hcube3 (φ1 k)) = rz.val := congrArg (fun p => p.2.2.val) (hφ1_eq k)
    have h := (Classical.choose_spec (Classical.choose_spec (hcube3 (φ1 k)))).2.2.1
    rw [← heq]; exact h
  have heq_cube0 : ∀ k, A * (X0 k : ℤ) ^ 3 + B * (Y0 k : ℤ) ^ 3 = C_int * (Z0 k : ℤ) ^ 3 := fun k => by
    have h := (hseq_mem (φ1 k)).2.2.2.1
    rw [hX0_eq k, hY0_eq k, hZ0_eq k] at h
    push_cast at h
    dsimp [A, B, C_int]
    linarith
  let S1 : Finset ℕ := S ∪ A.natAbs.primeFactors ∪ B.natAbs.primeFactors ∪ C_int.natAbs.primeFactors ∪ {3}
  have hS1_prime : ∀ p ∈ S1, p.Prime := by
    intro p hp
    simp only [S1, Finset.mem_union, Finset.mem_singleton] at hp
    rcases hp with (((h1 | h2) | h3) | h4) | h5
    · exact hS p h1
    · exact Nat.prime_of_mem_primeFactors h2
    · exact Nat.prime_of_mem_primeFactors h3
    · exact Nat.prime_of_mem_primeFactors h4
    · rw [h5]; decide
  have h3_mem_S1 : 3 ∈ S1 := by simp [S1]
  have hS_sub_S1 : S ⊆ S1 := fun p hp => by simp [S1, hp]
  have hprod_S1 : ∀ (K : ℤ) (hK : K ≠ 0) (hK_pf : K.natAbs.primeFactors ⊆ S1) (m : ℕ),
      IsSUnit S m → ∀ p, p.Prime → p ∣ (K * (m : ℤ) ^ 3).natAbs → p ∈ S1 := by
    intro K hK hK_pf m hm p hp hdvd
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hdvd
    rcases hp.dvd_mul.1 hdvd with h1 | h2
    · exact hK_pf (Nat.mem_primeFactors.2 ⟨hp, h1, Int.natAbs_ne_zero.2 hK⟩)
    · exact hS_sub_S1 (hm.2 p hp (hp.dvd_of_dvd_pow h2))
  let g0 : ℕ := max 1 (A.natAbs * B.natAbs * C_int.natAbs * G)
  have hg0_pos : 0 < g0 := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hgcd0_le : ∀ k, Nat.gcd (A * (X0 k : ℤ) ^ 3).natAbs
      (Nat.gcd (B * (Y0 k : ℤ) ^ 3).natAbs (C_int * (Z0 k : ℤ) ^ 3).natAbs) ≤ g0 := by
    intro k
    set d := Nat.gcd (A * (X0 k : ℤ) ^ 3).natAbs
      (Nat.gcd (B * (Y0 k : ℤ) ^ 3).natAbs (C_int * (Z0 k : ℤ) ^ 3).natAbs)
    have hd1 : d ∣ A.natAbs * (X0 k) ^ 3 := by
      have h : d ∣ (A * (X0 k : ℤ) ^ 3).natAbs := Nat.gcd_dvd_left _ _
      rwa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h
    have hd2 : d ∣ B.natAbs * (Y0 k) ^ 3 := by
      have h : d ∣ (B * (Y0 k : ℤ) ^ 3).natAbs := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      rwa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h
    have hd3 : d ∣ C_int.natAbs * (Z0 k) ^ 3 := by
      have h : d ∣ (C_int * (Z0 k : ℤ) ^ 3).natAbs := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
      rwa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h
    have hABC_pos : 0 < A.natAbs * B.natAbs * C_int.natAbs :=
      Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.2 hA_ne) (Int.natAbs_pos.2 hB_ne)) (Int.natAbs_pos.2 hC_ne)
    have hmul_dvd1 : d ∣ (A.natAbs * B.natAbs * C_int.natAbs) * (seq (φ1 k)).1 := by
      rw [hX0_eq k]
      exact dvd_trans hd1 ⟨B.natAbs * C_int.natAbs * rx.val, by ring⟩
    have hmul_dvd2 : d ∣ (A.natAbs * B.natAbs * C_int.natAbs) * (seq (φ1 k)).2.1 := by
      rw [hY0_eq k]
      exact dvd_trans hd2 ⟨A.natAbs * C_int.natAbs * ry.val, by ring⟩
    have hmul_dvd3 : d ∣ (A.natAbs * B.natAbs * C_int.natAbs) * (seq (φ1 k)).2.2 := by
      rw [hZ0_eq k]
      exact dvd_trans hd3 ⟨A.natAbs * B.natAbs * rz.val, by ring⟩
    have hd_all : d ∣ (A.natAbs * B.natAbs * C_int.natAbs) *
        Nat.gcd (seq (φ1 k)).1 (Nat.gcd (seq (φ1 k)).2.1 (seq (φ1 k)).2.2) := by
      rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left]
      exact Nat.dvd_gcd hmul_dvd1 (Nat.dvd_gcd hmul_dvd2 hmul_dvd3)
    have hgcd_pos : 0 < Nat.gcd (seq (φ1 k)).1 (Nat.gcd (seq (φ1 k)).2.1 (seq (φ1 k)).2.2) :=
      Nat.gcd_pos_of_pos_left _ (hseq_mem (φ1 k)).1.1
    have hle_prod : d ≤ (A.natAbs * B.natAbs * C_int.natAbs) *
        Nat.gcd (seq (φ1 k)).1 (Nat.gcd (seq (φ1 k)).2.1 (seq (φ1 k)).2.2) :=
      Nat.le_of_dvd (Nat.mul_pos hABC_pos hgcd_pos) hd_all
    exact le_trans hle_prod (le_trans (Nat.mul_le_mul_left _ (hseq_mem (φ1 k)).2.2.2.2) (le_max_right _ _))
  let H0 : ℕ → ℕ := fun k =>
    max (A * (X0 k : ℤ) ^ 3).natAbs (max (B * (Y0 k : ℤ) ^ 3).natAbs (C_int * (Z0 k : ℤ) ^ 3).natAbs)
  have hH0_tendsto : Filter.Tendsto H0 Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    have hfin : { k : ℕ | H0 k < M }.Finite := by
      let box : Set (ℕ × ℕ × ℕ) :=
        (Set.Iic (rx.val * M)) ×ˢ ((Set.Iic (ry.val * M)) ×ˢ (Set.Iic (rz.val * M)))
      have hbox_fin : box.Finite :=
        (Set.finite_Iic _).prod ((Set.finite_Iic _).prod (Set.finite_Iic _))
      have hinj : Function.Injective (fun k => seq (φ1 k)) := hseq_inj.comp hφ1_mono.injective
      refine (hbox_fin.preimage (hinj.injOn)).subset ?_
      intro k hk
      simp only [Set.mem_setOf_eq] at hk
      simp only [Set.mem_preimage, box, Set.mem_prod, Set.mem_Iic]
      have hx3 : (X0 k) ^ 3 ≤ H0 k := by
        have h1 : (X0 k) ^ 3 ≤ A.natAbs * (X0 k) ^ 3 := Nat.le_mul_of_pos_left _ (Int.natAbs_pos.2 hA_ne)
        have h2 : A.natAbs * (X0 k) ^ 3 = (A * (X0 k : ℤ) ^ 3).natAbs := by simp [Int.natAbs_mul, Int.natAbs_pow]
        exact le_trans h1 (h2 ▸ le_max_left _ _)
      have hy3 : (Y0 k) ^ 3 ≤ H0 k := by
        have h1 : (Y0 k) ^ 3 ≤ B.natAbs * (Y0 k) ^ 3 := Nat.le_mul_of_pos_left _ (Int.natAbs_pos.2 hB_ne)
        have h2 : B.natAbs * (Y0 k) ^ 3 = (B * (Y0 k : ℤ) ^ 3).natAbs := by simp [Int.natAbs_mul, Int.natAbs_pow]
        exact le_trans h1 (h2 ▸ le_trans (le_max_left _ _) (le_max_right _ _))
      have hz3 : (Z0 k) ^ 3 ≤ H0 k := by
        have h1 : (Z0 k) ^ 3 ≤ C_int.natAbs * (Z0 k) ^ 3 := Nat.le_mul_of_pos_left _ (Int.natAbs_pos.2 hC_ne)
        have h2 : C_int.natAbs * (Z0 k) ^ 3 = (C_int * (Z0 k : ℤ) ^ 3).natAbs := by simp [Int.natAbs_mul, Int.natAbs_pow]
        exact le_trans h1 (h2 ▸ le_trans (le_max_right _ _) (le_max_right _ _))
      refine ⟨?_, ?_, ?_⟩
      · rw [hX0_eq k]; exact Nat.mul_le_mul_left _ (le_trans hx3 (le_of_lt hk))
      · rw [hY0_eq k]; exact Nat.mul_le_mul_left _ (le_trans hy3 (le_of_lt hk))
      · rw [hZ0_eq k]; exact Nat.mul_le_mul_left _ (le_trans hz3 (le_of_lt hk))
    obtain ⟨K, hK⟩ := hfin.bddAbove
    refine ⟨K + 1, fun k hk => ?_⟩
    by_contra hlt
    push_neg at hlt
    have := hK hlt
    omega
  obtain ⟨K_start, hK_start⟩ := (Filter.tendsto_atTop_atTop.1 hH0_tendsto) 2
  let X1 : ℕ → ℕ := fun k => X0 (k + K_start)
  let Y1 : ℕ → ℕ := fun k => Y0 (k + K_start)
  let Z1 : ℕ → ℕ := fun k => Z0 (k + K_start)
  let H1 : ℕ → ℕ := fun k => H0 (k + K_start)
  have hH1_ge2 : ∀ k, 2 ≤ H1 k := fun k => hK_start (k + K_start) (by omega)
  have hH1_tendsto : Filter.Tendsto H1 Filter.atTop Filter.atTop :=
    hH0_tendsto.comp (Filter.tendsto_add_atTop_nat K_start)
  let g_val : ℕ → ℕ := fun k =>
    Nat.gcd (A * (X1 k : ℤ) ^ 3).natAbs (Nat.gcd (B * (Y1 k : ℤ) ^ 3).natAbs (C_int * (Z1 k : ℤ) ^ 3).natAbs)
  let e_val : ℕ → S1 → ℕ := fun k p =>
    (B * (Y1 k : ℤ) ^ 3).natAbs.factorization p.1 - (g_val k).factorization p.1
  let lam : ℕ → Option S1 → ℝ := fun k v =>
    match v with
    | none => (Real.log (H1 k : ℝ) - Real.log ((B * (Y1 k : ℤ) ^ 3).natAbs : ℝ)) / Real.log (H1 k : ℝ)
    | some p => ((e_val k p : ℝ) * Real.log (p.1 : ℝ)) / Real.log (H1 k : ℝ)
  have hlogH_pos : ∀ k, 0 < Real.log (H1 k : ℝ) := fun k =>
    Real.log_pos (by exact_mod_cast (show 1 < H1 k by have := hH1_ge2 k; omega))
  have hBY_pos : ∀ k, 0 < (B * (Y1 k : ℤ) ^ 3).natAbs := fun k =>
    Int.natAbs_pos.2 (mul_ne_zero hB_ne (pow_ne_zero 3 (by exact_mod_cast (hY0_su (k + K_start)).1.ne')))
  have hAX_pos : ∀ k, 0 < (A * (X1 k : ℤ) ^ 3).natAbs := fun k =>
    Int.natAbs_pos.2 (mul_ne_zero hA_ne (pow_ne_zero 3 (by exact_mod_cast (hX0_su (k + K_start)).1.ne')))
  have hCZ_pos : ∀ k, 0 < (C_int * (Z1 k : ℤ) ^ 3).natAbs := fun k =>
    Int.natAbs_pos.2 (mul_ne_zero hC_ne (pow_ne_zero 3 (by exact_mod_cast (hZ0_su (k + K_start)).1.ne')))
  have hg_pos : ∀ k, 0 < g_val k := fun k => Nat.gcd_pos_of_pos_left _ (hAX_pos k)
  have hg_le : ∀ k, g_val k ≤ g0 := fun k => hgcd0_le (k + K_start)
  have hg_dvd_BY : ∀ k, g_val k ∣ (B * (Y1 k : ℤ) ^ 3).natAbs := fun k =>
    dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hg_fac_le_BY : ∀ k (p : S1), (g_val k).factorization p.1 ≤ (B * (Y1 k : ℤ) ^ 3).natAbs.factorization p.1 :=
    fun k p => (Nat.factorization_le_iff_dvd (hg_pos k).ne' (hBY_pos k).ne').2 (hg_dvd_BY k) p.1
  have hlam_mem : ∀ k, lam k ∈ Set.pi Set.univ (fun _ : Option S1 => Set.Icc (0 : ℝ) 1) := by
    intro k v _
    have hlogH := hlogH_pos k
    cases v with
    | none =>
      dsimp [lam]
      have hBY_le : (B * (Y1 k : ℤ) ^ 3).natAbs ≤ H1 k := le_trans (le_max_left _ _) (le_max_right _ _)
      have hlog_le : Real.log ((B * (Y1 k : ℤ) ^ 3).natAbs : ℝ) ≤ Real.log (H1 k : ℝ) :=
        Real.log_le_log (by exact_mod_cast hBY_pos k) (by exact_mod_cast hBY_le)
      have hlog_nn : 0 ≤ Real.log ((B * (Y1 k : ℤ) ^ 3).natAbs : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (hBY_pos k : 1 ≤ _))
      exact ⟨div_nonneg (by linarith) hlogH.le, (div_le_one hlogH).2 (by linarith)⟩
    | some p =>
      dsimp [lam]
      have hp_ge2 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast (hS1_prime p.1 p.2).one_lt.le
      have hlogp_nn : 0 ≤ Real.log (p.1 : ℝ) := Real.log_nonneg hp_ge2
      refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) hlogp_nn) hlogH.le, ?_⟩
      rw [div_le_one hlogH]
      have he_le : e_val k p ≤ (B * (Y1 k : ℤ) ^ 3).natAbs.factorization p.1 := Nat.sub_le _ _
      have hpow_dvd : p.1 ^ (e_val k p) ∣ (B * (Y1 k : ℤ) ^ 3).natAbs :=
        dvd_trans (Nat.pow_dvd_pow _ he_le) (Nat.ordProj_dvd _ _)
      have hpow_le : p.1 ^ (e_val k p) ≤ H1 k :=
        le_trans (Nat.le_of_dvd (hBY_pos k) hpow_dvd) (le_trans (le_max_left _ _) (le_max_right _ _))
      have hlog_pow : (e_val k p : ℝ) * Real.log (p.1 : ℝ) = Real.log (((p.1 ^ (e_val k p) : ℕ) : ℝ)) := by
        push_cast; rw [Real.log_pow]
      rw [hlog_pow]
      exact Real.log_le_log (by exact_mod_cast pow_pos (hS1_prime p.1 p.2).pos _) (by exact_mod_cast hpow_le)
  have hlam_sum : ∀ k, ∑ v : Option S1, lam k v = 1 - Real.log (g_val k : ℝ) / Real.log (H1 k : ℝ) := by
    intro k
    rw [Fintype.sum_option]
    dsimp [lam]
    have hlogH := (hlogH_pos k).ne'
    have hB_pf : B.natAbs.primeFactors ⊆ S1 := fun p hp => by simp [S1, hp]
    have hBY_S1 : ∀ p, p.Prime → p ∣ (B * (Y1 k : ℤ) ^ 3).natAbs → p ∈ S1 :=
      hprod_S1 B hB_ne hB_pf (Y1 k) (hY0_su (k + K_start))
    have hg_S1 : ∀ p, p.Prime → p ∣ g_val k → p ∈ S1 :=
      fun p hp hd => hBY_S1 p hp (dvd_trans hd (hg_dvd_BY k))
    have hlogBY := log_nat_eq_sum_factorization (hBY_pos k) hBY_S1 hS1_prime
    have hlogg := log_nat_eq_sum_factorization (hg_pos k) hg_S1 hS1_prime
    have hsum_e : ∑ p ∈ S1.attach, ((e_val k p : ℝ) * Real.log (p.1 : ℝ)) =
        Real.log ((B * (Y1 k : ℤ) ^ 3).natAbs : ℝ) - Real.log (g_val k : ℝ) := by
      rw [hlogBY, hlogg, ← Finset.sum_sub_distrib, ← Finset.sum_attach S1]
      apply Finset.sum_congr rfl
      intro p _
      have hsub : (e_val k p : ℝ) = ((B * (Y1 k : ℤ) ^ 3).natAbs.factorization p.1 : ℝ) -
          ((g_val k).factorization p.1 : ℝ) := by
        dsimp [e_val]; rw [Nat.cast_sub (hg_fac_le_BY k p)]
      rw [hsub]; ring
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, hsum_e]
    field_simp
    ring
  have hcomp : IsCompact (Set.pi Set.univ (fun _ : Option S1 => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨lam_star, hlam_star_mem, φ2, hφ2_mono, hφ2_tendsto⟩ := hcomp.tendsto_subseq hlam_mem
  have hsum_star : ∑ v : Option S1, lam_star v = 1 := by
    have h1 : Filter.Tendsto (fun k => ∑ v : Option S1, lam (φ2 k) v) Filter.atTop
        (nhds (∑ v : Option S1, lam_star v)) :=
      tendsto_finset_sum _ (fun v _ => (continuous_apply v).continuousAt.tendsto.comp hφ2_tendsto)
    have h2 : Filter.Tendsto (fun k => 1 - Real.log (g_val (φ2 k) : ℝ) / Real.log (H1 (φ2 k) : ℝ))
        Filter.atTop (nhds 1) := by
      have hdiv0 : Filter.Tendsto (fun k => Real.log (g_val (φ2 k) : ℝ) / Real.log (H1 (φ2 k) : ℝ))
          Filter.atTop (nhds 0) := by
        have hH_top : Filter.Tendsto (fun k => Real.log (H1 (φ2 k) : ℝ)) Filter.atTop Filter.atTop :=
          Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (hH1_tendsto.comp hφ2_mono.tendsto_atTop))
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.1 hH_top) ((Real.log (g0 : ℝ) + 1) / ε)
        refine ⟨N, fun k hk => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast hg_pos _)) (hlogH_pos _).le)]
        have hg_log_le : Real.log (g_val (φ2 k) : ℝ) ≤ Real.log (g0 : ℝ) :=
          Real.log_le_log (by exact_mod_cast hg_pos _) (by exact_mod_cast hg_le _)
        have hlogH := hlogH_pos (φ2 k)
        have hbig := hN k hk
        rw [div_lt_iff₀ hlogH]
        have hmul : (Real.log (g0 : ℝ) + 1) / ε * ε ≤ Real.log (H1 (φ2 k) : ℝ) * ε :=
          mul_le_mul_of_nonneg_right hbig hε.le
        rw [div_mul_cancel₀ _ hε.ne'] at hmul
        linarith
      simpa using tendsto_const_nhds.sub hdiv0
    have heq_fn : (fun k => ∑ v : Option S1, lam (φ2 k) v) =
        (fun k => 1 - Real.log (g_val (φ2 k) : ℝ) / Real.log (H1 (φ2 k) : ℝ)) :=
      funext (fun k => hlam_sum (φ2 k))
    rw [heq_fn] at h1
    exact tendsto_nhds_unique h1 h2
  let T_fin : Finset S1 := Finset.univ.filter (fun p => 0 < lam_star (some p))
  have he_large_ev : ∃ K_e : ℕ, ∀ k ≥ K_e, ∀ p ∈ T_fin, 4 ≤ e_val (φ2 k) p := by
    have hper : ∀ p ∈ T_fin, ∃ Kp, ∀ k ≥ Kp, 4 ≤ e_val (φ2 k) p := by
      intro p hp
      have hp_pos : 0 < lam_star (some p) := (Finset.mem_filter.1 hp).2
      have htend : Filter.Tendsto (fun k => lam (φ2 k) (some p)) Filter.atTop (nhds (lam_star (some p))) :=
        (continuous_apply (some p)).continuousAt.tendsto.comp hφ2_tendsto
      obtain ⟨K1, hK1⟩ := (Metric.tendsto_atTop.1 htend) (lam_star (some p) / 2) (by linarith)
      have hH_top : Filter.Tendsto (fun k => Real.log (H1 (φ2 k) : ℝ)) Filter.atTop Filter.atTop :=
        Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (hH1_tendsto.comp hφ2_mono.tendsto_atTop))
      obtain ⟨K2, hK2⟩ := (Filter.tendsto_atTop_atTop.1 hH_top) (8 * Real.log (p.1 : ℝ) / lam_star (some p))
      refine ⟨max K1 K2, fun k hk => ?_⟩
      have h1 := hK1 k (le_trans (le_max_left _ _) hk)
      rw [Real.dist_eq] at h1
      have hlam_ge : lam_star (some p) / 2 < lam (φ2 k) (some p) := by have := (abs_lt.1 h1).1; linarith
      dsimp [lam] at hlam_ge
      have hlogH := hlogH_pos (φ2 k)
      rw [lt_div_iff₀ hlogH] at hlam_ge
      have hlogp_pos : 0 < Real.log (p.1 : ℝ) := Real.log_pos (by exact_mod_cast (hS1_prime p.1 p.2).one_lt)
      have h2 := hK2 k (le_trans (le_max_right _ _) hk)
      have hmul : (lam_star (some p) / 2) * (8 * Real.log (p.1 : ℝ) / lam_star (some p)) ≤
          (lam_star (some p) / 2) * Real.log (H1 (φ2 k) : ℝ) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      have hsimp : (lam_star (some p) / 2) * (8 * Real.log (p.1 : ℝ) / lam_star (some p)) = 4 * Real.log (p.1 : ℝ) := by
        field_simp; ring
      rw [hsimp] at hmul
      have hlt4 : (4 : ℝ) * Real.log (p.1 : ℝ) < (e_val (φ2 k) p : ℝ) * Real.log (p.1 : ℝ) := lt_of_le_of_lt hmul hlam_ge
      have he_gt : (4 : ℝ) < (e_val (φ2 k) p : ℝ) := lt_of_mul_lt_mul_right hlt4 hlogp_pos.le
      have : 4 < e_val (φ2 k) p := by exact_mod_cast he_gt
      omega
    choose Kp hKp using hper
    refine ⟨T_fin.sup (fun p => if h : p ∈ T_fin then Kp p h else 0), fun k hk p hp => ?_⟩
    have hle : Kp p hp ≤ T_fin.sup (fun q => if h : q ∈ T_fin then Kp q h else 0) := by
      have := Finset.le_sup (f := fun q => if h : q ∈ T_fin then Kp q h else 0) hp
      simpa [hp] using this
    exact hKp p hp k (le_trans hle hk)
  obtain ⟨K_e, hK_e⟩ := he_large_ev
  have hv_le_g0 : ∀ k ≥ K_e, ∀ p ∈ T_fin,
      (X1 (φ2 k)).factorization p.1 ≤ g0 ∧ (Z1 (φ2 k)).factorization p.1 ≤ g0 ∧
      (C_int * (Z1 (φ2 k) : ℤ) ^ 3).natAbs.factorization p.1 = (g_val (φ2 k)).factorization p.1 := by
    intro k hk p hp
    have he4 := hK_e k hk p hp
    have hp_prime := hS1_prime p.1 p.2
    set m := φ2 k
    set vg := (g_val m).factorization p.1
    set vA := (A * (X1 m : ℤ) ^ 3).natAbs.factorization p.1
    set vB := (B * (Y1 m : ℤ) ^ 3).natAbs.factorization p.1
    set vC := (C_int * (Z1 m : ℤ) ^ 3).natAbs.factorization p.1
    have hvg_eq : vg = min vA (min vB vC) := by
      dsimp [vg, g_val, vA, vB, vC]
      rw [Nat.factorization_gcd (hAX_pos m).ne' (Nat.gcd_pos_of_pos_left _ (hBY_pos m)).ne',
          Nat.factorization_gcd (hBY_pos m).ne' (hCZ_pos m).ne']
      simp
    have hvg_lt_vB : vg < vB := by dsimp [e_val] at he4; omega
    have hvA_eq_vC : vA = vC := by
      have heq_m := heq_cube0 (m + K_start)
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hvA_lt_vB : vA < vB := by
          by_contra h
          have hle : vB ≤ vA := by omega
          have hmin1 : min vB vC = vB := min_eq_left (by omega)
          have hmin2 : min vA vB = vB := min_eq_right hle
          rw [hvg_eq, hmin1, hmin2] at hvg_lt_vB
          omega
        have hdB : (p.1 : ℤ) ^ (vA + 1) ∣ B * (Y1 m : ℤ) ^ 3 :=
          Int.natAbs_dvd_natAbs.1 (by simpa [Int.natAbs_pow] using (hp_prime.pow_dvd_iff_le_factorization (hBY_pos m).ne').2 (by omega : vA + 1 ≤ vB))
        have hdC : (p.1 : ℤ) ^ (vA + 1) ∣ C_int * (Z1 m : ℤ) ^ 3 :=
          Int.natAbs_dvd_natAbs.1 (by simpa [Int.natAbs_pow] using (hp_prime.pow_dvd_iff_le_factorization (hCZ_pos m).ne').2 (by omega : vA + 1 ≤ vC))
        have hdA : (p.1 : ℤ) ^ (vA + 1) ∣ A * (X1 m : ℤ) ^ 3 := by
          have : A * (X1 m : ℤ) ^ 3 = C_int * (Z1 m : ℤ) ^ 3 - B * (Y1 m : ℤ) ^ 3 := by dsimp [X1, Y1, Z1]; linarith
          rw [this]; exact dvd_sub hdC hdB
        have hleA : vA + 1 ≤ vA :=
          (hp_prime.pow_dvd_iff_le_factorization (hAX_pos m).ne').1 (by have := Int.natAbs_dvd_natAbs.2 hdA; simpa [Int.natAbs_pow] using this)
        omega
      · have hvC_lt_vB : vC < vB := by
          by_contra h
          have hle : vB ≤ vC := by omega
          have hmin1 : min vB vC = vB := min_eq_left hle
          have hmin2 : min vA vB = vB := min_eq_right (by omega)
          rw [hvg_eq, hmin1, hmin2] at hvg_lt_vB
          omega
        have hdB : (p.1 : ℤ) ^ (vC + 1) ∣ B * (Y1 m : ℤ) ^ 3 :=
          Int.natAbs_dvd_natAbs.1 (by simpa [Int.natAbs_pow] using (hp_prime.pow_dvd_iff_le_factorization (hBY_pos m).ne').2 (by omega : vC + 1 ≤ vB))
        have hdA : (p.1 : ℤ) ^ (vC + 1) ∣ A * (X1 m : ℤ) ^ 3 :=
          Int.natAbs_dvd_natAbs.1 (by simpa [Int.natAbs_pow] using (hp_prime.pow_dvd_iff_le_factorization (hAX_pos m).ne').2 (by omega : vC + 1 ≤ vA))
        have hdC : (p.1 : ℤ) ^ (vC + 1) ∣ C_int * (Z1 m : ℤ) ^ 3 := by
          have : C_int * (Z1 m : ℤ) ^ 3 = A * (X1 m : ℤ) ^ 3 + B * (Y1 m : ℤ) ^ 3 := by dsimp [X1, Y1, Z1]; linarith
          rw [this]; exact dvd_add hdA hdB
        have hleC : vC + 1 ≤ vC :=
          (hp_prime.pow_dvd_iff_le_factorization (hCZ_pos m).ne').1 (by have := Int.natAbs_dvd_natAbs.2 hdC; simpa [Int.natAbs_pow] using this)
        omega
    have hvC_lt_vB : vC < vB := by
      by_contra h
      have hle : vB ≤ vC := by omega
      have hmin1 : min vB vC = vB := min_eq_left hle
      have hmin2 : min vA vB = vB := min_eq_right (by omega)
      rw [hvg_eq, hmin1, hmin2] at hvg_lt_vB
      omega
    have hvC_eq_vg : vC = vg := by
      rw [hvg_eq, hvA_eq_vC, min_eq_right (le_of_lt hvC_lt_vB), min_self]
    have hvA_eq_vg : vA = vg := by rw [hvA_eq_vC, hvC_eq_vg]
    have hvg_le_g0 : vg ≤ g0 := by
      have h1 : vg < 2 ^ vg := Nat.lt_two_pow_self
      have h2 : 2 ^ vg ≤ p.1 ^ vg := Nat.pow_le_pow_left hp_prime.two_le vg
      have h3 : p.1 ^ vg ≤ g_val m := Nat.le_of_dvd (hg_pos m) (Nat.ordProj_dvd _ _)
      have h4 := hg_le m
      omega
    have hvX_le : (X1 m).factorization p.1 ≤ vA := by
      dsimp [vA, X1]
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
          Nat.factorization_mul (Int.natAbs_ne_zero.2 hA_ne) (pow_ne_zero 3 (hX0_su (m + K_start)).1.ne'),
          Nat.factorization_pow]
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      omega
    have hvZ_le : (Z1 m).factorization p.1 ≤ vC := by
      dsimp [vC, Z1]
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
          Nat.factorization_mul (Int.natAbs_ne_zero.2 hC_ne) (pow_ne_zero 3 (hZ0_su (m + K_start)).1.ne'),
          Nat.factorization_pow]
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      omega
    exact ⟨le_trans hvX_le (hvA_eq_vg ▸ hvg_le_g0), le_trans hvZ_le (hvC_eq_vg ▸ hvg_le_g0), hvC_eq_vg⟩
  let shift : ℕ → ℕ := fun k => φ2 (k + K_e)
  have hshift_mono : StrictMono shift := hφ2_mono.comp (fun _ _ h => by omega)
  let modData : ℕ → (p : S1) → Fin (g0 + 1) × Fin (g0 + 1) × ZMod (9 * p.1) × ZMod (9 * p.1) :=
    fun k p =>
      if hp : p ∈ T_fin then
        (⟨(X1 (shift k)).factorization p.1, by dsimp only [shift]; have := (hv_le_g0 (k + K_e) (by omega) p hp).1; omega⟩,
         ⟨(Z1 (shift k)).factorization p.1, by dsimp only [shift]; have := (hv_le_g0 (k + K_e) (by omega) p hp).2.1; omega⟩,
         ((redPart (X1 (shift k)) p.1 : ℕ) : ZMod (9 * p.1)),
         ((redPart (Z1 (shift k)) p.1 : ℕ) : ZMod (9 * p.1)))
      else (⟨0, by omega⟩, ⟨0, by omega⟩, 0, 0)
  haveI : ∀ p : S1, NeZero (9 * p.1) := fun p => ⟨by have := (hS1_prime p.1 p.2).ne_zero; omega⟩
  obtain ⟨d_star, φ3, hφ3_mono, hφ3_eq⟩ := extract_subseq_of_finite modData
  let idx : ℕ → ℕ := fun k => shift (φ3 k)
  have hidx_mono : StrictMono idx := hshift_mono.comp hφ3_mono
  have hidx_lam : Filter.Tendsto (fun k => lam (idx k)) Filter.atTop (nhds lam_star) :=
    hφ2_tendsto.comp ((Filter.tendsto_add_atTop_nat K_e).comp hφ3_mono.tendsto_atTop)
  have hidx_H : Filter.Tendsto (fun k => H1 (idx k)) Filter.atTop Filter.atTop :=
    hH1_tendsto.comp hidx_mono.tendsto_atTop
  let s_card : ℕ := Fintype.card (Option S1)
  have hs_pos : 0 < s_card := Fintype.card_pos
  let δ : ℝ := 1 / (100 * (s_card : ℝ))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hclose_ev : ∃ K_cl, ∀ k ≥ K_cl, ∀ v : Option S1, |lam (idx k) v - lam_star v| < δ := by
    have hper : ∀ v : Option S1, ∃ Kv, ∀ k ≥ Kv, |lam (idx k) v - lam_star v| < δ := fun v => by
      have ht := (continuous_apply v).continuousAt.tendsto.comp hidx_lam
      obtain ⟨Kv, hKv⟩ := (Metric.tendsto_atTop.1 ht) δ hδ_pos
      exact ⟨Kv, fun k hk => by simpa [Real.dist_eq] using hKv k hk⟩
    choose Kv hKv using hper
    exact ⟨Finset.univ.sup Kv, fun k hk v => hKv v k (le_trans (Finset.le_sup (Finset.mem_univ v)) hk)⟩
  obtain ⟨K_cl, hK_cl⟩ := hclose_ev
  have hsmall_z_ev : ∃ K_z, ∀ k ≥ K_z, 0 < lam_star none →
      |(B * (Y1 (idx k) : ℤ) ^ 3 : ℚ) / (C_int * (Z1 (idx k) : ℤ) ^ 3 : ℚ)| ≤ 1 / 4 ∧
      (H1 (idx k) : ℝ) / 2 ≤ ((C_int * (Z1 (idx k) : ℤ) ^ 3).natAbs : ℝ) := by
    by_cases hinf_pos : 0 < lam_star none
    · have ht := (continuous_apply (none : Option S1)).continuousAt.tendsto.comp hidx_lam
      obtain ⟨K1, hK1⟩ := (Metric.tendsto_atTop.1 ht) (lam_star none / 2) (by linarith)
      have hH_top : Filter.Tendsto (fun k => Real.log (H1 (idx k) : ℝ)) Filter.atTop Filter.atTop :=
        Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hidx_H)
      obtain ⟨K2, hK2⟩ := (Filter.tendsto_atTop_atTop.1 hH_top) (2 * Real.log 10 / lam_star none)
      refine ⟨max K1 K2, fun k hk _ => ?_⟩
      have h1 := hK1 k (le_trans (le_max_left _ _) hk)
      simp only [Function.comp_apply, Real.dist_eq] at h1
      have hlam_ge : lam_star none / 2 < lam (idx k) none := by have := (abs_lt.1 h1).1; linarith
      dsimp [lam] at hlam_ge
      have hlogH := hlogH_pos (idx k)
      rw [lt_div_iff₀ hlogH] at hlam_ge
      have h2 := hK2 k (le_trans (le_max_right _ _) hk)
      have hmul : (lam_star none / 2) * (2 * Real.log 10 / lam_star none) ≤
          (lam_star none / 2) * Real.log (H1 (idx k) : ℝ) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      have hsimp : (lam_star none / 2) * (2 * Real.log 10 / lam_star none) = Real.log 10 := by field_simp
      rw [hsimp] at hmul
      have hlog_ratio : Real.log 10 < Real.log (H1 (idx k) : ℝ) - Real.log ((B * (Y1 (idx k) : ℤ) ^ 3).natAbs : ℝ) :=
        lt_of_le_of_lt hmul hlam_ge
      have h10_lt : 10 * ((B * (Y1 (idx k) : ℤ) ^ 3).natAbs : ℝ) < (H1 (idx k) : ℝ) := by
        have hposB : (0 : ℝ) < ((B * (Y1 (idx k) : ℤ) ^ 3).natAbs : ℝ) := by exact_mod_cast hBY_pos (idx k)
        have hexp := Real.exp_lt_exp.2 (show Real.log (10 * ((B * (Y1 (idx k) : ℤ) ^ 3).natAbs : ℝ)) < Real.log (H1 (idx k) : ℝ) by
          rw [Real.log_mul (by norm_num) hposB.ne']; linarith)
        rw [Real.exp_log (by positivity), Real.exp_log (by exact_mod_cast (show 0 < H1 (idx k) by have := hH1_ge2 (idx k); omega))] at hexp
        exact hexp
      have heq_k := heq_cube0 (idx k + K_start)
      have hH_le_C : (H1 (idx k) : ℝ) - ((B * (Y1 (idx k) : ℤ) ^ 3).natAbs : ℝ) ≤ ((C_int * (Z1 (idx k) : ℤ) ^ 3).natAbs : ℝ) := by
        have htri1 : ((A * (X1 (idx k) : ℤ) ^ 3).natAbs : ℝ) ≤
            ((C_int * (Z1 (idx k) : ℤ) ^ 3).natAbs : ℝ) + ((B * (Y1 (idx k) : ℤ) ^ 3).natAbs : ℝ) := by
          have hsub : A * (X1 (idx k) : ℤ) ^ 3 = C_int * (Z1 (idx k) : ℤ) ^ 3 - B * (Y1 (idx k) : ℤ) ^ 3 := by
            dsimp [X1, Y1, Z1]; linarith
          have hnat : (A * (X1 (idx k) : ℤ) ^ 3).natAbs ≤
              (C_int * (Z1 (idx k) : ℤ) ^ 3).natAbs + (B * (Y1 (idx k) : ℤ) ^ 3).natAbs := by
            rw [hsub]; exact Int.natAbs_sub_le _ _
          exact_mod_cast hnat
        have hH_eq : (H1 (idx k) : ℝ) = max ((A * (X1 (idx k) : ℤ) ^ 3).natAbs : ℝ)
            (max ((B * (Y1 (idx k) : ℤ) ^ 3).natAbs : ℝ) ((C_int * (Z1 (idx k) : ℤ) ^ 3).natAbs : ℝ)) := by
          dsimp [H1, H0, X1, Y1, Z1]; push_cast; rfl
        rw [hH_eq]
        have : max ((A * (X1 (idx k) : ℤ) ^ 3).natAbs : ℝ)
            (max ((B * (Y1 (idx k) : ℤ) ^ 3).natAbs : ℝ) ((C_int * (Z1 (idx k) : ℤ) ^ 3).natAbs : ℝ)) ≤
            ((C_int * (Z1 (idx k) : ℤ) ^ 3).natAbs : ℝ) + ((B * (Y1 (idx k) : ℤ) ^ 3).natAbs : ℝ) :=
          max_le htri1 (max_le (by linarith) (by linarith))
        linarith
      have hC_ge : (H1 (idx k) : ℝ) / 2 ≤ ((C_int * (Z1 (idx k) : ℤ) ^ 3).natAbs : ℝ) := by linarith
      refine ⟨?_, hC_ge⟩
      have hnat_ineq : 4 * (B * (Y1 (idx k) : ℤ) ^ 3).natAbs ≤ (C_int * (Z1 (idx k) : ℤ) ^ 3).natAbs := by
        have hr : (4 : ℝ) * ((B * (Y1 (idx k) : ℤ) ^ 3).natAbs : ℝ) ≤
            ((C_int * (Z1 (idx k) : ℤ) ^ 3).natAbs : ℝ) := by linarith
        exact_mod_cast hr
      have hq_ineq : 4 * ((B * (Y1 (idx k) : ℤ) ^ 3).natAbs : ℚ) ≤
          ((C_int * (Z1 (idx k) : ℤ) ^ 3).natAbs : ℚ) := by exact_mod_cast hnat_ineq
      have hCpos : (0 : ℚ) < ((C_int * (Z1 (idx k) : ℤ) ^ 3).natAbs : ℚ) := by exact_mod_cast hCZ_pos (idx k)
      have hnum_eq : |(B * (Y1 (idx k) : ℤ) ^ 3 : ℚ)| = ((B * (Y1 (idx k) : ℤ) ^ 3).natAbs : ℚ) := by
        rw [show (B * (Y1 (idx k) : ℤ) ^ 3 : ℚ) = ((B * (Y1 (idx k) : ℤ) ^ 3 : ℤ) : ℚ) by push_cast; rfl,
            ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have hden_eq : |(C_int * (Z1 (idx k) : ℤ) ^ 3 : ℚ)| = ((C_int * (Z1 (idx k) : ℤ) ^ 3).natAbs : ℚ) := by
        rw [show (C_int * (Z1 (idx k) : ℤ) ^ 3 : ℚ) = ((C_int * (Z1 (idx k) : ℤ) ^ 3 : ℤ) : ℚ) by push_cast; rfl,
            ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [abs_div, hnum_eq, hden_eq, div_le_iff₀ hCpos]
      linarith
    · exact ⟨0, fun _ _ h => absurd h hinf_pos⟩
  obtain ⟨K_z, hK_z⟩ := hsmall_z_ev
  have hlogH_top : Filter.Tendsto (fun k => Real.log (H1 (idx k) : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hidx_H)
  obtain ⟨K_big, hK_big⟩ := (Filter.tendsto_atTop_atTop.1 hlogH_top) (10 * Real.log (10 ^ 20 : ℝ))
  let k0 : ℕ := max K_cl (max K_z K_big)
  obtain ⟨K_1, hK_1⟩ := (Filter.tendsto_atTop_atTop.1 hidx_H) ((H1 (idx k0)) ^ 100)
  let k1 : ℕ := max (k0 + 1) K_1
  have hk0_cl : K_cl ≤ k0 := le_max_left _ _
  have hk1_cl : K_cl ≤ k1 := le_trans hk0_cl (by omega)
  have hk0_z : K_z ≤ k0 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hk1_z : K_z ≤ k1 := le_trans hk0_z (by omega)
  have hCbig_log : Real.log (10 ^ 20 : ℝ) ≤ Real.log (H1 (idx k0) : ℝ) / 10 := by
    have h : 10 * Real.log (10 ^ 20 : ℝ) ≤ Real.log (H1 (idx k0) : ℝ) :=
      hK_big k0 (le_trans (le_max_right _ _) (le_max_right _ _))
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10), mul_comm]
    exact h
  have hH1_huge : (H1 (idx k0)) ^ 100 ≤ H1 (idx k1) := hK_1 k1 (le_max_right _ _)
  set m0 := idx k0
  set m1 := idx k1
  have hvX_eq : ∀ p ∈ T_fin, (X1 m0).factorization p.1 = (X1 m1).factorization p.1 := by
    intro p hp
    have h0 := congrArg (fun f => (f p).1.val) (hφ3_eq k0)
    have h1 := congrArg (fun f => (f p).1.val) (hφ3_eq k1)
    have heq := h0.trans h1.symm
    dsimp [modData] at heq; rw [dif_pos hp, dif_pos hp] at heq; exact heq
  have hvZ_eq : ∀ p ∈ T_fin, (Z1 m0).factorization p.1 = (Z1 m1).factorization p.1 := by
    intro p hp
    have h0 := congrArg (fun f => (f p).2.1.val) (hφ3_eq k0)
    have h1 := congrArg (fun f => (f p).2.1.val) (hφ3_eq k1)
    have heq := h0.trans h1.symm
    dsimp [modData] at heq; rw [dif_pos hp, dif_pos hp] at heq; exact heq
  have hredX_eq : ∀ p ∈ T_fin, ((redPart (X1 m0) p.1 : ℕ) : ZMod (9 * p.1)) =
      ((redPart (X1 m1) p.1 : ℕ) : ZMod (9 * p.1)) := by
    intro p hp
    have h0 := congrArg (fun f => (f p).2.2.1) (hφ3_eq k0)
    have h1 := congrArg (fun f => (f p).2.2.1) (hφ3_eq k1)
    have heq := h0.trans h1.symm
    dsimp [modData] at heq; rw [dif_pos hp, dif_pos hp] at heq; exact heq
  have hredZ_eq : ∀ p ∈ T_fin, ((redPart (Z1 m0) p.1 : ℕ) : ZMod (9 * p.1)) =
      ((redPart (Z1 m1) p.1 : ℕ) : ZMod (9 * p.1)) := by
    intro p hp
    have h0 := congrArg (fun f => (f p).2.2.2) (hφ3_eq k0)
    have h1 := congrArg (fun f => (f p).2.2.2) (hφ3_eq k1)
    have heq := h0.trans h1.symm
    dsimp [modData] at heq; rw [dif_pos hp, dif_pos hp] at heq; exact heq
  exact sunit3_pair_contra hS1_prime h3_mem_S1 hA_ne hC_ne
    (hX0_su (m0 + K_start)).1 (hZ0_su (m0 + K_start)).1
    (hX0_su (m1 + K_start)).1 (hZ0_su (m1 + K_start)).1
    (heq_cube0 (m0 + K_start)) (heq_cube0 (m1 + K_start))
    (hH1_ge2 m0) (hH1_ge2 m1) hH1_huge hCbig_log
    (hBY_pos m0) (hCZ_pos m0) (hBY_pos m1) (hCZ_pos m1)
    ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _), le_trans (le_max_right _ _) (le_max_right _ _)⟩
    ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _), le_trans (le_max_right _ _) (le_max_right _ _)⟩
    (fun v => (hlam_star_mem v trivial).1) hsum_star rfl
    hvX_eq hvZ_eq hredX_eq hredZ_eq
    (fun p hp => by
      have hvC0 := (hv_le_g0 (φ3 k0 + K_e) (by omega) p hp).2.2
      have hvC1 := (hv_le_g0 (φ3 k1 + K_e) (by omega) p hp).2.2
      exact ⟨by rw [hvC0]; exact Nat.add_sub_of_le (hg_fac_le_BY m0 p),
             by rw [hvC1]; exact Nat.add_sub_of_le (hg_fac_le_BY m1 p),
             hK_e (φ3 k0 + K_e) (by omega) p hp⟩)
    (fun p _ => by
      have hc0 := (abs_lt.1 (hK_cl k0 hk0_cl (some p))).1
      have hc1 := (abs_lt.1 (hK_cl k1 hk1_cl (some p))).1
      dsimp [lam, δ, s_card] at hc0 hc1
      exact ⟨le_of_lt ((lt_div_iff₀ (hlogH_pos m0)).1 (by linarith)),
             le_of_lt ((lt_div_iff₀ (hlogH_pos m1)).1 (by linarith))⟩)
    (fun hinf_pos => by
      obtain ⟨hz0, hC0⟩ := hK_z k0 hk0_z hinf_pos
      obtain ⟨hz1, hC1⟩ := hK_z k1 hk1_z hinf_pos
      have hc0 := (abs_lt.1 (hK_cl k0 hk0_cl none)).1
      have hc1 := (abs_lt.1 (hK_cl k1 hk1_cl none)).1
      dsimp [lam, δ, s_card] at hc0 hc1
      refine ⟨?_, ?_, hC0, hC1,
             le_of_lt ((lt_div_iff₀ (hlogH_pos m0)).1 (by linarith)),
             le_of_lt ((lt_div_iff₀ (hlogH_pos m1)).1 (by linarith))⟩
      · dsimp [m0]; push_cast; exact hz0
      · dsimp [m1]; push_cast; exact hz1)
end Part2_SUnit3
def smoothPrimes (K0 : ℕ) : Finset ℕ :=
  (Finset.Icc 2 K0).filter Nat.Prime
lemma smoothPrimes_prime (K0 : ℕ) : ∀ p ∈ smoothPrimes K0, p.Prime := fun _ hp =>
  (Finset.mem_filter.1 hp).2
def IsSm (K0 m : ℕ) : Prop :=
  IsSUnit (smoothPrimes K0) m
lemma isSmooth_of_lpf_le {K0 s : ℕ} (hs : 2 ≤ s) (hlpf : lpf s ≤ K0) : IsSm K0 s := by
  refine ⟨by omega, fun p hp hd => ?_⟩
  have hle : p ≤ lpf s := le_lpf_of_prime_dvd hs hp hd
  exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hp.two_le, le_trans hle hlpf⟩, hp⟩
lemma isSmooth_dvd {K0 m d : ℕ} (hm : IsSm K0 m) (hd : d ∣ m) (hdpos : 0 < d) :
    IsSm K0 d :=
  ⟨hdpos, fun p hp hpd => hm.2 p hp (dvd_trans hpd hd)⟩
lemma isSmooth_reduceSum_of_lpf_le {K0 s : ℕ} (hs : 2 ≤ s) (hlpf : lpf s ≤ K0) :
    IsSm K0 (reduceSum s) :=
  isSmooth_dvd (isSmooth_of_lpf_le hs hlpf) (reduceSum_dvd s) (by have := two_le_reduceSum hs; omega)
lemma coprime_validMod6 {X Y : ℕ} (hcop : Nat.Coprime X Y) :
    ¬ (X % 6 % 2 = 0 ∧ Y % 6 % 2 = 0) ∧ ¬ (X % 6 % 3 = 0 ∧ Y % 6 % 3 = 0) := by
  constructor
  · rintro ⟨h1, h2⟩
    have d2X : 2 ∣ X := by omega
    have d2Y : 2 ∣ Y := by omega
    have := Nat.dvd_gcd d2X d2Y
    rw [hcop.gcd_eq_one] at this
    omega
  · rintro ⟨h1, h2⟩
    have d3X : 3 ∣ X := by omega
    have d3Y : 3 ∣ Y := by omega
    have := Nat.dvd_gcd d3X d3Y
    rw [hcop.gcd_eq_one] at this
    omega
inductive SSt : Type
  | U2 | U1_x | U1_y0 | U1_y1 | U1_y2 | U0_0 | U0_p1 | U0_p2
  deriving DecidableEq
def SSt.all : List SSt :=
  [.U2, .U1_x, .U1_y0, .U1_y1, .U1_y2, .U0_0, .U0_p1, .U0_p2]
lemma SSt.mem_all (sb : SSt) : sb ∈ SSt.all := by
  cases sb <;> decide
inductive SKind : Type
  | pr | p2 | p3_odd | p3_ev | pq | Ib
  deriving DecidableEq
def validMod6 (i j : ℕ) : Bool :=
  i < 6 && j < 6 && !(i % 2 == 0 && j % 2 == 0) && !(i % 3 == 0 && j % 3 == 0)
def negMod6 (x : ℕ) : ℕ :=
  (6 - x % 6) % 6
def smMod6Choices (sm : ℕ) : List ℕ :=
  let ns := negMod6 sm
  if sm == ns then [sm] else [sm, ns]
def prMap : SSt → Option SSt
  | .U2 => some .U2
  | .U1_x => some .U1_y0
  | .U1_y0 => some .U1_y1
  | .U1_y1 => some .U1_y2
  | .U1_y2 => none
  | .U0_0 => some .U0_p1
  | .U0_p1 => some .U0_p2
  | .U0_p2 => none
def ibMap : SSt → SSt
  | .U2 => .U2
  | .U1_x => .U1_y0
  | .U1_y0 => .U2
  | .U1_y1 => .U2
  | .U1_y2 => .U2
  | .U0_0 => .U1_y0
  | .U0_p1 => .U2
  | .U0_p2 => .U2
def smMap : SSt → Option SSt
  | .U2 => some .U1_x
  | .U1_x => some .U0_0
  | .U1_y0 => some .U0_0
  | .U1_y1 => some .U0_0
  | .U1_y2 => some .U0_0
  | .U0_0 => none
  | .U0_p1 => none
  | .U0_p2 => none
structure ASt where
  i : ℕ
  j : ℕ
  sb : SSt
  deriving DecidableEq
def allMod6Pairs : List (ℕ × ℕ) :=
  (List.range 6).flatMap fun i =>
    (List.range 6).filterMap fun j =>
      if validMod6 i j then some (i, j) else none
def allAutoStates : List ASt :=
  allMod6Pairs.flatMap fun p =>
    SSt.all.map fun sb => ⟨p.1, p.2, sb⟩
lemma mem_allMod6Pairs_iff (i j : ℕ) : (i, j) ∈ allMod6Pairs ↔ validMod6 i j = true := by
  simp only [allMod6Pairs, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    by_cases hv : validMod6 a b = true
    · rw [if_pos hv] at h; cases h; exact hv
    · rw [if_neg hv] at h; cases h
  · intro hv
    have hi : i < 6 := by
      unfold validMod6 at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      exact hv.1.1.1
    have hj : j < 6 := by
      unfold validMod6 at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      exact hv.1.1.2
    exact ⟨i, hi, j, hj, by simp [hv]⟩
lemma mem_allAutoStates_iff (st : ASt) :
    st ∈ allAutoStates ↔ validMod6 st.i st.j = true := by
  simp only [allAutoStates, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, hp, sb, _, h⟩
    rw [mem_allMod6Pairs_iff] at hp
    cases h; exact hp
  · intro hv
    exact ⟨(st.i, st.j), (mem_allMod6Pairs_iff _ _).2 hv, st.sb, SSt.mem_all st.sb, by cases st; rfl⟩
def nonIbEdges (st : ASt) : List (ASt × SKind) :=
  let sm := (st.i + st.j) % 6
  let prList : List (ASt × SKind) :=
    if (sm == 1 || sm == 5) && validMod6 st.j sm then
      match prMap st.sb with
      | some nsb => [(⟨st.j, sm, nsb⟩, .pr)]
      | none => []
    else []
  let smList : List (ASt × SKind) :=
    match smMap st.sb with
    | none => []
    | some nsb =>
      let p2List : List (ASt × SKind) :=
        if sm == 2 || sm == 4 then
          let zm := if sm == 2 then 4 else 2
          if validMod6 st.j zm then [(⟨st.j, zm, nsb⟩, .p2)] else []
        else []
      let p3List : List (ASt × SKind) :=
        if sm == 3 then
          if validMod6 st.j 3 then [(⟨st.j, 3, nsb⟩, .p3_odd)] else []
        else if sm == 0 then
          ([0, 2, 4].filter (validMod6 st.j)).map (fun zm => (⟨st.j, zm, nsb⟩, .p3_ev))
        else []
      let pqList : List (ASt × SKind) :=
        ((smMod6Choices sm).filter (validMod6 st.j)).map (fun zm => (⟨st.j, zm, nsb⟩, .pq))
      p2List ++ p3List ++ pqList
  prList ++ smList
def ibEdges (st : ASt) : List ASt :=
  let sm := (st.i + st.j) % 6
  ((smMod6Choices sm).filter (validMod6 st.j)).map (fun zm => ⟨st.j, zm, ibMap st.sb⟩)
def stateLevel : SSt → ℕ
  | .U2 => 2
  | .U1_x | .U1_y0 | .U1_y1 | .U1_y2 => 1
  | .U0_0 | .U0_p1 | .U0_p2 => 0
def prCap (i j : ℕ) : ℕ :=
  if (i + j) % 6 == 1 || (i + j) % 6 == 5 then
    if (i + 2 * j) % 6 == 1 || (i + 2 * j) % 6 == 5 then 2 else 1
  else 0
def dagRank (st : ASt) : ℕ :=
  3 * stateLevel st.sb + prCap st.i st.j
lemma dagRank_le_eight (st : ASt) : dagRank st ≤ 8 := by
  unfold dagRank prCap stateLevel
  cases st.sb <;> dsimp only <;> split_ifs <;> omega
lemma dag_nonIb_check :
    allAutoStates.all (fun st =>
      (nonIbEdges st).all (fun e => decide (dagRank e.1 < dagRank st) && validMod6 e.1.i e.1.j)) = true := by
  decide
lemma dag_ib_valid_check :
    allAutoStates.all (fun st => (ibEdges st).all (fun st' => validMod6 st'.i st'.j)) = true := by
  decide
lemma dagRank_lt_of_mem_nonIb {st : ASt} (hv : validMod6 st.i st.j = true)
    {e : ASt × SKind} (he : e ∈ nonIbEdges st) :
    dagRank e.1 < dagRank st ∧ validMod6 e.1.i e.1.j = true := by
  have h1 := List.all_eq_true.1 dag_nonIb_check st ((mem_allAutoStates_iff st).2 hv)
  have h2 := List.all_eq_true.1 h1 e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  exact h2
lemma pow_two_of_lpf_eq_two {s : ℕ} (hs : 2 ≤ s) (hnp : ¬ s.Prime) (hlpf : lpf s = 2) :
    ∃ m : ℕ, 2 ≤ m ∧ s = 2 ^ m := by
  have hall : ∀ n, 1 ≤ n → (∀ p, p.Prime → p ∣ n → p = 2) → ∃ m, n = 2 ^ m := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn hp2
      by_cases h1 : n = 1
      · exact ⟨0, h1⟩
      · have hminp : n.minFac.Prime := Nat.minFac_prime h1
        have hmind : n.minFac ∣ n := Nat.minFac_dvd n
        have hmeq : n.minFac = 2 := hp2 n.minFac hminp hmind
        have h2d : 2 ∣ n := hmeq ▸ hmind
        obtain ⟨k, rfl⟩ := h2d
        have hk1 : 1 ≤ k := by omega
        obtain ⟨m, rfl⟩ := ih k (by omega) hk1 (fun p hp hd => hp2 p hp (dvd_mul_of_dvd_right hd 2))
        exact ⟨m + 1, by ring⟩
  obtain ⟨m, hm⟩ := hall s (by omega) (fun p hp hd => by
    have hle := le_lpf_of_prime_dvd hs hp hd
    have h2 := hp.two_le
    omega)
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl
    · simp at hm; omega
    · simp at hm; exact hnp (hm ▸ Nat.prime_two)
  exact ⟨m, hm2, hm⟩
lemma pow_three_of_lpf_eq_three_odd {s : ℕ} (hs : 2 ≤ s) (hnp : ¬ s.Prime)
    (hlpf : lpf s = 3) (hodd : s % 6 = 3) :
    ∃ b : ℕ, 2 ≤ b ∧ s = 3 ^ b := by
  have hall : ∀ n, 1 ≤ n → (∀ p, p.Prime → p ∣ n → p = 3) → ∃ b, n = 3 ^ b := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn hp3
      by_cases h1 : n = 1
      · exact ⟨0, h1⟩
      · have hminp : n.minFac.Prime := Nat.minFac_prime h1
        have hmind : n.minFac ∣ n := Nat.minFac_dvd n
        have hmeq : n.minFac = 3 := hp3 n.minFac hminp hmind
        have h3d : 3 ∣ n := hmeq ▸ hmind
        obtain ⟨k, rfl⟩ := h3d
        have hk1 : 1 ≤ k := by omega
        obtain ⟨b, rfl⟩ := ih k (by omega) hk1 (fun p hp hd => hp3 p hp (dvd_mul_of_dvd_right hd 3))
        exact ⟨b + 1, by ring⟩
  obtain ⟨b, hb⟩ := hall s (by omega) (fun p hp hd => by
    have hle := le_lpf_of_prime_dvd hs hp hd
    have h2 := hp.two_le
    have hne2 : p ≠ 2 := by
      intro hp2; subst hp2; omega
    omega)
  have hb2 : 2 ≤ b := by
    by_contra hlt
    have : b = 0 ∨ b = 1 := by omega
    rcases this with rfl | rfl
    · simp at hb; omega
    · simp at hb; exact hnp (hb ▸ Nat.prime_three)
  exact ⟨b, hb2, hb⟩
lemma pow_two_mod_six (m : ℕ) (hm : 1 ≤ m) :
    (2 ^ m % 6 = 2 ∧ 2 ^ (m + 1) % 6 = 4) ∨ (2 ^ m % 6 = 4 ∧ 2 ^ (m + 1) % 6 = 2) := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => left; decide
    | succ r =>
      rcases ih (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right
        refine ⟨h2, ?_⟩
        have : 2 ^ (r + 1 + 1 + 1) = 2 * 2 ^ (r + 1 + 1) := by ring
        omega
      · left
        refine ⟨h2, ?_⟩
        have : 2 ^ (r + 1 + 1 + 1) = 2 * 2 ^ (r + 1 + 1) := by ring
        omega
lemma pow_three_mod_six (b : ℕ) (hb : 1 ≤ b) : 3 ^ b % 6 = 3 := by
  induction b with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ r =>
      have h := ih (by omega)
      have : 3 ^ (r + 1 + 1) = 3 * 3 ^ (r + 1) := by ring
      omega
lemma prime_ge_five_mod_six {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := fun h => by
    have := (Nat.Prime.dvd_iff_eq hp (by decide : 2 ≠ 1)).1 h
    omega
  have h3 : ¬ 3 ∣ p := fun h => by
    have := (Nat.Prime.dvd_iff_eq hp (by decide : 3 ≠ 1)).1 h
    omega
  omega
lemma div_prime_ge_five_mod_six {s q Z : ℕ} (hq : q.Prime) (h5 : 5 ≤ q) (hmul : Z * q = s) :
    Z % 6 ∈ smMod6Choices (s % 6) := by
  have hqmod := prime_ge_five_mod_six hq h5
  have hmod : (Z % 6 * (q % 6)) % 6 = s % 6 := by
    rw [← Nat.mul_mod, hmul]
  unfold smMod6Choices negMod6
  dsimp only
  rcases hqmod with h1 | h5'
  · rw [h1] at hmod
    have hz : Z % 6 = s % 6 := by omega
    split_ifs <;> simp [hz]
  · rw [h5'] at hmod
    have hz : Z % 6 = (6 - s % 6) % 6 := by omega
    split_ifs with heq
    · simp only [beq_iff_eq] at heq
      simp only [hz, List.mem_singleton]
      omega
    · simp [hz]
noncomputable def classifyStep (K0 X Y : ℕ) : SKind :=
  let s := X + Y
  if s.Prime then .pr
  else if K0 < lpf s then .Ib
  else if lpf s = 2 then .p2
  else if lpf s = 3 then (if s % 6 = 3 then .p3_odd else .p3_ev)
  else .pq
def U0Base (K0 X Y : ℕ) : Prop :=
  ∃ (D a : ℕ) (b : ℤ) (v₁ w₂ : ℕ),
    1 ≤ D ∧ D ≤ 3 ∧ a ≤ 2 * K0 ∧ (b = 1 ∨ b = -1) ∧
    IsSm K0 v₁ ∧ IsSm K0 w₂ ∧
    (D : ℤ) * (X : ℤ) = (a : ℤ) * (w₂ : ℤ) + b * (v₁ : ℤ) ∧
    Y = w₂
def StInv (K0 X Y : ℕ) : SSt → Prop
  | .U2 => True
  | .U1_x => IsSm K0 Y
  | .U1_y0 => IsSm K0 X
  | .U1_y1 => (∃ v, IsSm K0 v ∧ X + v = Y) ∧ Y % 2 = 1
  | .U1_y2 => (∃ v, IsSm K0 v ∧ Y + v = 2 * X) ∧ X % 2 = 1 ∧ Y % 2 = 1
  | .U0_0 => U0Base K0 X Y
  | .U0_p1 => (∃ X₀, X₀ + X = Y ∧ U0Base K0 X₀ X) ∧ Y % 2 = 1
  | .U0_p2 => (∃ X₀ Y₀, X₀ + Y₀ = X ∧ Y₀ + X = Y ∧ U0Base K0 X₀ Y₀) ∧ X % 2 = 1 ∧ Y % 2 = 1
private abbrev NoU0Sm (a b K0 N1 : ℕ) : Prop :=
  ∀ n ≥ N1, ¬ (IsSm K0 (sumAt a b n) ∧
    (StInv K0 (term a b n) (term a b (n + 1)) .U0_0 ∨
     StInv K0 (term a b n) (term a b (n + 1)) .U0_p1 ∨
     StInv K0 (term a b n) (term a b (n + 1)) .U0_p2))

lemma u0Base_gcd_le {X Y D a : ℕ} {b : ℤ} {v₁ w₂ : ℕ}
    (hcop : Nat.Coprime X Y) (hD1 : 1 ≤ D) (hD3 : D ≤ 3) (hb : b = 1 ∨ b = -1)
    (heq : (D : ℤ) * (X : ℤ) = (a : ℤ) * (w₂ : ℤ) + b * (v₁ : ℤ)) (hY : Y = w₂) (v₃ : ℕ) :
    Nat.gcd w₂ (Nat.gcd v₁ v₃) ≤ 3 := by
  set g := Nat.gcd w₂ (Nat.gcd v₁ v₃)
  have hgw : g ∣ w₂ := Nat.gcd_dvd_left _ _
  have hgv : g ∣ v₁ := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hgY : g ∣ Y := hY ▸ hgw
  have hgbv : (g : ℤ) ∣ b * (v₁ : ℤ) := dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.2 hgv) b
  have hgaw : (g : ℤ) ∣ (a : ℤ) * (w₂ : ℤ) := dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.2 hgw) _
  have hgDX_int : (g : ℤ) ∣ (D : ℤ) * (X : ℤ) := heq ▸ dvd_add hgaw hgbv
  have hgDX : g ∣ D * X := by exact_mod_cast hgDX_int
  have hgD : g ∣ D := by
    have hcop_gX : Nat.Coprime g X := hcop.symm.coprime_dvd_left hgY
    exact hcop_gX.dvd_of_dvd_mul_right hgDX
  exact le_trans (Nat.le_of_dvd (by omega) hgD) hD3
lemma u0_sm_finite_single (K0 D : ℕ) (c_w c_v : ℤ) (hcw : c_w ≠ 0) (hcv : c_v ≠ 0)
    (hD : 1 ≤ D) (f : ℕ × ℕ × ℕ → ℕ × ℕ) :
    (f '' { t : ℕ × ℕ × ℕ | IsSUnit (smoothPrimes K0) t.1 ∧ IsSUnit (smoothPrimes K0) t.2.1 ∧
      IsSUnit (smoothPrimes K0) t.2.2 ∧
      c_w * (t.1 : ℤ) + c_v * (t.2.1 : ℤ) = (D : ℤ) * (t.2.2 : ℤ) ∧
      Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) ≤ 3 }).Finite :=
  (sunit3_finite (smoothPrimes K0) (smoothPrimes_prime K0) c_w c_v (D : ℤ) hcw hcv
    (by exact_mod_cast (show D ≠ 0 by omega)) 3 (by decide)).image f
lemma u0_sm_pairs_finite (K0 : ℕ) :
    { p : ℕ × ℕ | Nat.Coprime p.1 p.2 ∧ IsSm K0 (p.1 + p.2) ∧
      (StInv K0 p.1 p.2 .U0_0 ∨ StInv K0 p.1 p.2 .U0_p1 ∨ StInv K0 p.1 p.2 .U0_p2) }.Finite := by
  let params : Finset (ℕ × ℕ × Bool × Fin 3) :=
    (Finset.Icc 1 3) ×ˢ ((Finset.Icc 0 (2 * K0)) ×ˢ (Finset.univ ×ˢ Finset.univ))
  let mkSet : (ℕ × ℕ × Bool × Fin 3) → Set (ℕ × ℕ) := fun ⟨D, a, bpos, mode⟩ =>
    let b : ℤ := if bpos then 1 else -1
    match mode with
    | ⟨0, _⟩ =>
      let f : ℕ × ℕ × ℕ → ℕ × ℕ := fun t => (((a : ℤ) * t.1 + b * t.2.1).toNat / D, t.1)
      f '' { t : ℕ × ℕ × ℕ | IsSUnit (smoothPrimes K0) t.1 ∧ IsSUnit (smoothPrimes K0) t.2.1 ∧
        IsSUnit (smoothPrimes K0) t.2.2 ∧
        ((a + D : ℕ) : ℤ) * t.1 + b * t.2.1 = (D : ℤ) * t.2.2 ∧
        Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) ≤ 3 }
    | ⟨1, _⟩ =>
      let f : ℕ × ℕ × ℕ → ℕ × ℕ := fun t => (t.1, (((a + D : ℕ) : ℤ) * t.1 + b * t.2.1).toNat / D)
      f '' { t : ℕ × ℕ × ℕ | IsSUnit (smoothPrimes K0) t.1 ∧ IsSUnit (smoothPrimes K0) t.2.1 ∧
        IsSUnit (smoothPrimes K0) t.2.2 ∧
        ((a + 2 * D : ℕ) : ℤ) * t.1 + b * t.2.1 = (D : ℤ) * t.2.2 ∧
        Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) ≤ 3 }
    | ⟨2, _⟩ =>
      let f : ℕ × ℕ × ℕ → ℕ × ℕ := fun t =>
        ((((a + D : ℕ) : ℤ) * t.1 + b * t.2.1).toNat / D,
         (((a + 2 * D : ℕ) : ℤ) * t.1 + b * t.2.1).toNat / D)
      f '' { t : ℕ × ℕ × ℕ | IsSUnit (smoothPrimes K0) t.1 ∧ IsSUnit (smoothPrimes K0) t.2.1 ∧
        IsSUnit (smoothPrimes K0) t.2.2 ∧
        ((2 * a + 3 * D : ℕ) : ℤ) * t.1 + (2 * b) * t.2.1 = (D : ℤ) * t.2.2 ∧
        Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) ≤ 3 }
  have hunion_fin : (⋃ q ∈ (params : Set _), mkSet q).Finite := by
    refine params.finite_toSet.biUnion fun ⟨D, a, bpos, mode⟩ hq => ?_
    have hD : 1 ≤ D := (Finset.mem_Icc.1 (Finset.mem_product.1 hq).1).1
    have hb_ne : (if bpos then (1 : ℤ) else -1) ≠ 0 := by cases bpos <;> decide
    match mode with
    | ⟨0, _⟩ =>
      exact u0_sm_finite_single K0 D ((a + D : ℕ) : ℤ) _ (by exact_mod_cast (show a + D ≠ 0 by omega)) hb_ne hD _
    | ⟨1, _⟩ =>
      exact u0_sm_finite_single K0 D ((a + 2 * D : ℕ) : ℤ) _ (by exact_mod_cast (show a + 2 * D ≠ 0 by omega)) hb_ne hD _
    | ⟨2, _⟩ =>
      exact u0_sm_finite_single K0 D ((2 * a + 3 * D : ℕ) : ℤ) _ (by exact_mod_cast (show 2 * a + 3 * D ≠ 0 by omega)) (mul_ne_zero (by decide) hb_ne) hD _
  refine hunion_fin.subset ?_
  rintro ⟨X, Y⟩ ⟨hcop, hsm_sum, hinv⟩
  dsimp only at hcop hsm_sum hinv
  rw [Set.mem_iUnion₂]
  rcases hinv with h0 | ⟨⟨X₀, hX0Y, hbase⟩, _⟩ | ⟨⟨X₀, Y₀, hX0Y0, hY0X, hbase⟩, _⟩
  · rcases h0 with ⟨D, a, b, v₁, w₂, hD1, hD3, ha, hb, hv₁, hw₂, heq, hY⟩
    let bpos : Bool := decide (b = 1)
    have hb_eq : (if bpos then (1 : ℤ) else -1) = b := by
      rcases hb with rfl | rfl <;> simp [bpos]
    refine ⟨⟨D, a, bpos, ⟨0, by decide⟩⟩, ?_, ?_⟩
    · simp [params, hD1, hD3, ha]
    · refine ⟨(w₂, v₁, X + Y), ⟨hw₂, hv₁, hsm_sum, ?_, u0Base_gcd_le hcop hD1 hD3 hb heq hY (X + Y)⟩, ?_⟩
      · rw [hb_eq]; push_cast; rw [hY] at *; linarith
      · dsimp; rw [hb_eq, ← heq]; ext
        · dsimp
          have hnn : (0 : ℤ) ≤ (D : ℤ) * (X : ℤ) := by positivity
          have : ((D : ℤ) * (X : ℤ)).toNat = D * X := by
            have hcast : ((D * X : ℕ) : ℤ) = (D : ℤ) * (X : ℤ) := by push_cast; rfl
            rw [← hcast, Int.toNat_natCast]
          rw [this, Nat.mul_div_right X (by omega)]
        · exact hY.symm
  · rcases hbase with ⟨D, a, b, v₁, w₂, hD1, hD3, ha, hb, hv₁, hw₂, heq, hX⟩
    have hcop0 : Nat.Coprime X₀ X := by
      have : Nat.Coprime X (X₀ + X) := hX0Y ▸ hcop
      exact (Nat.coprime_add_self_right.1 this).symm
    let bpos : Bool := decide (b = 1)
    have hb_eq : (if bpos then (1 : ℤ) else -1) = b := by
      rcases hb with rfl | rfl <;> simp [bpos]
    refine ⟨⟨D, a, bpos, ⟨1, by decide⟩⟩, ?_, ?_⟩
    · simp [params, hD1, hD3, ha]
    · have hDY : (D : ℤ) * (Y : ℤ) = ((a + D : ℕ) : ℤ) * (w₂ : ℤ) + b * (v₁ : ℤ) := by
        have hYeq : (Y : ℤ) = (X₀ : ℤ) + (X : ℤ) := by exact_mod_cast hX0Y.symm
        rw [hYeq, mul_add, heq, hX]; push_cast; ring
      refine ⟨(w₂, v₁, X + Y), ⟨hw₂, hv₁, hsm_sum, ?_, u0Base_gcd_le hcop0 hD1 hD3 hb heq hX (X + Y)⟩, ?_⟩
      · dsimp only; rw [hb_eq]; push_cast at hDY ⊢; rw [mul_add, hDY, hX]; ring
      · dsimp; push_cast at hDY ⊢; rw [hb_eq, ← hDY]; ext
        · exact hX.symm
        · dsimp
          have : ((D : ℤ) * (Y : ℤ)).toNat = D * Y := by
            have hcast : ((D * Y : ℕ) : ℤ) = (D : ℤ) * (Y : ℤ) := by push_cast; rfl
            rw [← hcast, Int.toNat_natCast]
          rw [this, Nat.mul_div_right Y (by omega)]
  · rcases hbase with ⟨D, a, b, v₁, w₂, hD1, hD3, ha, hb, hv₁, hw₂, heq, hY0⟩
    have hcop0 : Nat.Coprime X₀ Y₀ := by
      have h1 : Nat.Coprime X (Y₀ + X) := hY0X ▸ hcop
      have h2 : Nat.Coprime X Y₀ := Nat.coprime_add_self_right.1 h1
      have h3 : Nat.Coprime (X₀ + Y₀) Y₀ := hX0Y0 ▸ h2
      exact Nat.coprime_add_self_left.1 h3
    let bpos : Bool := decide (b = 1)
    have hb_eq : (if bpos then (1 : ℤ) else -1) = b := by
      rcases hb with rfl | rfl <;> simp [bpos]
    refine ⟨⟨D, a, bpos, ⟨2, by decide⟩⟩, ?_, ?_⟩
    · simp [params, hD1, hD3, ha]
    · have hDX : (D : ℤ) * (X : ℤ) = ((a + D : ℕ) : ℤ) * (w₂ : ℤ) + b * (v₁ : ℤ) := by
        have hXeq : (X : ℤ) = (X₀ : ℤ) + (Y₀ : ℤ) := by exact_mod_cast hX0Y0.symm
        rw [hXeq, mul_add, heq, hY0]; push_cast; ring
      have hDY : (D : ℤ) * (Y : ℤ) = ((a + 2 * D : ℕ) : ℤ) * (w₂ : ℤ) + b * (v₁ : ℤ) := by
        have hYeq : (Y : ℤ) = (Y₀ : ℤ) + (X : ℤ) := by exact_mod_cast hY0X.symm
        rw [hYeq, mul_add, hDX, hY0]; push_cast; ring
      refine ⟨(w₂, v₁, X + Y), ⟨hw₂, hv₁, hsm_sum, ?_, u0Base_gcd_le hcop0 hD1 hD3 hb heq hY0 (X + Y)⟩, ?_⟩
      · dsimp only; rw [hb_eq]; push_cast at hDX hDY ⊢; rw [mul_add, hDX, hDY]; ring
      · dsimp; push_cast at hDX hDY ⊢; rw [hb_eq, ← hDX, ← hDY]; ext
        · dsimp
          have : ((D : ℤ) * (X : ℤ)).toNat = D * X := by
            have hcast : ((D * X : ℕ) : ℤ) = (D : ℤ) * (X : ℤ) := by push_cast; rfl
            rw [← hcast, Int.toNat_natCast]
          rw [this, Nat.mul_div_right X (by omega)]
        · dsimp
          have : ((D : ℤ) * (Y : ℤ)).toNat = D * Y := by
            have hcast : ((D * Y : ℕ) : ℤ) = (D : ℤ) * (Y : ℤ) := by push_cast; rfl
            rw [← hcast, Int.toNat_natCast]
          rw [this, Nat.mul_div_right Y (by omega)]
lemma exists_N1_no_u0_sm {a b : ℕ} (orb : EscOrb a b) (K0 : ℕ) :
    ∃ N₁ ≥ orb.N₀, ∀ n ≥ N₁,
      ¬ (IsSm K0 (sumAt a b n) ∧
        (StInv K0 (term a b n) (term a b (n + 1)) .U0_0 ∨
         StInv K0 (term a b n) (term a b (n + 1)) .U0_p1 ∨
         StInv K0 (term a b n) (term a b (n + 1)) .U0_p2)) := by
  have hfin := u0_sm_pairs_finite K0
  have hbdd : ((fun p : ℕ × ℕ => max p.1 p.2) '' { p : ℕ × ℕ | Nat.Coprime p.1 p.2 ∧ IsSm K0 (p.1 + p.2) ∧
      (StInv K0 p.1 p.2 .U0_0 ∨ StInv K0 p.1 p.2 .U0_p1 ∨ StInv K0 p.1 p.2 .U0_p2) }).Finite :=
    hfin.image _
  obtain ⟨B, hB⟩ := hbdd.bddAbove
  obtain ⟨N₁, hN1, hgt⟩ := orb.unbounded B
  refine ⟨N₁, hN1, fun n hn ⟨hsm, hinv⟩ => ?_⟩
  have hcop := orb.coprime n (le_trans hN1 hn)
  have hmem : max (term a b n) (term a b (n + 1)) ∈
      (fun p : ℕ × ℕ => max p.1 p.2) '' { p : ℕ × ℕ | Nat.Coprime p.1 p.2 ∧ IsSm K0 (p.1 + p.2) ∧
        (StInv K0 p.1 p.2 .U0_0 ∨ StInv K0 p.1 p.2 .U0_p1 ∨ StInv K0 p.1 p.2 .U0_p2) } :=
    ⟨(term a b n, term a b (n + 1)), ⟨hcop, hsm, hinv⟩, rfl⟩
  have hle : max (term a b n) (term a b (n + 1)) ≤ B := hB hmem
  have hlt := hgt n hn
  omega
noncomputable def stepSub (K0 X Y : ℕ) (sb : SSt) : SSt :=
  match classifyStep K0 X Y with
  | .Ib => ibMap sb
  | .pr => (prMap sb).getD .U2
  | .p2 | .p3_odd | .p3_ev | .pq => (smMap sb).getD .U2
lemma validMod6_of_coprime {X Y : ℕ} (hcop : Nat.Coprime X Y) :
    validMod6 (X % 6) (Y % 6) = true := by
  have ⟨h2, h3⟩ := coprime_validMod6 hcop
  unfold validMod6
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq, beq_eq_false_iff_ne]
  refine ⟨⟨⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩, ?_⟩, ?_⟩
  · by_contra h; push Not at h; exact h2 h
  · by_contra h; push Not at h; exact h3 h
lemma stateInv_sm_step {K0 X Y : ℕ} {sb : SSt}
    (hlpf_le : lpf (X + Y) ≤ K0) (hmul : reduceSum (X + Y) * lpf (X + Y) = X + Y)
    (hsm_Z : IsSm K0 (reduceSum (X + Y))) (hinv : StInv K0 X Y sb)
    (hnot_u0 : sb ≠ .U0_0 ∧ sb ≠ .U0_p1 ∧ sb ≠ .U0_p2) :
    StInv K0 Y (reduceSum (X + Y)) ((smMap sb).getD .U2) := by
  have hmulZ : (lpf (X + Y) : ℤ) * (reduceSum (X + Y) : ℤ) = (X : ℤ) + (Y : ℤ) := by
    rw [mul_comm]; exact_mod_cast hmul
  cases sb with
  | U2 => exact hsm_Z
  | U1_x => exact ⟨1, 0, 1, Y, reduceSum (X + Y), by omega, by omega, by omega, Or.inl rfl, hinv, hsm_Z, by ring, rfl⟩
  | U1_y0 =>
    exact ⟨1, lpf (X + Y), -1, X, reduceSum (X + Y), by omega, by omega, by omega, Or.inr rfl, hinv, hsm_Z,
      by push_cast; linarith, rfl⟩
  | U1_y1 =>
    obtain ⟨⟨v, hv, hxv⟩, _⟩ := hinv
    have hxvZ : (X : ℤ) + (v : ℤ) = (Y : ℤ) := by exact_mod_cast hxv
    exact ⟨2, lpf (X + Y), 1, v, reduceSum (X + Y), by omega, by omega, by omega, Or.inl rfl, hv, hsm_Z,
      by push_cast; linarith, rfl⟩
  | U1_y2 =>
    obtain ⟨⟨v, hv, hyv⟩, _⟩ := hinv
    have hyvZ : (Y : ℤ) + (v : ℤ) = 2 * (X : ℤ) := by exact_mod_cast hyv
    exact ⟨3, 2 * lpf (X + Y), -1, v, reduceSum (X + Y), by omega, by omega, by omega, Or.inr rfl, hv, hsm_Z,
      by push_cast; linarith, rfl⟩
  | U0_0 => exact absurd rfl hnot_u0.1
  | U0_p1 => exact absurd rfl hnot_u0.2.1
  | U0_p2 => exact absurd rfl hnot_u0.2.2
lemma stateInv_step {K0 X Y : ℕ} (hK0 : 5 ≤ K0) (hX : 2 ≤ X) (hY : 2 ≤ Y)
    (hcop : Nat.Coprime X Y) (hcop' : Nat.Coprime Y (reduceSum (X + Y)))
    {sb : SSt} (hinv : StInv K0 X Y sb)
    (hno_u0_sm : ¬ (IsSm K0 (X + Y) ∧
      (StInv K0 X Y .U0_0 ∨ StInv K0 X Y .U0_p1 ∨ StInv K0 X Y .U0_p2))) :
    let k := classifyStep K0 X Y
    let Z := reduceSum (X + Y)
    let sb' := stepSub K0 X Y sb
    StInv K0 Y Z sb' ∧
    (k = .Ib → (⟨Y % 6, Z % 6, sb'⟩ : ASt) ∈ ibEdges ⟨X % 6, Y % 6, sb⟩) ∧
    (k ≠ .Ib → ((⟨Y % 6, Z % 6, sb'⟩ : ASt), k) ∈ nonIbEdges ⟨X % 6, Y % 6, sb⟩) := by
  have hs4 : 4 ≤ X + Y := by omega
  have hs2 : 2 ≤ X + Y := by omega
  have hv' : validMod6 (Y % 6) (reduceSum (X + Y) % 6) = true := validMod6_of_coprime hcop'
  dsimp only [stepSub, classifyStep]
  split_ifs with hpr hIb hp2 hp3 hp3o
  ·
    have hZ : reduceSum (X + Y) = X + Y := reduceSum_prime_eq hpr
    have hs5 : 5 ≤ X + Y := by
      have hne4 : X + Y ≠ 4 := fun h => by rw [h] at hpr; exact absurd hpr (by decide)
      omega
    have hmod15 : (X + Y) % 6 = 1 ∨ (X + Y) % 6 = 5 := prime_ge_five_mod_six hpr hs5
    have hodd : (X + Y) % 2 = 1 := by omega
    have hnot_y2 : sb ≠ .U1_y2 := by
      rintro rfl; obtain ⟨_, hxo, hyo⟩ := hinv; omega
    have hnot_p2 : sb ≠ .U0_p2 := by
      rintro rfl; obtain ⟨_, hxo, hyo⟩ := hinv; omega
    have hinv' : StInv K0 Y (reduceSum (X + Y)) ((prMap sb).getD .U2) := by
      rw [hZ]
      cases sb with
      | U2 => trivial
      | U1_x => exact hinv
      | U1_y0 => exact ⟨⟨X, hinv, by omega⟩, hodd⟩
      | U1_y1 =>
        obtain ⟨⟨v, hv, hxv⟩, hyo⟩ := hinv
        exact ⟨⟨v, hv, by omega⟩, hyo, hodd⟩
      | U1_y2 => exact absurd rfl hnot_y2
      | U0_0 => exact ⟨⟨X, rfl, hinv⟩, hodd⟩
      | U0_p1 =>
        obtain ⟨⟨X₀, hX0, hb⟩, hyo⟩ := hinv
        exact ⟨⟨X₀, X, hX0, rfl, hb⟩, hyo, hodd⟩
      | U0_p2 => exact absurd rfl hnot_p2
    refine ⟨hinv', (fun h => by cases h), fun _ => ?_⟩
    unfold nonIbEdges
    apply List.mem_append_left
    have hsm_eq : (X % 6 + Y % 6) % 6 = (X + Y) % 6 := by omega
    have hcond : (((X % 6 + Y % 6) % 6 == 1 || (X % 6 + Y % 6) % 6 == 5) &&
        validMod6 (Y % 6) ((X % 6 + Y % 6) % 6)) = true := by
      rw [hsm_eq]; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
      exact ⟨hmod15, hZ ▸ hv'⟩
    rw [if_pos hcond, hsm_eq]
    cases sb with
    | U1_y2 => exact absurd rfl hnot_y2
    | U0_p2 => exact absurd rfl hnot_p2
    | U2 | U1_x | U1_y0 | U1_y1 | U0_0 | U0_p1 => simp [prMap, hZ]
  ·
    have hinv' : StInv K0 Y (reduceSum (X + Y)) (ibMap sb) := by
      cases sb with
      | U2 | U1_y0 | U1_y1 | U1_y2 | U0_p1 | U0_p2 => trivial
      | U1_x => exact hinv
      | U0_0 =>
        obtain ⟨_, _, _, _, w₂, _, _, _, _, _, hw₂, _, hYw⟩ := hinv
        exact hYw ▸ hw₂
    refine ⟨hinv', fun _ => ?_, fun h => absurd rfl h⟩
    unfold ibEdges
    rw [List.mem_map]
    refine ⟨reduceSum (X + Y) % 6, List.mem_filter.2 ⟨?_, hv'⟩, rfl⟩
    have hsm_eq : (X % 6 + Y % 6) % 6 = (X + Y) % 6 := by omega
    rw [hsm_eq]
    exact div_prime_ge_five_mod_six (lpf_prime_of_two_le hs2) (by omega) (redMulLpf hs2 hpr)
  ·
    have hsm_s : IsSm K0 (X + Y) := isSmooth_of_lpf_le hs2 (by omega)
    have hsm_Z : IsSm K0 (reduceSum (X + Y)) := isSmooth_reduceSum_of_lpf_le hs2 (by omega)
    have hnot_u0 : sb ≠ .U0_0 ∧ sb ≠ .U0_p1 ∧ sb ≠ .U0_p2 := by
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact hno_u0_sm ⟨hsm_s, by simp [hinv]⟩
    have hmul := redMulLpf hs2 hpr
    have hinv' : StInv K0 Y (reduceSum (X + Y)) ((smMap sb).getD .U2) :=
      stateInv_sm_step (by omega) hmul hsm_Z hinv hnot_u0
    refine ⟨hinv', (fun h => by cases h), fun _ => ?_⟩
    obtain ⟨m, hm2, hpow⟩ := pow_two_of_lpf_eq_two hs2 hpr hp2
    have hZpow : reduceSum (X + Y) = 2 ^ (m - 1) := by
      have h1 : reduceSum (X + Y) * 2 = 2 ^ (m - 1) * 2 := by
        calc reduceSum (X + Y) * 2 = reduceSum (X + Y) * lpf (X + Y) := by rw [hp2]
          _ = X + Y := hmul
          _ = 2 ^ m := hpow
          _ = 2 ^ (m - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      omega
    have hmod24 := pow_two_mod_six (m - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at hmod24
    have hsm_eq : (X % 6 + Y % 6) % 6 = (X + Y) % 6 := by omega
    unfold nonIbEdges
    apply List.mem_append_right
    cases sb with
    | U0_0 => exact absurd rfl hnot_u0.1
    | U0_p1 => exact absurd rfl hnot_u0.2.1
    | U0_p2 => exact absurd rfl hnot_u0.2.2
    | U2 | U1_x | U1_y0 | U1_y1 | U1_y2 =>
      dsimp only [smMap, Option.getD]
      apply List.mem_append_left
      apply List.mem_append_left
      rw [hsm_eq]
      rcases hmod24 with ⟨hz2, hs4'⟩ | ⟨hz4, hs2'⟩
      · have h1 : (X + Y) % 6 = 4 := hpow ▸ hs4'
        have h2 : reduceSum (X + Y) % 6 = 2 := hZpow ▸ hz2
        rw [h2] at hv'; rw [h1, h2]; simp [hv']
      · have h1 : (X + Y) % 6 = 2 := hpow ▸ hs2'
        have h2 : reduceSum (X + Y) % 6 = 4 := hZpow ▸ hz4
        rw [h2] at hv'; rw [h1, h2]; simp [hv']
  ·
    have hsm_s : IsSm K0 (X + Y) := isSmooth_of_lpf_le hs2 (by omega)
    have hsm_Z : IsSm K0 (reduceSum (X + Y)) := isSmooth_reduceSum_of_lpf_le hs2 (by omega)
    have hnot_u0 : sb ≠ .U0_0 ∧ sb ≠ .U0_p1 ∧ sb ≠ .U0_p2 := by
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact hno_u0_sm ⟨hsm_s, by simp [hinv]⟩
    have hmul := redMulLpf hs2 hpr
    have hinv' : StInv K0 Y (reduceSum (X + Y)) ((smMap sb).getD .U2) :=
      stateInv_sm_step (by omega) hmul hsm_Z hinv hnot_u0
    refine ⟨hinv', (fun h => by cases h), fun _ => ?_⟩
    obtain ⟨b, hb2, hpow⟩ := pow_three_of_lpf_eq_three_odd hs2 hpr hp3 hp3o
    have hZpow : reduceSum (X + Y) = 3 ^ (b - 1) := by
      have h1 : reduceSum (X + Y) * 3 = 3 ^ (b - 1) * 3 := by
        calc reduceSum (X + Y) * 3 = reduceSum (X + Y) * lpf (X + Y) := by rw [hp3]
          _ = X + Y := hmul
          _ = 3 ^ b := hpow
          _ = 3 ^ (b - 1) * 3 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      omega
    have hZmod : reduceSum (X + Y) % 6 = 3 := hZpow ▸ pow_three_mod_six (b - 1) (by omega)
    have hsm_eq : (X % 6 + Y % 6) % 6 = 3 := by omega
    unfold nonIbEdges
    apply List.mem_append_right
    cases sb with
    | U0_0 => exact absurd rfl hnot_u0.1
    | U0_p1 => exact absurd rfl hnot_u0.2.1
    | U0_p2 => exact absurd rfl hnot_u0.2.2
    | U2 | U1_x | U1_y0 | U1_y1 | U1_y2 =>
      dsimp only [smMap, Option.getD]
      apply List.mem_append_left
      apply List.mem_append_right
      rw [hZmod] at hv'; rw [hsm_eq, hZmod]
      simp [hv']
  ·
    have hsm_s : IsSm K0 (X + Y) := isSmooth_of_lpf_le hs2 (by omega)
    have hsm_Z : IsSm K0 (reduceSum (X + Y)) := isSmooth_reduceSum_of_lpf_le hs2 (by omega)
    have hnot_u0 : sb ≠ .U0_0 ∧ sb ≠ .U0_p1 ∧ sb ≠ .U0_p2 := by
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact hno_u0_sm ⟨hsm_s, by simp [hinv]⟩
    have hmul := redMulLpf hs2 hpr
    have hinv' : StInv K0 Y (reduceSum (X + Y)) ((smMap sb).getD .U2) :=
      stateInv_sm_step (by omega) hmul hsm_Z hinv hnot_u0
    refine ⟨hinv', (fun h => by cases h), fun _ => ?_⟩
    have h3d : 3 ∣ X + Y := hp3 ▸ lpf_dvd_of_two_le hs2
    have hs0 : (X + Y) % 6 = 0 := by omega
    have hZev : reduceSum (X + Y) % 6 ∈ ([0, 2, 4] : List ℕ) := by
      have hmul3 : reduceSum (X + Y) * 3 = X + Y := hp3 ▸ hmul
      have : reduceSum (X + Y) % 6 = 0 ∨ reduceSum (X + Y) % 6 = 2 ∨ reduceSum (X + Y) % 6 = 4 := by omega
      simpa using this
    have hsm_eq : (X % 6 + Y % 6) % 6 = 0 := by omega
    unfold nonIbEdges
    apply List.mem_append_right
    cases sb with
    | U0_0 => exact absurd rfl hnot_u0.1
    | U0_p1 => exact absurd rfl hnot_u0.2.1
    | U0_p2 => exact absurd rfl hnot_u0.2.2
    | U2 | U1_x | U1_y0 | U1_y1 | U1_y2 =>
      dsimp only [smMap, Option.getD]
      apply List.mem_append_left
      apply List.mem_append_right
      rw [hsm_eq]
      simp only [show ((0 : ℕ) == 3) = false by decide, Bool.false_eq_true, ↓reduceIte,
        show ((0 : ℕ) == 0) = true by decide, List.mem_map, List.mem_filter]
      exact ⟨reduceSum (X + Y) % 6, ⟨hZev, hv'⟩, rfl⟩
  ·
    have hlpf_p := lpf_prime_of_two_le hs2
    have hlpf5 : 5 ≤ lpf (X + Y) := by
      have h2 := hlpf_p.two_le
      have hne4 : lpf (X + Y) ≠ 4 := fun h => by rw [h] at hlpf_p; exact absurd hlpf_p (by decide)
      omega
    have hsm_s : IsSm K0 (X + Y) := isSmooth_of_lpf_le hs2 (by omega)
    have hsm_Z : IsSm K0 (reduceSum (X + Y)) := isSmooth_reduceSum_of_lpf_le hs2 (by omega)
    have hnot_u0 : sb ≠ .U0_0 ∧ sb ≠ .U0_p1 ∧ sb ≠ .U0_p2 := by
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact hno_u0_sm ⟨hsm_s, by simp [hinv]⟩
    have hmul := redMulLpf hs2 hpr
    have hinv' : StInv K0 Y (reduceSum (X + Y)) ((smMap sb).getD .U2) :=
      stateInv_sm_step (by omega) hmul hsm_Z hinv hnot_u0
    refine ⟨hinv', (fun h => by cases h), fun _ => ?_⟩
    have hsm_eq : (X % 6 + Y % 6) % 6 = (X + Y) % 6 := by omega
    unfold nonIbEdges
    apply List.mem_append_right
    cases sb with
    | U0_0 => exact absurd rfl hnot_u0.1
    | U0_p1 => exact absurd rfl hnot_u0.2.1
    | U0_p2 => exact absurd rfl hnot_u0.2.2
    | U2 | U1_x | U1_y0 | U1_y1 | U1_y2 =>
      dsimp only [smMap, Option.getD]
      apply List.mem_append_right
      rw [List.mem_map]
      refine ⟨reduceSum (X + Y) % 6, List.mem_filter.2 ⟨?_, hv'⟩, rfl⟩
      rw [hsm_eq]
      exact div_prime_ge_five_mod_six hlpf_p hlpf5 hmul
noncomputable def orbS (a b K0 N₁ : ℕ) : ℕ → SSt
  | 0 => .U2
  | k + 1 => stepSub K0 (term a b (N₁ + k)) (term a b (N₁ + k + 1)) (orbS a b K0 N₁ k)
noncomputable def orbA (a b K0 N₁ : ℕ) (k : ℕ) : ASt :=
  ⟨term a b (N₁ + k) % 6, term a b (N₁ + k + 1) % 6, orbS a b K0 N₁ k⟩
noncomputable def orbK (a b K0 N₁ : ℕ) (k : ℕ) : SKind :=
  classifyStep K0 (term a b (N₁ + k)) (term a b (N₁ + k + 1))
lemma orbit_track {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ} (hK0 : 5 ≤ K0) (hN1 : orb.N₀ ≤ N₁)
    (hno : NoU0Sm a b K0 N₁) :
    ∀ k : ℕ,
      StInv K0 (term a b (N₁ + k)) (term a b (N₁ + k + 1)) (orbS a b K0 N₁ k) ∧
      validMod6 (orbA a b K0 N₁ k).i (orbA a b K0 N₁ k).j = true ∧
      (orbK a b K0 N₁ k = .Ib → orbA a b K0 N₁ (k + 1) ∈ ibEdges (orbA a b K0 N₁ k)) ∧
      (orbK a b K0 N₁ k ≠ .Ib →
        (orbA a b K0 N₁ (k + 1), orbK a b K0 N₁ k) ∈ nonIbEdges (orbA a b K0 N₁ k)) := by
  have hinv_all : ∀ k, StInv K0 (term a b (N₁ + k)) (term a b (N₁ + k + 1)) (orbS a b K0 N₁ k) := by
    intro k
    induction k with
    | zero => trivial
    | succ k ih =>
      have hge := term_ge_two a b orb.ha orb.hb (N₁ + k) (by have := orb.hN₀; omega)
      have hge1 := term_ge_two a b orb.ha orb.hb (N₁ + k + 1) (by have := orb.hN₀; omega)
      have hcop := orb.coprime (N₁ + k) (by omega)
      have hcop' := orb.coprime (N₁ + k + 1) (by omega)
      have hstep := stateInv_step hK0 hge hge1 hcop hcop' ih (hno (N₁ + k) (by omega))
      have ht1 : N₁ + (k + 1) = N₁ + k + 1 := by omega
      have ht2 : term a b (N₁ + (k + 1) + 1) = reduceSum (term a b (N₁ + k) + term a b (N₁ + k + 1)) := by
        rw [show N₁ + (k + 1) + 1 = (N₁ + k) + 2 by omega, term_add_two]; rfl
      rw [ht2, ht1]
      exact hstep.1
  intro k
  have hge := term_ge_two a b orb.ha orb.hb (N₁ + k) (by have := orb.hN₀; omega)
  have hge1 := term_ge_two a b orb.ha orb.hb (N₁ + k + 1) (by have := orb.hN₀; omega)
  have hcop := orb.coprime (N₁ + k) (by omega)
  have hcop' := orb.coprime (N₁ + k + 1) (by omega)
  have hv : validMod6 (orbA a b K0 N₁ k).i (orbA a b K0 N₁ k).j = true :=
    validMod6_of_coprime hcop
  have hstep := stateInv_step hK0 hge hge1 hcop hcop' (hinv_all k) (hno (N₁ + k) (by omega))
  have ht1 : N₁ + (k + 1) = N₁ + k + 1 := by omega
  have ht2 : term a b (N₁ + (k + 1) + 1) = reduceSum (term a b (N₁ + k) + term a b (N₁ + k + 1)) := by
    rw [show N₁ + (k + 1) + 1 = (N₁ + k) + 2 by omega, term_add_two]; rfl
  refine ⟨hinv_all k, hv, ?_, ?_⟩
  · intro hib
    dsimp only [orbA]
    rw [ht2, ht1]
    exact hstep.2.1 hib
  · intro hnib
    dsimp only [orbA, orbK]
    rw [ht2, ht1]
    exact hstep.2.2 hnib
lemma exists_next_ib {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ} (hK0 : 5 ≤ K0) (hN1 : orb.N₀ ≤ N₁)
    (hno : NoU0Sm a b K0 N₁) :
    ∀ k : ℕ, ∃ d : ℕ, d ≤ dagRank (orbA a b K0 N₁ k) ∧
      orbK a b K0 N₁ (k + d) = .Ib ∧
      ∀ j < d, orbK a b K0 N₁ (k + j) ≠ .Ib := by
  have htr := orbit_track orb hK0 hN1 hno
  suffices ∀ r k, dagRank (orbA a b K0 N₁ k) = r →
      ∃ d ≤ r, orbK a b K0 N₁ (k + d) = .Ib ∧
        ∀ j < d, orbK a b K0 N₁ (k + j) ≠ .Ib from
    fun k => this _ k rfl
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro k hr
    by_cases hib : orbK a b K0 N₁ k = .Ib
    · exact ⟨0, Nat.zero_le _, by simpa using hib, fun j hj => by omega⟩
    · have hedge := (htr k).2.2.2 hib
      have hlt := (dagRank_lt_of_mem_nonIb (htr k).2.1 hedge).1
      rw [hr] at hlt
      obtain ⟨d', hd'le, hd'ib, hd'ne⟩ := ih _ hlt (k + 1) rfl
      refine ⟨d' + 1, by omega, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hd'ib, ?_⟩
      intro j hj
      cases j with
      | zero => simpa using hib
      | succ j' =>
        have : k + (j' + 1) = (k + 1) + j' := by omega
        rw [this]
        exact hd'ne j' (by omega)
noncomputable def nxtIb {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (hK0 : 5 ≤ K0) (hN1 : orb.N₀ ≤ N₁)
    (hno : NoU0Sm a b K0 N₁)
    (k : ℕ) : ℕ :=
  Classical.choose (exists_next_ib orb hK0 hN1 hno k)
noncomputable def epIdx {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (hK0 : 5 ≤ K0) (hN1 : orb.N₀ ≤ N₁)
    (hno : NoU0Sm a b K0 N₁) : ℕ → ℕ
  | 0 => nxtIb orb hK0 hN1 hno 0 + 1
  | j + 1 =>
    let cur := epIdx orb hK0 hN1 hno j
    cur + nxtIb orb hK0 hN1 hno cur + 1
lemma epSp {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (hK0 : 5 ≤ K0) (hN1 : orb.N₀ ≤ N₁)
    (hno : NoU0Sm a b K0 N₁) (j : ℕ) :
    let t := epIdx orb hK0 hN1 hno
    let d := nxtIb orb hK0 hN1 hno (t j)
    0 < t j ∧
    orbK a b K0 N₁ (t j - 1) = .Ib ∧
    (orbS a b K0 N₁ (t j) = .U2 ∨ orbS a b K0 N₁ (t j) = .U1_y0) ∧
    t (j + 1) = t j + d + 1 ∧
    d ≤ 8 ∧
    orbK a b K0 N₁ (t j + d) = .Ib ∧
    ∀ r < d, orbK a b K0 N₁ (t j + r) ≠ .Ib := by
  have hprev : 0 < epIdx orb hK0 hN1 hno j ∧ orbK a b K0 N₁ (epIdx orb hK0 hN1 hno j - 1) = .Ib := by
    cases j with
    | zero =>
      dsimp only [epIdx]
      have hs := Classical.choose_spec (exists_next_ib orb hK0 hN1 hno 0)
      exact ⟨by omega, by simpa [nxtIb] using hs.2.1⟩
    | succ j =>
      dsimp only [epIdx]
      have hs := Classical.choose_spec (exists_next_ib orb hK0 hN1 hno (epIdx orb hK0 hN1 hno j))
      exact ⟨by omega, by simpa [nxtIb, Nat.add_sub_cancel] using hs.2.1⟩
  have hsub : orbS a b K0 N₁ (epIdx orb hK0 hN1 hno j) = .U2 ∨
      orbS a b K0 N₁ (epIdx orb hK0 hN1 hno j) = .U1_y0 := by
    obtain ⟨m, hm⟩ : ∃ m, epIdx orb hK0 hN1 hno j = m + 1 := ⟨epIdx orb hK0 hN1 hno j - 1, by omega⟩
    have hib : orbK a b K0 N₁ m = .Ib := by simpa [hm] using hprev.2
    rw [hm]
    unfold orbS stepSub
    unfold orbK at hib
    rw [hib]
    cases orbS a b K0 N₁ m <;> simp [ibMap]
  have hs := Classical.choose_spec (exists_next_ib orb hK0 hN1 hno (epIdx orb hK0 hN1 hno j))
  refine ⟨hprev.1, hprev.2, hsub, rfl, le_trans hs.1 (dagRank_le_eight _), hs.2.1, hs.2.2⟩
structure Poly2 where
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c12 : ℕ
  deriving DecidableEq
namespace Poly2
def zero : Poly2 := ⟨0, 0, 0, 0⟩
def one : Poly2 := ⟨18, 0, 0, 0⟩
def add (A B : Poly2) : Poly2 :=
  ⟨A.c0 + B.c0, A.c1 + B.c1, A.c2 + B.c2, A.c12 + B.c12⟩
def div2 (A : Poly2) : Poly2 :=
  ⟨A.c0 / 2, A.c1 / 2, A.c2 / 2, A.c12 / 2⟩
def div3 (A : Poly2) : Poly2 :=
  ⟨A.c0 / 3, A.c1 / 3, A.c2 / 3, A.c12 / 3⟩
def even (A : Poly2) : Bool :=
  A.c0 % 2 == 0 && A.c1 % 2 == 0 && A.c2 % 2 == 0 && A.c12 % 2 == 0
def div3Ok (A : Poly2) : Bool :=
  A.c0 % 3 == 0 && A.c1 % 3 == 0 && A.c2 % 3 == 0 && A.c12 % 3 == 0
def isConst (A : Poly2) : Bool :=
  A.c1 == 0 && A.c2 == 0 && A.c12 == 0
def noU1 (A : Poly2) : Bool :=
  A.c2 == 0 && A.c12 == 0
def mulVar (nv : ℕ) (A : Poly2) : Poly2 :=
  if nv == 0 then ⟨0, A.c0, 0, 0⟩ else ⟨0, 0, A.c0, A.c1⟩
noncomputable def evalR (A : Poly2) (u0 u1 : ℝ) : ℝ :=
  ((A.c0 : ℝ) + (A.c1 : ℝ) * u0 + (A.c2 : ℝ) * u1 + (A.c12 : ℝ) * u0 * u1) / 18
def evalCapNum (A : Poly2) (q₀ q₁ : ℕ) : ℕ :=
  A.c0 * q₀ * q₁ + A.c1 * q₁ + A.c2 * q₀ + A.c12
lemma evalR_zero (u0 u1 : ℝ) : zero.evalR u0 u1 = 0 := by
  simp [zero, evalR]
lemma evalR_one (u0 u1 : ℝ) : one.evalR u0 u1 = 1 := by
  simp [one, evalR]
lemma evalR_add (A B : Poly2) (u0 u1 : ℝ) :
    (A.add B).evalR u0 u1 = A.evalR u0 u1 + B.evalR u0 u1 := by
  simp only [add, evalR]; push_cast; ring
lemma evalR_div2 {A : Poly2} (he : A.even = true) (u0 u1 : ℝ) :
    A.div2.evalR u0 u1 = A.evalR u0 u1 / 2 := by
  unfold even at he
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  rcases he with ⟨⟨⟨h0, h1⟩, h2⟩, h12⟩
  have e0 : ((A.c0 / 2 : ℕ) : ℝ) * 2 = (A.c0 : ℝ) := by exact_mod_cast (show A.c0 / 2 * 2 = A.c0 by omega)
  have e1 : ((A.c1 / 2 : ℕ) : ℝ) * 2 = (A.c1 : ℝ) := by exact_mod_cast (show A.c1 / 2 * 2 = A.c1 by omega)
  have e2 : ((A.c2 / 2 : ℕ) : ℝ) * 2 = (A.c2 : ℝ) := by exact_mod_cast (show A.c2 / 2 * 2 = A.c2 by omega)
  have e12 : ((A.c12 / 2 : ℕ) : ℝ) * 2 = (A.c12 : ℝ) := by exact_mod_cast (show A.c12 / 2 * 2 = A.c12 by omega)
  unfold div2 evalR; dsimp
  rw [← e0, ← e1, ← e2, ← e12]; ring
lemma evalR_div3 {A : Poly2} (hd : A.div3Ok = true) (u0 u1 : ℝ) :
    A.div3.evalR u0 u1 = A.evalR u0 u1 / 3 := by
  unfold div3Ok at hd
  simp only [Bool.and_eq_true, beq_iff_eq] at hd
  rcases hd with ⟨⟨⟨h0, h1⟩, h2⟩, h12⟩
  have e0 : ((A.c0 / 3 : ℕ) : ℝ) * 3 = (A.c0 : ℝ) := by exact_mod_cast (show A.c0 / 3 * 3 = A.c0 by omega)
  have e1 : ((A.c1 / 3 : ℕ) : ℝ) * 3 = (A.c1 : ℝ) := by exact_mod_cast (show A.c1 / 3 * 3 = A.c1 by omega)
  have e2 : ((A.c2 / 3 : ℕ) : ℝ) * 3 = (A.c2 : ℝ) := by exact_mod_cast (show A.c2 / 3 * 3 = A.c2 by omega)
  have e12 : ((A.c12 / 3 : ℕ) : ℝ) * 3 = (A.c12 : ℝ) := by exact_mod_cast (show A.c12 / 3 * 3 = A.c12 by omega)
  unfold div3 evalR; dsimp
  rw [← e0, ← e1, ← e2, ← e12]; ring
lemma evalR_mulVar0 {A : Poly2} (hc : A.isConst = true) (u0 u1 : ℝ) :
    (A.mulVar 0).evalR u0 u1 = A.evalR u0 u1 * u0 := by
  unfold isConst at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  rcases hc with ⟨⟨h1, h2⟩, h12⟩
  unfold mulVar evalR; simp [h1, h2, h12]; ring
lemma evalR_mulVar1 {A : Poly2} (hc : A.noU1 = true) (u0 u1 : ℝ) :
    (A.mulVar 1).evalR u0 u1 = A.evalR u0 u1 * u1 := by
  unfold noU1 at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  rcases hc with ⟨h2, h12⟩
  unfold mulVar evalR; simp [h2, h12]; ring
lemma evalR_nonneg (A : Poly2) {u0 u1 : ℝ} (h0 : 0 ≤ u0) (h1 : 0 ≤ u1) :
    0 ≤ A.evalR u0 u1 := by
  unfold evalR; positivity
lemma evalR_mono (A : Poly2) {u0 u1 v₀ v₁ : ℝ}
    (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1) (h0 : u0 ≤ v₀) (h1 : u1 ≤ v₁) :
    A.evalR u0 u1 ≤ A.evalR v₀ v₁ := by
  unfold evalR
  have hv0 : 0 ≤ v₀ := le_trans hu0 h0
  have hv1 : 0 ≤ v₁ := le_trans hu1 h1
  have h12 : u0 * u1 ≤ v₀ * v₁ := mul_le_mul h0 h1 hu1 hv0
  have hc1 : (A.c1 : ℝ) * u0 ≤ (A.c1 : ℝ) * v₀ := mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg _)
  have hc2 : (A.c2 : ℝ) * u1 ≤ (A.c2 : ℝ) * v₁ := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have hc12 : (A.c12 : ℝ) * (u0 * u1) ≤ (A.c12 : ℝ) * (v₀ * v₁) := mul_le_mul_of_nonneg_left h12 (Nat.cast_nonneg _)
  linarith
lemma evalR_le_cap (A : Poly2) {u0 u1 : ℝ} {q₀ q₁ : ℕ}
    (hq0 : 0 < q₀) (hq1 : 0 < q₁)
    (h0l : 0 ≤ u0) (h0u : u0 ≤ 1 / (q₀ : ℝ))
    (h1l : 0 ≤ u1) (h1u : u1 ≤ 1 / (q₁ : ℝ)) :
    A.evalR u0 u1 ≤ (A.evalCapNum q₀ q₁ : ℝ) / (18 * (q₀ : ℝ) * (q₁ : ℝ)) := by
  have hm := A.evalR_mono h0l h1l h0u h1u
  have hq0r : (q₀ : ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hq1r : (q₁ : ℝ) ≠ 0 := by exact_mod_cast hq1.ne'
  have heq : A.evalR (1 / (q₀ : ℝ)) (1 / (q₁ : ℝ)) =
      (A.evalCapNum q₀ q₁ : ℝ) / (18 * (q₀ : ℝ) * (q₁ : ℝ)) := by
    unfold evalR evalCapNum; push_cast; field_simp
  exact heq ▸ hm
lemma evalR_eq_of_isConst {A : Poly2} (hc : A.isConst = true) (u0 u1 v₀ v₁ : ℝ) :
    A.evalR u0 u1 = A.evalR v₀ v₁ := by
  unfold isConst at hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
  unfold evalR; simp [hc.1.1, hc.1.2, hc.2]
lemma evalR_eq_of_noU1 {A : Poly2} (hc : A.noU1 = true) (u0 u1 v₁ : ℝ) :
    A.evalR u0 u1 = A.evalR u0 v₁ := by
  unfold noU1 at hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
  unfold evalR; simp [hc.1, hc.2]
end Poly2
inductive TTag : Type
  | NORM | PR_END | P3O
  deriving DecidableEq
structure TNode where
  i : ℕ
  j : ℕ
  sb : SSt
  tag : TTag
  deriving DecidableEq
def TNode.toAuto (n : TNode) : ASt :=
  ⟨n.i, n.j, n.sb⟩
def valT (n : TNode) : Bool :=
  validMod6 n.i n.j &&
  ((n.sb == .U1_y0 && n.tag == .NORM) || n.sb == .U2)
def allTNs : List TNode :=
  allMod6Pairs.flatMap fun p =>
    [⟨p.1, p.2, .U1_y0, .NORM⟩,
     ⟨p.1, p.2, .U2, .NORM⟩,
     ⟨p.1, p.2, .U2, .PR_END⟩,
     ⟨p.1, p.2, .U2, .P3O⟩]
lemma memTNs (n : TNode) :
    n ∈ allTNs ↔ valT n = true := by
  simp only [allTNs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨⟨a, b⟩, hp, h⟩
    rw [mem_allMod6Pairs_iff] at hp
    rcases h with rfl | rfl | rfl | rfl <;> simp [valT, hp]
  · intro hv
    unfold valT at hv
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hv
    rcases hv with ⟨hmod, ⟨hsb, htag⟩ | hsb⟩
    · refine ⟨(n.i, n.j), (mem_allMod6Pairs_iff _ _).2 hmod, Or.inl ?_⟩; cases n; simp_all
    · cases n with | mk i j sb tag =>
      dsimp at hsb hmod; subst hsb
      have hp := (mem_allMod6Pairs_iff i j).2 hmod
      cases tag
      · exact ⟨(i, j), hp, Or.inr (Or.inl rfl)⟩
      · exact ⟨(i, j), hp, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨(i, j), hp, Or.inr (Or.inr (Or.inr rfl))⟩
def lyapRow (i j : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  match i, j with
  | 0, 1 | 0, 5 => (28, 31, 31, 31)
  | 1, 0 | 5, 0 => (32, 39, 39, 32)
  | 1, 1 | 5, 5 => (10, 10, 10, 10)
  | 1, 2 | 5, 4 => (10, 11, 11, 11)
  | 1, 3 | 5, 3 => (16, 22, 22, 22)
  | 1, 4 | 5, 2 => (23, 29, 27, 27)
  | 1, 5 | 5, 1 => (19, 20, 20, 20)
  | 2, 1 | 4, 5 => (22, 22, 22, 22)
  | 2, 3 | 4, 3 => (28, 31, 31, 31)
  | 2, 5 | 4, 1 => (46, 51, 51, 51)
  | 3, 1 | 3, 5 => (10, 10, 10, 10)
  | 3, 2 | 3, 4 => (64, 70, 70, 70)
  | _, _ => (10, 10, 10, 10)
def lyapV (n : TNode) : ℕ :=
  let r := lyapRow n.i n.j
  if n.sb == .U1_y0 then r.1
  else match n.tag with
  | .NORM => r.2.1
  | .PR_END => r.2.2.1
  | .P3O => r.2.2.2
def mAnyRow (i j : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  match i, j with
  | 0, 1 | 0, 5 => (450, 490, 490, 490)
  | 1, 0 | 5, 0 => (630, 630, 630, 630)
  | 1, 1 | 5, 5 => (315, 315, 315, 315)
  | 1, 2 | 5, 4 => (150, 210, 210, 210)
  | 1, 3 | 5, 3 => (315, 360, 360, 360)
  | 1, 4 | 5, 2 => (360, 546, 450, 450)
  | 1, 5 | 5, 1 => (300, 315, 315, 315)
  | 2, 1 | 4, 5 => (350, 350, 350, 350)
  | 2, 3 | 4, 3 => (450, 490, 490, 490)
  | 2, 5 | 4, 1 => (750, 945, 945, 945)
  | 3, 1 | 3, 5 => (315, 315, 315, 315)
  | 3, 2 | 3, 4 => (1050, 1260, 1260, 1260)
  | _, _ => (1260, 1260, 1260, 1260)
def mAnyNum (n : TNode) : ℕ :=
  let r := mAnyRow n.i n.j
  if n.sb == .U1_y0 then r.1
  else match n.tag with
  | .NORM => r.2.1
  | .PR_END => r.2.2.1
  | .P3O => r.2.2.2
noncomputable def mAnyR (n : TNode) : ℝ :=
  (mAnyNum n : ℝ) / 315
private lemma lyapRow_bounds (i j : ℕ) :
    let r := lyapRow i j
    (10 ≤ r.1 ∧ r.1 ≤ 70) ∧ (10 ≤ r.2.1 ∧ r.2.1 ≤ 70) ∧
    (10 ≤ r.2.2.1 ∧ r.2.2.1 ≤ 70) ∧ (10 ≤ r.2.2.2 ∧ r.2.2.2 ≤ 70) := by
  dsimp only; unfold lyapRow; split <;> decide
private lemma mAnyRow_le (i j : ℕ) :
    let r := mAnyRow i j
    r.1 ≤ 1260 ∧ r.2.1 ≤ 1260 ∧ r.2.2.1 ≤ 1260 ∧ r.2.2.2 ≤ 1260 := by
  dsimp only; unfold mAnyRow; split <;> decide
lemma lyapV_bounds (n : TNode) : 10 ≤ lyapV n ∧ lyapV n ≤ 70 := by
  have h := lyapRow_bounds n.i n.j
  unfold lyapV; dsimp only
  cases n.sb <;> cases n.tag <;> simp only [beq_self_eq_true, ↓reduceIte,
    show (SSt.U2 == SSt.U1_y0) = false by decide,
    show (SSt.U1_x == SSt.U1_y0) = false by decide,
    show (SSt.U1_y1 == SSt.U1_y0) = false by decide,
    show (SSt.U1_y2 == SSt.U1_y0) = false by decide,
    show (SSt.U0_0 == SSt.U1_y0) = false by decide,
    show (SSt.U0_p1 == SSt.U1_y0) = false by decide,
    show (SSt.U0_p2 == SSt.U1_y0) = false by decide,
    Bool.false_eq_true] <;> omega
lemma mAnyNum_le (n : TNode) : mAnyNum n ≤ 1260 := by
  have h := mAnyRow_le n.i n.j
  unfold mAnyNum; dsimp only
  cases n.sb <;> cases n.tag <;> simp only [beq_self_eq_true, ↓reduceIte,
    show (SSt.U2 == SSt.U1_y0) = false by decide,
    show (SSt.U1_x == SSt.U1_y0) = false by decide,
    show (SSt.U1_y1 == SSt.U1_y0) = false by decide,
    show (SSt.U1_y2 == SSt.U1_y0) = false by decide,
    show (SSt.U0_0 == SSt.U1_y0) = false by decide,
    show (SSt.U0_p1 == SSt.U1_y0) = false by decide,
    show (SSt.U0_p2 == SSt.U1_y0) = false by decide,
    Bool.false_eq_true] <;> omega
structure SymSt where
  cur : ASt
  path : List SKind
  nv : ℕ
  q0 : ℕ
  q1 : ℕ
  xa : Poly2
  xb : Poly2
  ya : Poly2
  yb : Poly2
  p2Data : Option (Poly2 × Poly2)
  deriving DecidableEq
def SymSt.init (s0 : TNode) : SymSt :=
  ⟨s0.toAuto, [], 0, 1, 1, Poly2.one, Poly2.zero, Poly2.zero, Poly2.one, none⟩
def stepSym (s0 : TNode) (st : SymSt) (sp : ASt) (lbl : SKind) : SymSt :=
  let sa := st.xa.add st.ya
  let sb := st.xb.add st.yb
  match lbl with
  | .pr => ⟨sp, st.path ++ [.pr], st.nv, st.q0, st.q1, st.ya, st.yb, sa, sb, st.p2Data⟩
  | .p3_odd => ⟨sp, st.path ++ [.p3_odd], st.nv, st.q0, st.q1, st.ya, st.yb, sa.div3, sb.div3, st.p2Data⟩
  | .p3_ev => ⟨sp, st.path ++ [.p3_ev], st.nv, st.q0, st.q1, st.ya, st.yb, sa.div3, sb.div3, st.p2Data⟩
  | .p2 => ⟨sp, st.path ++ [.p2], st.nv, st.q0, st.q1, st.ya, st.yb, sa.div2, sb.div2, some (sa, sb)⟩
  | .pq =>
    let q := if (st.path == [.pr, .p3_odd] || st.path == [.pr, .p3_ev]) &&
                (s0.tag == .PR_END || s0.tag == .P3O) then 7 else 5
    let nq0 := if st.nv == 0 then q else st.q0
    let nq1 := if st.nv == 0 then st.q1 else q
    ⟨sp, st.path ++ [.pq], st.nv + 1, nq0, nq1, st.ya, st.yb, sa.mulVar st.nv, sb.mulVar st.nv, st.p2Data⟩
  | .Ib => st
def isS12 (s0 : TNode) : Bool :=
  s0.sb == .U2 && ((s0.i == 2 && s0.j == 1) || (s0.i == 4 && s0.j == 5))
def isLS (n : TNode) : Bool :=
  n.sb == .U1_y0 && n.tag == .NORM && ((n.i == 3 && n.j == 2) || (n.i == 3 && n.j == 4))
def isLM1 (n : TNode) : Bool :=
  n.sb == .U2 && n.tag == .PR_END && ((n.i == 1 && n.j == 4) || (n.i == 5 && n.j == 2))
def isLM2O (n : TNode) : Bool :=
  n.sb == .U2 && n.tag == .P3O && ((n.i == 1 && n.j == 0) || (n.i == 5 && n.j == 0))
def isLM2R (n : TNode) : Bool :=
  n.sb == .U2 && n.tag == .PR_END && ((n.i == 1 && n.j == 0) || (n.i == 5 && n.j == 0))
def effCaps (s0 : TNode) (st : SymSt) : ℕ × ℕ :=
  if s0.tag == .P3O && st.path == [.pr, .pr, .pq, .pr, .p3_odd] then (17, 1) else (st.q0, st.q1)
def nextTag (st : SymSt) : TTag :=
  if st.p2Data.isNone && st.path == [.pr, .p3_odd, .pq, .pr, .pr] then .P3O
  else if st.path.getLast? == some .pr then .PR_END
  else .NORM
def nxtT (st : SymSt) (sp : ASt) : TNode :=
  ⟨sp.i, sp.j, sp.sb, if sp.sb == .U2 then nextTag st else .NORM⟩
def checkTransitionOk (st : SymSt) (lbl : SKind) : Bool :=
  let sa := st.xa.add st.ya
  let sb := st.xb.add st.yb
  match lbl with
  | .pr => true
  | .p2 => st.p2Data.isNone && sa.even && sb.even
  | .p3_odd | .p3_ev => sa.div3Ok && sb.div3Ok
  | .pq => (st.nv == 0 && sa.isConst && sb.isConst) || (st.nv == 1 && sa.noU1 && sb.noU1)
  | .Ib => false
def chkP2 (s0 : TNode) (st : SymSt) (sa sb : Poly2) : Bool :=
  let k0 : ℤ := (st.yb.c0 : ℤ) * sa.c0 - (st.ya.c0 : ℤ) * sb.c0
  let k1 : ℤ := (st.yb.c0 : ℤ) * sa.c1 + (st.yb.c1 : ℤ) * sa.c0 -
                (st.ya.c0 : ℤ) * sb.c1 - (st.ya.c1 : ℤ) * sb.c0
  let k2 : ℤ := (st.yb.c1 : ℤ) * sa.c1 - (st.ya.c1 : ℤ) * sb.c1
  let posBeta := decide (0 ≤ k0 ∧ 0 ≤ k1 ∧ 0 ≤ k2)
  let negBeta := decide (k0 ≤ 0 ∧ k1 ≤ 0 ∧ k2 ≤ 0 ∧ (k0 < 0 ∨ k1 < 0 ∨ k2 < 0))
  let alphaNum := if sa.c0 == 0 then st.ya.c1 else st.ya.c0 * st.q0 + st.ya.c1
  let alphaDen := if sa.c0 == 0 then sa.c1 else sa.c0 * st.q0 + sa.c1
  let betaBdOk :=
    if sa.c0 == 0 then
      decide (k0 = 0 ∧ k1.natAbs * st.q0 + k2.natAbs ≤ 3 * sa.c1 * st.q0 * 18)
    else
      decide (k0.natAbs * st.q0 * st.q0 + k1.natAbs * st.q0 + k2.natAbs ≤
        3 * sa.c0 * st.q0 * st.q0 * 18)
  let b4InOk :=
    (if isLS s0 then
      decide (2 * sa.evalCapNum st.q0 1 * 100 < 198 * 3 * 18 * st.q0) else true) &&
    (if isLM1 s0 then
      decide (14 * sa.evalCapNum st.q0 1 * 100 < 198 * 9 * 18 * st.q0) ||
      (sa == ⟨24, 0, 0, 0⟩) else true) &&
    (if isLM2O s0 then
      decide (10 * sa.evalCapNum st.q0 1 * 100 < 198 * 9 * 18 * st.q0) ||
      (sa == ⟨36, 0, 0, 0⟩) else true) &&
    (if isLM2R s0 then
      decide (238 * sa.evalCapNum st.q0 1 * 100 < 198 * 225 * 18 * st.q0) ||
      (sa == ⟨36, 0, 0, 0⟩) else true)
  let negFilterOk :=
    if negBeta then
      (ibEdges st.cur).all fun sp =>
        let spN := nxtT st sp
        decide (alphaNum * mAnyNum spN * 100 < 198 * alphaDen * 315) ||
        (isS12 s0 && decide (alphaNum * mAnyNum spN ≤ 4 * alphaDen * 315)) ||
        (isLS spN && sa.c1 == 0 && st.ya.c1 == 0 && 3 * st.ya.c0 == 2 * sa.c0)
    else true
  decide (st.nv ≤ 1) && sa.noU1 && sb.noU1 && st.ya.noU1 && st.yb.noU1 &&
  st.xa.noU1 && st.xb.noU1 &&
  (decide (0 < sa.c0) || (decide (0 < sa.c1) && st.ya.c0 == 0)) &&
  decide (st.ya.c0 * sa.c1 ≤ st.ya.c1 * sa.c0) &&
  decide (alphaNum ≤ 2 * alphaDen) &&
  decide (sa.evalCapNum st.q0 1 ≤ 4 * 18 * st.q0) &&
  decide (18 ≤ sb.c0) &&
  decide (sb.evalCapNum st.q0 1 ≤ 7 * 18 * st.q0) &&
  decide (sa.evalCapNum st.q0 1 * 315 ≤ mAnyNum s0 * 18 * st.q0) &&
  (posBeta || negBeta) && betaBdOk && b4InOk && negFilterOk &&
  (ibEdges st.cur).all fun sp =>
    !(sp.sb == .U2 && ((sp.i == 2 && sp.j == 1) || (sp.i == 4 && sp.j == 5)))
def chkNP2 (s0 : TNode) (st : SymSt) : Bool :=
  if st.path.isEmpty then true
  else
    let (eq0, eq1) := effCaps s0 st
    let yaC := st.ya.evalCapNum eq0 eq1
    let ybC := st.yb.evalCapNum eq0 eq1
    decide (ybC * 5 ≤ 27 * 18 * eq0 * eq1) &&
    (ibEdges st.cur).all fun sp =>
      let spN := nxtT st sp
      let lyapOk := decide ((1000 * yaC + ybC) * lyapV spN * 100 ≤
        99 * lyapV s0 * 1000 * 18 * eq0 * eq1)
      let mAnyOk := decide (yaC * mAnyNum spN ≤ mAnyNum s0 * 18 * eq0 * eq1)
      let noS12 := !(sp.sb == .U2 && ((sp.i == 2 && sp.j == 1) || (sp.i == 4 && sp.j == 5)))
      let b4Ok :=
        (if isLS s0 then
          decide (2 * yaC * mAnyNum spN * 100 < 198 * 3 * 315 * 18 * eq0 * eq1) ||
          (isLM1 spN && st.ya == ⟨42, 0, 0, 0⟩) else true) &&
        (if isLM1 s0 then
          decide (14 * yaC * mAnyNum spN * 100 < 198 * 9 * 315 * 18 * eq0 * eq1) ||
          (isLM2O spN && st.ya == ⟨6, 48, 0, 0⟩ && eq0 == 7) ||
          (isLM2R spN && st.ya == ⟨0, 18, 36, 36⟩ && eq0 == 5 && eq1 == 5) else true) &&
        (if isLM2O s0 then
          decide (10 * yaC * mAnyNum spN * 100 < 198 * 9 * 315 * 18 * eq0 * eq1) else true) &&
        (if isLM2R s0 then
          decide (238 * yaC * mAnyNum spN * 100 < 198 * 225 * 315 * 18 * eq0 * eq1) ||
          (isLS spN && st.ya == ⟨6, 24, 0, 0⟩ && eq0 == 5) else true)
      lyapOk && mAnyOk && noS12 && b4Ok
def chkNode (s0 : TNode) (st : SymSt) : Bool :=
  let xC := st.xa.evalCapNum st.q0 st.q1 + st.xb.evalCapNum st.q0 st.q1
  let yC := st.ya.evalCapNum st.q0 st.q1 + st.yb.evalCapNum st.q0 st.q1
  let sC := ((st.xa.add st.xb).add (st.ya.add st.yb)).evalCapNum st.q0 st.q1
  decide (st.nv ≤ 2 ∧ 0 < st.q0 ∧ 0 < st.q1) &&
  decide (xC * 6 ≤ 71 * 18 * st.q0 * st.q1) &&
  decide (yC * 6 ≤ 71 * 18 * st.q0 * st.q1) &&
  decide (sC * 3 ≤ 52 * 18 * st.q0 * st.q1) &&
  match st.p2Data with
  | none => chkNP2 s0 st
  | some (sa, sb) => chkP2 s0 st sa sb
def chkTree (s0 : TNode) : ℕ → SymSt → Bool
  | 0, st => chkNode s0 st && (nonIbEdges st.cur).isEmpty
  | fuel + 1, st =>
    chkNode s0 st &&
    (nonIbEdges st.cur).all fun e =>
      checkTransitionOk st e.2 &&
      chkTree s0 fuel (stepSym s0 st e.1 e.2)
def chkM6 (p : ℕ × ℕ) : Bool :=
  chkTree ⟨p.1, p.2, .U1_y0, .NORM⟩ 8 (SymSt.init ⟨p.1, p.2, .U1_y0, .NORM⟩) &&
  chkTree ⟨p.1, p.2, .U2, .NORM⟩ 8 (SymSt.init ⟨p.1, p.2, .U2, .NORM⟩) &&
  chkTree ⟨p.1, p.2, .U2, .PR_END⟩ 8 (SymSt.init ⟨p.1, p.2, .U2, .PR_END⟩) &&
  chkTree ⟨p.1, p.2, .U2, .P3O⟩ 8 (SymSt.init ⟨p.1, p.2, .U2, .P3O⟩)
private lemma sym_p01 : chkM6 (0, 1) = true := by decide
private lemma sym_p05 : chkM6 (0, 5) = true := by decide
private lemma sym_p10 : chkM6 (1, 0) = true := by decide
private lemma sym_p11 : chkM6 (1, 1) = true := by decide
private lemma sym_p12 : chkM6 (1, 2) = true := by decide
private lemma sym_p13 : chkM6 (1, 3) = true := by decide
private lemma sym_p14 : chkM6 (1, 4) = true := by decide
private lemma sym_p15 : chkM6 (1, 5) = true := by decide
private lemma sym_p21 : chkM6 (2, 1) = true := by decide
private lemma sym_p23 : chkM6 (2, 3) = true := by decide
private lemma sym_p25 : chkM6 (2, 5) = true := by decide
private lemma sym_p31 : chkM6 (3, 1) = true := by decide
private lemma sym_p32 : chkM6 (3, 2) = true := by decide
private lemma sym_p34 : chkM6 (3, 4) = true := by decide
private lemma sym_p35 : chkM6 (3, 5) = true := by decide
private lemma sym_p41 : chkM6 (4, 1) = true := by decide
private lemma sym_p43 : chkM6 (4, 3) = true := by decide
private lemma sym_p45 : chkM6 (4, 5) = true := by decide
private lemma sym_p50 : chkM6 (5, 0) = true := by decide
private lemma sym_p51 : chkM6 (5, 1) = true := by decide
private lemma sym_p52 : chkM6 (5, 2) = true := by decide
private lemma sym_p53 : chkM6 (5, 3) = true := by decide
private lemma sym_p54 : chkM6 (5, 4) = true := by decide
private lemma sym_p55 : chkM6 (5, 5) = true := by decide
private lemma allMod6Pairs_eq :
    allMod6Pairs = [(0, 1), (0, 5), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5),
      (2, 1), (2, 3), (2, 5), (3, 1), (3, 2), (3, 4), (3, 5),
      (4, 1), (4, 3), (4, 5), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5)] := by
  decide
theorem all_sym_trees_ok :
    allTNs.all (fun s0 => chkTree s0 8 (SymSt.init s0)) = true := by
  have hall : allMod6Pairs.all chkM6 = true := by
    rw [allMod6Pairs_eq]
    simp only [List.all_cons, List.all_nil, Bool.and_true,
      sym_p01, sym_p05, sym_p10, sym_p11, sym_p12, sym_p13, sym_p14, sym_p15,
      sym_p21, sym_p23, sym_p25, sym_p31, sym_p32, sym_p34, sym_p35,
      sym_p41, sym_p43, sym_p45, sym_p50, sym_p51, sym_p52, sym_p53, sym_p54, sym_p55]
  rw [List.all_eq_true] at hall ⊢
  intro s0 hs0
  simp only [allTNs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hs0
  rcases hs0 with ⟨p, hp, h⟩
  have hcp := hall p hp
  unfold chkM6 at hcp
  simp only [Bool.and_eq_true] at hcp
  rcases h with rfl | rfl | rfl | rfl
  · exact hcp.1.1.1
  · exact hcp.1.1.2
  · exact hcp.1.2
  · exact hcp.2
lemma rule_PR_END {Y₀ z₀ : ℕ} (hprime : Y₀.Prime) (hgt5 : 5 < Y₀)
    (hstep1_p3 : 3 ∣ Y₀ + 2 * z₀)
    (hq_prime : (lpf (Y₀ + z₀ + (Y₀ + 2 * z₀) / 3)).Prime)
    (hq_ge5 : 5 ≤ lpf (Y₀ + z₀ + (Y₀ + 2 * z₀) / 3))
    (hq_dvd : lpf (Y₀ + z₀ + (Y₀ + 2 * z₀) / 3) ∣ (Y₀ + z₀ + (Y₀ + 2 * z₀) / 3)) :
    7 ≤ lpf (Y₀ + z₀ + (Y₀ + 2 * z₀) / 3) := by
  set q := lpf (Y₀ + z₀ + (Y₀ + 2 * z₀) / 3)
  have hne5 : q ≠ 5 := by
    intro h5
    rw [h5] at hq_dvd
    have hmul : 3 * (Y₀ + z₀ + (Y₀ + 2 * z₀) / 3) = 4 * Y₀ + 5 * z₀ := by
      have hdiv := Nat.mul_div_cancel' hstep1_p3; omega
    have h5d : 5 ∣ 4 * Y₀ + 5 * z₀ := hmul ▸ dvd_mul_of_dvd_right hq_dvd 3
    have h5d4Y : 5 ∣ 4 * Y₀ := (Nat.dvd_add_left ⟨z₀, by ring⟩).1 h5d
    have h5dY : 5 ∣ Y₀ := (Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).1 h5d4Y |>.resolve_left (by decide)
    rcases hprime.eq_one_or_self_of_dvd 5 h5dY with h | h <;> omega
  have hne6 : q ≠ 6 := fun h => by rw [h] at hq_prime; exact absurd hq_prime (by decide)
  omega
lemma p3o_ratio_gap {q₁ q2 : ℕ} (hp1 : q₁.Prime) (h51 : 5 ≤ q₁)
    (hp2 : q2.Prime) (h52 : 5 ≤ q2) (h2lt : q2 < 17) :
    |(1 / 3 : ℝ) * (1 + 8 / (q₁ : ℝ)) * (1 + 4 / (q2 : ℝ)) - 1 / 3| > 3 / 1000 ∧
    |(1 / 3 : ℝ) * (1 + 8 / (q₁ : ℝ)) * (1 + 4 / (q2 : ℝ)) - 1| > 3 / 1000 := by
  have hq2_cases : q2 = 5 ∨ q2 = 7 ∨ q2 = 11 ∨ q2 = 13 := by
    interval_cases q2 <;> simp_all <;> exact absurd hp2 (by decide)
  constructor
  · have h1 : (1 : ℝ) < 1 + 8 / (q₁ : ℝ) := by
      have : (0 : ℝ) < 8 / (q₁ : ℝ) := by positivity
      linarith
    have h2 : (17 / 13 : ℝ) ≤ 1 + 4 / (q2 : ℝ) := by
      rcases hq2_cases with rfl | rfl | rfl | rfl <;> norm_num
    have hgt : (1 / 3 : ℝ) + 3 / 1000 < (1 / 3 : ℝ) * (1 + 8 / (q₁ : ℝ)) * (1 + 4 / (q2 : ℝ)) := by
      nlinarith
    rw [abs_of_pos (by linarith)]; linarith
  · by_cases h1ge : 17 ≤ q₁
    · have h1le : 1 + 8 / (q₁ : ℝ) ≤ 25 / 17 := by
        have : (17 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast h1ge
        have : 8 / (q₁ : ℝ) ≤ 8 / 17 := by gcongr
        linarith
      have h2le : 1 + 4 / (q2 : ℝ) ≤ 9 / 5 := by
        have : (5 : ℝ) ≤ (q2 : ℝ) := by exact_mod_cast h52
        have : 4 / (q2 : ℝ) ≤ 4 / 5 := by gcongr
        linarith
      have hlt : (1 / 3 : ℝ) * (1 + 8 / (q₁ : ℝ)) * (1 + 4 / (q2 : ℝ)) < 1 - 3 / 1000 := by
        have hpos1 : (0 : ℝ) ≤ 1 + 8 / (q₁ : ℝ) := by positivity
        nlinarith
      rw [abs_of_neg (by linarith)]; linarith
    · have hq1_cases : q₁ = 5 ∨ q₁ = 7 ∨ q₁ = 11 ∨ q₁ = 13 := by
        interval_cases q₁ <;> simp_all <;> exact absurd hp1 (by decide)
      rcases hq1_cases with rfl | rfl | rfl | rfl <;>
        rcases hq2_cases with rfl | rfl | rfl | rfl <;> norm_num
lemma rule_P3O {v₁ v₄ q₁ q2 z_p z₁ Y₁ : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hε1000 : ε ≤ 1 / 1000)
    (hp1 : q₁.Prime) (h51 : 5 ≤ q₁) (hp2 : q2.Prime) (h52 : 5 ≤ q2)
    (hv1_pow : ∃ a : ℕ, v₁ = 3 ^ a) (hv4_pow : ∃ c : ℕ, v₄ = 3 ^ c)
    (hY1_eq : (Y₁ : ℝ) = (1 + 8 / (q₁ : ℝ)) * (v₁ : ℝ) - (2 / (q₁ : ℝ)) * (z_p : ℝ))
    (hzp : (z_p : ℝ) ≤ 3 * ε * (v₁ : ℝ)) (hz1 : (z₁ : ℝ) ≤ ε * (Y₁ : ℝ))
    (hv4_eq : (v₄ : ℝ) = (1 / 3 : ℝ) * (1 + 4 / (q2 : ℝ)) * (Y₁ : ℝ) +
      (2 / 3 : ℝ) * (1 + 3 / (q2 : ℝ)) * (z₁ : ℝ)) :
    17 ≤ q2 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨a, rfl⟩ := hv1_pow
  obtain ⟨c, rfl⟩ := hv4_pow
  push_cast at hY1_eq hzp hv4_eq
  have hv1_pos : (0 : ℝ) < (3 ^ a : ℝ) := by positivity
  have hq1_ge : (5 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast h51
  have hq2_ge : (5 : ℝ) ≤ (q2 : ℝ) := by exact_mod_cast h52
  have h8q1 : 8 / (q₁ : ℝ) ≤ 8 / 5 := by gcongr
  have h2q1 : 2 / (q₁ : ℝ) ≤ 2 / 5 := by gcongr
  have h4q2 : 4 / (q2 : ℝ) ≤ 4 / 5 := by gcongr
  have h3q2 : 3 / (q2 : ℝ) ≤ 3 / 5 := by gcongr
  have hY1_le : (Y₁ : ℝ) ≤ (13 / 5 : ℝ) * (3 ^ a : ℝ) := by
    have hnn : 0 ≤ (2 / (q₁ : ℝ)) * (z_p : ℝ) := by positivity
    nlinarith only [hY1_eq, h8q1, hv1_pos, hnn]
  have hz1_le : (z₁ : ℝ) ≤ (13 / 5 : ℝ) * ε * (3 ^ a : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hY1_le hε.le
    linarith only [hz1, h1]
  have hdiff_eq : (3 ^ c : ℝ) - (1 / 3 : ℝ) * (1 + 8 / (q₁ : ℝ)) * (1 + 4 / (q2 : ℝ)) * (3 ^ a : ℝ) =
      -(2 / (3 * (q₁ : ℝ))) * (1 + 4 / (q2 : ℝ)) * (z_p : ℝ) +
      (2 / 3 : ℝ) * (1 + 3 / (q2 : ℝ)) * (z₁ : ℝ) := by
    rw [hv4_eq, hY1_eq]; ring
  have hneg_bd : (2 / (3 * (q₁ : ℝ))) * (1 + 4 / (q2 : ℝ)) * (z_p : ℝ) ≤ 3 * ε * (3 ^ a : ℝ) := by
    have h1 : 2 / (3 * (q₁ : ℝ)) ≤ 2 / 15 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hq1_ge]
    have h2 : (2 / (3 * (q₁ : ℝ))) * (1 + 4 / (q2 : ℝ)) ≤ (2 / 15) * (9 / 5) :=
      mul_le_mul h1 (by linarith only [h4q2]) (by positivity) (by positivity)
    have h3 : (2 / (3 * (q₁ : ℝ))) * (1 + 4 / (q2 : ℝ)) * (z_p : ℝ) ≤ (2 / 15) * (9 / 5) * (3 * ε * (3 ^ a : ℝ)) :=
      mul_le_mul h2 hzp (by positivity) (by positivity)
    have hpos : 0 ≤ ε * (3 ^ a : ℝ) := by positivity
    linarith only [h3, hpos]
  have hpos_bd : (2 / 3 : ℝ) * (1 + 3 / (q2 : ℝ)) * (z₁ : ℝ) ≤ 3 * ε * (3 ^ a : ℝ) := by
    have h1 : (2 / 3 : ℝ) * (1 + 3 / (q2 : ℝ)) ≤ (2 / 3) * (8 / 5) := by linarith only [h3q2]
    have h2 : (2 / 3 : ℝ) * (1 + 3 / (q2 : ℝ)) * (z₁ : ℝ) ≤ (2 / 3) * (8 / 5) * ((13 / 5 : ℝ) * ε * (3 ^ a : ℝ)) :=
      mul_le_mul h1 hz1_le (by positivity) (by positivity)
    have hpos : 0 ≤ ε * (3 ^ a : ℝ) := by positivity
    linarith only [h2, hpos]
  have hdiff_abs : |(3 ^ c : ℝ) / (3 ^ a : ℝ) - (1 / 3 : ℝ) * (1 + 8 / (q₁ : ℝ)) * (1 + 4 / (q2 : ℝ))| ≤ 3 / 1000 := by
    have hdiv : (3 ^ c : ℝ) / (3 ^ a : ℝ) - (1 / 3 : ℝ) * (1 + 8 / (q₁ : ℝ)) * (1 + 4 / (q2 : ℝ)) =
        ((3 ^ c : ℝ) - (1 / 3 : ℝ) * (1 + 8 / (q₁ : ℝ)) * (1 + 4 / (q2 : ℝ)) * (3 ^ a : ℝ)) / (3 ^ a : ℝ) := by
      field_simp
    rw [hdiv, abs_div, abs_of_pos hv1_pos, div_le_iff₀ hv1_pos, abs_le]
    have hneg_nn : 0 ≤ (2 / (3 * (q₁ : ℝ))) * (1 + 4 / (q2 : ℝ)) * (z_p : ℝ) := by positivity
    have hpos_nn : 0 ≤ (2 / 3 : ℝ) * (1 + 3 / (q2 : ℝ)) * (z₁ : ℝ) := by positivity
    have h3e : 3 * ε * (3 ^ a : ℝ) ≤ (3 / 1000 : ℝ) * (3 ^ a : ℝ) := by
      exact mul_le_mul_of_nonneg_right (by linarith only [hε1000]) hv1_pos.le
    constructor <;> linarith only [hdiff_eq, hneg_bd, hpos_bd, hneg_nn, hpos_nn, h3e]
  have hmain_lo : (1 / 3 : ℝ) ≤ (1 / 3 : ℝ) * (1 + 8 / (q₁ : ℝ)) * (1 + 4 / (q2 : ℝ)) := by
    have h1 : 1 ≤ 1 + 8 / (q₁ : ℝ) := by linarith only [show (0 : ℝ) ≤ 8 / (q₁ : ℝ) by positivity]
    have h2 : 1 ≤ 1 + 4 / (q2 : ℝ) := by linarith only [show (0 : ℝ) ≤ 4 / (q2 : ℝ) by positivity]
    nlinarith only [h1, h2]
  have hmain_hi : (1 / 3 : ℝ) * (1 + 8 / (q₁ : ℝ)) * (1 + 4 / (q2 : ℝ)) ≤ 39 / 25 := by
    have h1 : 1 + 8 / (q₁ : ℝ) ≤ 13 / 5 := by linarith only [h8q1]
    have h2 : 1 + 4 / (q2 : ℝ) ≤ 9 / 5 := by linarith only [h4q2]
    have hpos : 0 ≤ 1 + 8 / (q₁ : ℝ) := by positivity
    nlinarith only [h1, h2, hpos]
  have hrat_lo : (1 / 3 : ℝ) - 3 / 1000 ≤ (3 ^ c : ℝ) / (3 ^ a : ℝ) := by
    linarith [(abs_le.1 hdiff_abs).1]
  have hrat_hi : (3 ^ c : ℝ) / (3 ^ a : ℝ) ≤ 39 / 25 + 3 / 1000 := by
    linarith [(abs_le.1 hdiff_abs).2]
  have hcases : (3 ^ c : ℝ) / (3 ^ a : ℝ) = 1 / 3 ∨ (3 ^ c : ℝ) / (3 ^ a : ℝ) = 1 := by
    by_cases hca : c = a
    · right; subst hca; exact div_self hv1_pos.ne'
    · by_cases hlt_ca : c < a
      · have hle : c + 1 ≤ a := hlt_ca
        by_cases h1 : c + 1 = a
        · left; subst h1; rw [pow_succ]; field_simp
        · have hge2 : c + 2 ≤ a := by omega
          have hpow : (3 ^ (c + 2) : ℝ) ≤ (3 ^ a : ℝ) := by
            exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 3) hge2
          have hle9 : (3 ^ c : ℝ) / (3 ^ a : ℝ) ≤ 1 / 9 := by
            rw [div_le_iff₀ hv1_pos]
            have : (3 ^ (c + 2) : ℝ) = 9 * (3 ^ c : ℝ) := by rw [pow_add]; norm_num; ring
            linarith
          linarith
      · have hge1 : a + 1 ≤ c := by omega
        have hpow : (3 ^ (a + 1) : ℝ) ≤ (3 ^ c : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 3) hge1
        have hge3 : 3 ≤ (3 ^ c : ℝ) / (3 ^ a : ℝ) := by
          rw [le_div_iff₀ hv1_pos]
          have : (3 ^ (a + 1) : ℝ) = 3 * (3 ^ a : ℝ) := by rw [pow_succ]; ring
          linarith
        linarith
  obtain ⟨hg1, hg2⟩ := p3o_ratio_gap hp1 h51 hp2 h52 hlt
  rcases hcases with heq | heq
  · rw [heq, abs_sub_comm] at hdiff_abs; linarith
  · rw [heq, abs_sub_comm] at hdiff_abs; linarith
structure P2Spec (s0 : TNode) (st : SymSt) (sa sb : Poly2) : Prop where
  nv_le1 : st.nv ≤ 1
  sa_noU1 : sa.noU1 = true
  sb_noU1 : sb.noU1 = true
  ya_noU1 : st.ya.noU1 = true
  yb_noU1 : st.yb.noU1 = true
  xa_noU1 : st.xa.noU1 = true
  xb_noU1 : st.xb.noU1 = true
  den_pos : 0 < sa.c0 ∨ (0 < sa.c1 ∧ st.ya.c0 = 0)
  inc : st.ya.c0 * sa.c1 ≤ st.ya.c1 * sa.c0
  alpha_le2 : (if sa.c0 == 0 then st.ya.c1 else st.ya.c0 * st.q0 + st.ya.c1) ≤
      2 * (if sa.c0 == 0 then sa.c1 else sa.c0 * st.q0 + sa.c1)
  sa_le4 : sa.evalCapNum st.q0 1 ≤ 4 * 18 * st.q0
  sb_ge1 : 18 ≤ sb.c0
  sb_le7 : sb.evalCapNum st.q0 1 ≤ 7 * 18 * st.q0
  sa_le_mAny : sa.evalCapNum st.q0 1 * 315 ≤ mAnyNum s0 * 18 * st.q0
  beta_sign :
    let k0 : ℤ := (st.yb.c0 : ℤ) * sa.c0 - (st.ya.c0 : ℤ) * sb.c0
    let k1 : ℤ := (st.yb.c0 : ℤ) * sa.c1 + (st.yb.c1 : ℤ) * sa.c0 -
                  (st.ya.c0 : ℤ) * sb.c1 - (st.ya.c1 : ℤ) * sb.c0
    let k2 : ℤ := (st.yb.c1 : ℤ) * sa.c1 - (st.ya.c1 : ℤ) * sb.c1
    (0 ≤ k0 ∧ 0 ≤ k1 ∧ 0 ≤ k2) ∨ (k0 ≤ 0 ∧ k1 ≤ 0 ∧ k2 ≤ 0 ∧ (k0 < 0 ∨ k1 < 0 ∨ k2 < 0))
  beta_bd :
    let k0 : ℤ := (st.yb.c0 : ℤ) * sa.c0 - (st.ya.c0 : ℤ) * sb.c0
    let k1 : ℤ := (st.yb.c0 : ℤ) * sa.c1 + (st.yb.c1 : ℤ) * sa.c0 -
                  (st.ya.c0 : ℤ) * sb.c1 - (st.ya.c1 : ℤ) * sb.c0
    let k2 : ℤ := (st.yb.c1 : ℤ) * sa.c1 - (st.ya.c1 : ℤ) * sb.c1
    if sa.c0 = 0 then k0 = 0 ∧ k1.natAbs * st.q0 + k2.natAbs ≤ 3 * sa.c1 * st.q0 * 18
    else k0.natAbs * st.q0 * st.q0 + k1.natAbs * st.q0 + k2.natAbs ≤ 3 * sa.c0 * st.q0 * st.q0 * 18
  b4_ls : isLS s0 = true → 2 * sa.evalCapNum st.q0 1 * 100 < 198 * 3 * 18 * st.q0
  b4_m1 : isLM1 s0 = true →
      14 * sa.evalCapNum st.q0 1 * 100 < 198 * 9 * 18 * st.q0 ∨ sa = ⟨24, 0, 0, 0⟩
  b4_m2p3o : isLM2O s0 = true →
      10 * sa.evalCapNum st.q0 1 * 100 < 198 * 9 * 18 * st.q0 ∨ sa = ⟨36, 0, 0, 0⟩
  b4_m2pr : isLM2R s0 = true →
      238 * sa.evalCapNum st.q0 1 * 100 < 198 * 225 * 18 * st.q0 ∨ sa = ⟨36, 0, 0, 0⟩
  neg_filter :
    let k0 : ℤ := (st.yb.c0 : ℤ) * sa.c0 - (st.ya.c0 : ℤ) * sb.c0
    let k1 : ℤ := (st.yb.c0 : ℤ) * sa.c1 + (st.yb.c1 : ℤ) * sa.c0 -
                  (st.ya.c0 : ℤ) * sb.c1 - (st.ya.c1 : ℤ) * sb.c0
    let k2 : ℤ := (st.yb.c1 : ℤ) * sa.c1 - (st.ya.c1 : ℤ) * sb.c1
    (k0 ≤ 0 ∧ k1 ≤ 0 ∧ k2 ≤ 0 ∧ (k0 < 0 ∨ k1 < 0 ∨ k2 < 0)) →
    ∀ sp ∈ ibEdges st.cur,
      let spN := nxtT st sp
      let alphaNum := if sa.c0 == 0 then st.ya.c1 else st.ya.c0 * st.q0 + st.ya.c1
      let alphaDen := if sa.c0 == 0 then sa.c1 else sa.c0 * st.q0 + sa.c1
      alphaNum * mAnyNum spN * 100 < 198 * alphaDen * 315 ∨
      (isS12 s0 = true ∧ alphaNum * mAnyNum spN ≤ 4 * alphaDen * 315) ∨
      (isLS spN = true ∧ sa.c1 = 0 ∧ st.ya.c1 = 0 ∧ 3 * st.ya.c0 = 2 * sa.c0)
  no_s12 : ∀ sp ∈ ibEdges st.cur, isS12 (nxtT st sp) = false
lemma chkP2Sp {s0 : TNode} {st : SymSt} {sa sb : Poly2}
    (h : chkP2 s0 st sa sb = true) : P2Spec s0 st sa sb := by
  unfold chkP2 at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩
  refine ⟨of_decide_eq_true h1, h2, h3, h4, h5, h6, h7, ?_, of_decide_eq_true h9, of_decide_eq_true h10,
    of_decide_eq_true h11, of_decide_eq_true h12, of_decide_eq_true h13, of_decide_eq_true h14, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h8; exact h8
  · simp only [Bool.or_eq_true, decide_eq_true_eq] at h15; exact h15
  · split_ifs with h0
    · have hb : (sa.c0 == 0) = true := beq_iff_eq.2 h0
      rw [if_pos hb] at h16; exact of_decide_eq_true h16
    · have hb : (sa.c0 == 0) = false := beq_false_of_ne h0
      rw [if_neg (by simp [hb])] at h16; exact of_decide_eq_true h16
  · intro hls; rcases h17 with ⟨⟨⟨ha, _⟩, _⟩, _⟩; rw [if_pos hls] at ha; exact of_decide_eq_true ha
  · intro hm1; rcases h17 with ⟨⟨⟨_, hb⟩, _⟩, _⟩; rw [if_pos hm1] at hb
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hb; exact hb
  · intro hm2; rcases h17 with ⟨⟨_, hc⟩, _⟩; rw [if_pos hm2] at hc
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hc; exact hc
  · intro hm3; rcases h17 with ⟨_, hd⟩; rw [if_pos hm3] at hd
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hd; exact hd
  · dsimp only
    intro hneg sp hsp
    rw [if_pos (decide_eq_true hneg), List.all_eq_true] at h18
    have hsp' := h18 sp hsp
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hsp'
    rcases hsp' with (ha | hb) | ⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩
    · exact Or.inl ha
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr ⟨hc1, beq_iff_eq.1 hc2, beq_iff_eq.1 hc3, beq_iff_eq.1 hc4⟩)
  · intro sp hsp
    rw [List.all_eq_true] at h19
    have hsp' := h19 sp hsp
    unfold isS12 nxtT; dsimp only
    rw [Bool.not_eq_true'] at hsp'
    exact hsp'
structure NP2Spec (s0 : TNode) (st : SymSt) : Prop where
  yb_le :
    let (eq0, eq1) := effCaps s0 st
    st.yb.evalCapNum eq0 eq1 * 5 ≤ 27 * 18 * eq0 * eq1
  edge : ∀ sp ∈ ibEdges st.cur,
    let (eq0, eq1) := effCaps s0 st
    let yaC := st.ya.evalCapNum eq0 eq1
    let ybC := st.yb.evalCapNum eq0 eq1
    let spN := nxtT st sp
    (1000 * yaC + ybC) * lyapV spN * 100 ≤ 99 * lyapV s0 * 1000 * 18 * eq0 * eq1 ∧
    yaC * mAnyNum spN ≤ mAnyNum s0 * 18 * eq0 * eq1 ∧
    isS12 spN = false ∧
    (isLS s0 = true →
      2 * yaC * mAnyNum spN * 100 < 198 * 3 * 315 * 18 * eq0 * eq1 ∨
      (isLM1 spN = true ∧ st.ya = ⟨42, 0, 0, 0⟩)) ∧
    (isLM1 s0 = true →
      14 * yaC * mAnyNum spN * 100 < 198 * 9 * 315 * 18 * eq0 * eq1 ∨
      (isLM2O spN = true ∧ st.ya = ⟨6, 48, 0, 0⟩ ∧ eq0 = 7) ∨
      (isLM2R spN = true ∧ st.ya = ⟨0, 18, 36, 36⟩ ∧ eq0 = 5 ∧ eq1 = 5)) ∧
    (isLM2O s0 = true →
      10 * yaC * mAnyNum spN * 100 < 198 * 9 * 315 * 18 * eq0 * eq1) ∧
    (isLM2R s0 = true →
      238 * yaC * mAnyNum spN * 100 < 198 * 225 * 315 * 18 * eq0 * eq1 ∨
      (isLS spN = true ∧ st.ya = ⟨6, 24, 0, 0⟩ ∧ eq0 = 5))
lemma chkNP2Sp {s0 : TNode} {st : SymSt}
    (hne : st.path.isEmpty = false) (h : chkNP2 s0 st = true) : NP2Spec s0 st := by
  unfold chkNP2 at h
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨of_decide_eq_true h.1, fun sp hsp => ?_⟩
  have he := h.2 sp hsp
  rcases he with ⟨⟨⟨hly, hmA⟩, hns⟩, ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4⟩⟩
  refine ⟨of_decide_eq_true hly, of_decide_eq_true hmA, ?_, ?_, ?_, ?_, ?_⟩
  · unfold isS12 nxtT; dsimp only; rw [Bool.not_eq_true'] at hns; exact hns
  · intro hls; rw [if_pos hls] at hb1
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb1; exact hb1
  · intro hm1; rw [if_pos hm1] at hb2
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb2
    rcases hb2 with (ha | ⟨⟨hb, hc⟩, hd⟩) | ⟨⟨⟨he1, he2⟩, he3⟩, he4⟩
    · exact Or.inl ha
    · exact Or.inr (Or.inl ⟨hb, hc, hd⟩)
    · exact Or.inr (Or.inr ⟨he1, he2, he3, he4⟩)
  · intro hm2; rw [if_pos hm2] at hb3; exact of_decide_eq_true hb3
  · intro hm3; rw [if_pos hm3] at hb4
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb4
    rcases hb4 with ha | ⟨⟨hb, hc⟩, hd⟩
    · exact Or.inl ha
    · exact Or.inr ⟨hb, hc, hd⟩
structure SymSpec (s0 : TNode) (st : SymSt) : Prop where
  nv_le2 : st.nv ≤ 2
  q0_pos : 0 < st.q0
  q1_pos : 0 < st.q1
  x_cap : (st.xa.evalCapNum st.q0 st.q1 + st.xb.evalCapNum st.q0 st.q1) * 6 ≤ 71 * 18 * st.q0 * st.q1
  y_cap : (st.ya.evalCapNum st.q0 st.q1 + st.yb.evalCapNum st.q0 st.q1) * 6 ≤ 71 * 18 * st.q0 * st.q1
  s_cap : ((st.xa.add st.xb).add (st.ya.add st.yb)).evalCapNum st.q0 st.q1 * 3 ≤ 52 * 18 * st.q0 * st.q1
  nonP2 : st.p2Data = none → st.path.isEmpty = false → NP2Spec s0 st
  p2 : ∀ sa sb, st.p2Data = some (sa, sb) → P2Spec s0 st sa sb
lemma chkNdSp {s0 : TNode} {st : SymSt} (h : chkNode s0 st = true) :
    SymSpec s0 st := by
  unfold chkNode at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  have h1' := of_decide_eq_true h1
  refine ⟨h1'.1, h1'.2.1, h1'.2.2, of_decide_eq_true h2, of_decide_eq_true h3, of_decide_eq_true h4, ?_, ?_⟩
  · intro hnone hne; rw [hnone] at h5; exact chkNP2Sp hne h5
  · intro sa sb hsome; rw [hsome] at h5; exact chkP2Sp h5
def TagInv (ε : ℝ) (Y₀ z₀ : ℕ) : TTag → Prop
  | .NORM => True
  | .PR_END => Y₀.Prime ∧ 5 < Y₀
  | .P3O => Y₀.Prime ∧ 5 < Y₀ ∧ ((z₀ : ℝ) ≤ ε * (Y₀ : ℝ) →
      ∃ (a q₁ z_p : ℕ), q₁.Prime ∧ 5 ≤ q₁ ∧
        (Y₀ : ℝ) = (1 + 8 / (q₁ : ℝ)) * (3 ^ a : ℝ) - (2 / (q₁ : ℝ)) * (z_p : ℝ) ∧
        (z_p : ℝ) ≤ 3 * ε * (3 ^ a : ℝ))
noncomputable def exSym (a b K0 N₁ : ℕ) (s0 : TNode) (start : ℕ) :
    ℕ → SymSt × ℝ × ℝ
  | 0 => (SymSt.init s0, 0, 0)
  | r + 1 =>
    let (st, u0, u1) := exSym a b K0 N₁ s0 start r
    let idx := start + r
    let lbl := orbK a b K0 N₁ idx
    let sp := orbA a b K0 N₁ (idx + 1)
    let st' := stepSym s0 st sp lbl
    let s := sumAt a b (N₁ + idx)
    let u := (1 : ℝ) / (lpf s : ℝ)
    let u₀' := if lbl = .pq ∧ st.nv = 0 then u else u0
    let u₁' := if lbl = .pq ∧ st.nv = 1 then u else u1
    (st', u₀', u₁')
lemma checkSymTree_step {s0 : TNode} {fuel : ℕ} {st : SymSt}
    (h : chkTree s0 (fuel + 1) st = true) {e : ASt × SKind}
    (he : e ∈ nonIbEdges st.cur) :
    chkNode s0 st = true ∧ checkTransitionOk st e.2 = true ∧
    chkTree s0 fuel (stepSym s0 st e.1 e.2) = true := by
  unfold chkTree at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨h.1, (h.2 e he).1, (h.2 e he).2⟩
lemma chkTrNd {s0 : TNode} {fuel : ℕ} {st : SymSt}
    (h : chkTree s0 fuel st = true) : chkNode s0 st = true := by
  cases fuel <;> (unfold chkTree at h; simp only [Bool.and_eq_true] at h; exact h.1)
structure ExInv (a b K0 N₁ : ℕ) (s0 : TNode) (start r : ℕ) : Prop where
  cur_eq : (exSym a b K0 N₁ s0 start r).1.cur = orbA a b K0 N₁ (start + r)
  path_len : (exSym a b K0 N₁ s0 start r).1.path.length = r
  tree_ok : chkTree s0 (8 - r) (exSym a b K0 N₁ s0 start r).1 = true
  u0_nonneg : 0 ≤ (exSym a b K0 N₁ s0 start r).2.1
  u0_le : (exSym a b K0 N₁ s0 start r).2.1 ≤ 1 / ((exSym a b K0 N₁ s0 start r).1.q0 : ℝ)
  u1_nonneg : 0 ≤ (exSym a b K0 N₁ s0 start r).2.2
  u1_le : (exSym a b K0 N₁ s0 start r).2.2 ≤ 1 / ((exSym a b K0 N₁ s0 start r).1.q1 : ℝ)
  nv0 : (exSym a b K0 N₁ s0 start r).1.nv = 0 →
    (exSym a b K0 N₁ s0 start r).2.1 = 0 ∧ (exSym a b K0 N₁ s0 start r).2.2 = 0 ∧
    (exSym a b K0 N₁ s0 start r).1.xa.isConst = true ∧ (exSym a b K0 N₁ s0 start r).1.xb.isConst = true ∧
    (exSym a b K0 N₁ s0 start r).1.ya.isConst = true ∧ (exSym a b K0 N₁ s0 start r).1.yb.isConst = true ∧
    ∀ sa sb, (exSym a b K0 N₁ s0 start r).1.p2Data = some (sa, sb) →
      sa.isConst = true ∧ sb.isConst = true
  nv1 : (exSym a b K0 N₁ s0 start r).1.nv = 1 →
    (exSym a b K0 N₁ s0 start r).2.2 = 0 ∧
    (exSym a b K0 N₁ s0 start r).1.xa.noU1 = true ∧ (exSym a b K0 N₁ s0 start r).1.xb.noU1 = true ∧
    (exSym a b K0 N₁ s0 start r).1.ya.noU1 = true ∧ (exSym a b K0 N₁ s0 start r).1.yb.noU1 = true ∧
    ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ (exSym a b K0 N₁ s0 start r).1.q0 ≤ q ∧
      (exSym a b K0 N₁ s0 start r).2.1 = 1 / (q : ℝ)
  nv2 : (exSym a b K0 N₁ s0 start r).1.nv = 2 →
    ∃ q₀ q₁ : ℕ, q₀.Prime ∧ q₁.Prime ∧ 5 ≤ q₀ ∧ 5 ≤ q₁ ∧
      (exSym a b K0 N₁ s0 start r).1.q0 ≤ q₀ ∧ (exSym a b K0 N₁ s0 start r).1.q1 ≤ q₁ ∧
      (exSym a b K0 N₁ s0 start r).2.1 = 1 / (q₀ : ℝ) ∧
      (exSym a b K0 N₁ s0 start r).2.2 = 1 / (q₁ : ℝ)
  x_eq : (term a b (N₁ + start + r) : ℝ) =
    (exSym a b K0 N₁ s0 start r).1.xa.evalR (exSym a b K0 N₁ s0 start r).2.1 (exSym a b K0 N₁ s0 start r).2.2 *
      (term a b (N₁ + start) : ℝ) +
    (exSym a b K0 N₁ s0 start r).1.xb.evalR (exSym a b K0 N₁ s0 start r).2.1 (exSym a b K0 N₁ s0 start r).2.2 *
      (term a b (N₁ + start + 1) : ℝ)
  y_eq : (term a b (N₁ + start + r + 1) : ℝ) =
    (exSym a b K0 N₁ s0 start r).1.ya.evalR (exSym a b K0 N₁ s0 start r).2.1 (exSym a b K0 N₁ s0 start r).2.2 *
      (term a b (N₁ + start) : ℝ) +
    (exSym a b K0 N₁ s0 start r).1.yb.evalR (exSym a b K0 N₁ s0 start r).2.1 (exSym a b K0 N₁ s0 start r).2.2 *
      (term a b (N₁ + start + 1) : ℝ)
  p2_eq : ∀ sa sb, (exSym a b K0 N₁ s0 start r).1.p2Data = some (sa, sb) →
    ∃ m : ℕ, 2 ≤ m ∧ ((2 ^ m : ℕ) : ℝ) =
      sa.evalR (exSym a b K0 N₁ s0 start r).2.1 (exSym a b K0 N₁ s0 start r).2.2 * (term a b (N₁ + start) : ℝ) +
      sb.evalR (exSym a b K0 N₁ s0 start r).2.1 (exSym a b K0 N₁ s0 start r).2.2 * (term a b (N₁ + start + 1) : ℝ)
lemma exSnd {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ} (hK0 : 5 ≤ K0) (hN1 : orb.N₀ ≤ N₁)
    (hno : NoU0Sm a b K0 N₁)
    {ε : ℝ} (hε : 0 < ε) (hε1000 : ε ≤ 1 / 1000)
    {start : ℕ} {s0 : TNode}
    (hs0_valid : valT s0 = true)
    (hs0_auto : orbA a b K0 N₁ start = s0.toAuto)
    (htag : TagInv ε (term a b (N₁ + start)) (term a b (N₁ + start + 1)) s0.tag)
    {r : ℕ} (hr8 : r ≤ 8)
    (hnib : ∀ i < r, orbK a b K0 N₁ (start + i) ≠ .Ib) :
    ExInv a b K0 N₁ s0 start r := by
  have htr := orbit_track orb hK0 hN1 hno
  have hadd_const : ∀ {A B : Poly2}, A.isConst = true → B.isConst = true → (A.add B).isConst = true := by
    intro A B hA hB; unfold Poly2.isConst Poly2.add at *; simp only [Bool.and_eq_true, beq_iff_eq] at *; omega
  have hdiv2_const : ∀ {A : Poly2}, A.isConst = true → A.div2.isConst = true := by
    intro A hA; unfold Poly2.isConst Poly2.div2 at *; simp only [Bool.and_eq_true, beq_iff_eq] at *; omega
  have hdiv3_const : ∀ {A : Poly2}, A.isConst = true → A.div3.isConst = true := by
    intro A hA; unfold Poly2.isConst Poly2.div3 at *; simp only [Bool.and_eq_true, beq_iff_eq] at *; omega
  have hadd_noU1 : ∀ {A B : Poly2}, A.noU1 = true → B.noU1 = true → (A.add B).noU1 = true := by
    intro A B hA hB; unfold Poly2.noU1 Poly2.add at *; simp only [Bool.and_eq_true, beq_iff_eq] at *; omega
  have hdiv2_noU1 : ∀ {A : Poly2}, A.noU1 = true → A.div2.noU1 = true := by
    intro A hA; unfold Poly2.noU1 Poly2.div2 at *; simp only [Bool.and_eq_true, beq_iff_eq] at *; omega
  have hdiv3_noU1 : ∀ {A : Poly2}, A.noU1 = true → A.div3.noU1 = true := by
    intro A hA; unfold Poly2.noU1 Poly2.div3 at *; simp only [Bool.and_eq_true, beq_iff_eq] at *; omega
  have hconst_noU1 : ∀ {A : Poly2}, A.isConst = true → A.noU1 = true := by
    intro A hA; unfold Poly2.isConst Poly2.noU1 at *; simp only [Bool.and_eq_true, beq_iff_eq] at *; omega
  have hmulVar0_noU1 : ∀ {A : Poly2}, A.isConst = true → (A.mulVar 0).noU1 = true := by
    intro A _; rfl
  induction r with
  | zero =>
    have htree0 : chkTree s0 8 (SymSt.init s0) = true :=
      List.all_eq_true.1 all_sym_trees_ok s0 ((memTNs s0).2 hs0_valid)
    refine ⟨?_, rfl, htree0, le_refl 0, by norm_num [exSym, SymSt.init], le_refl 0, by norm_num [exSym, SymSt.init],
      fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ h => by cases h⟩,
      fun h => by simp [exSym, SymSt.init] at h, fun h => by simp [exSym, SymSt.init] at h,
      ?_, ?_, fun _ _ h => by cases h⟩
    · simp [exSym, SymSt.init, hs0_auto]
    · simp [exSym, SymSt.init, Poly2.evalR_one, Poly2.evalR_zero]
    · simp [exSym, SymSt.init, Poly2.evalR_one, Poly2.evalR_zero]
  | succ r ih =>
    have hih := ih (by omega) (fun i hi => hnib i (by omega))
    set res := exSym a b K0 N₁ s0 start r
    set st := res.1
    set u0 := res.2.1
    set u1 := res.2.2
    set idx := start + r
    set lbl := orbK a b K0 N₁ idx
    set sp := orbA a b K0 N₁ (idx + 1)
    have hnib_r : lbl ≠ .Ib := hnib r (by omega)
    have hedge : (sp, lbl) ∈ nonIbEdges st.cur := hih.cur_eq ▸ (htr idx).2.2.2 hnib_r
    have hfuel : 8 - r = (8 - (r + 1)) + 1 := by omega
    have htree := hih.tree_ok
    rw [hfuel] at htree
    obtain ⟨hnode, htok, htree'⟩ := checkSymTree_step htree hedge
    have hX_ge2 : 2 ≤ term a b (N₁ + idx) := term_ge_two a b orb.ha orb.hb _ (by have := orb.hN₀; omega)
    have hY_ge2 : 2 ≤ term a b (N₁ + idx + 1) := term_ge_two a b orb.ha orb.hb _ (by have := orb.hN₀; omega)
    have hs_ge4 : 4 ≤ sumAt a b (N₁ + idx) := by unfold sumAt; omega
    have hnext_sum : (sumAt a b (N₁ + idx) : ℝ) =
        (st.xa.add st.ya).evalR u0 u1 * (term a b (N₁ + start) : ℝ) +
        (st.xb.add st.yb).evalR u0 u1 * (term a b (N₁ + start + 1) : ℝ) := by
      unfold sumAt; push_cast
      rw [show N₁ + idx = N₁ + start + r by omega, show N₁ + start + r + 1 = N₁ + start + r + 1 from rfl,
          hih.x_eq, hih.y_eq, Poly2.evalR_add, Poly2.evalR_add]
      ring
    have hidx1 : N₁ + start + (r + 1) = N₁ + start + r + 1 := by omega
    have hidx2 : N₁ + start + (r + 1) + 1 = N₁ + idx + 2 := by omega
    have hlbl_def : orbK a b K0 N₁ (start + r) = classifyStep K0 (term a b (N₁ + idx)) (term a b (N₁ + idx + 1)) := rfl
    cases hlbl : orbK a b K0 N₁ (start + r) with
    | Ib => exact absurd hlbl hnib_r
    | pr =>
      dsimp only [sp, lbl, idx] at htree'; rw [hlbl] at htree'
      have hpr : (sumAt a b (N₁ + idx)).Prime := by
        rw [hlbl] at hlbl_def; dsimp only [classifyStep] at hlbl_def
        by_contra hnp; unfold sumAt at hnp; rw [if_neg hnp] at hlbl_def
        split_ifs at hlbl_def <;> cases hlbl_def
      have ht2 : term a b (N₁ + idx + 2) = sumAt a b (N₁ + idx) := by
        rw [term_add_two, reduceSum_prime_eq hpr]
      refine ⟨by simp only [exSym, stepSym, hlbl, Nat.add_assoc],
        by simp only [exSym, stepSym, hlbl, List.length_append, List.length_singleton, hih.path_len],
        by simpa only [exSym, hlbl] using htree',
        by simpa only [exSym, hlbl, reduceCtorEq, false_and, ↓reduceIte] using hih.u0_nonneg,
        by simpa only [exSym, stepSym, hlbl, reduceCtorEq, false_and, ↓reduceIte] using hih.u0_le,
        by simpa only [exSym, hlbl, reduceCtorEq, false_and, ↓reduceIte] using hih.u1_nonneg,
        by simpa only [exSym, stepSym, hlbl, reduceCtorEq, false_and, ↓reduceIte] using hih.u1_le,
        ?_, ?_, by simpa only [exSym, stepSym, hlbl, reduceCtorEq, false_and, ↓reduceIte] using hih.nv2,
        ?_, ?_, by simpa only [exSym, stepSym, hlbl, reduceCtorEq, false_and, ↓reduceIte] using hih.p2_eq⟩
      · intro h0
        obtain ⟨h1, h2, hxa, hxb, hya, hyb, hp2c⟩ := hih.nv0 (by simpa only [exSym, stepSym, hlbl] using h0)
        simpa only [exSym, stepSym, hlbl, reduceCtorEq, false_and, ↓reduceIte] using ⟨h1, h2, hya, hyb, hadd_const hxa hya, hadd_const hxb hyb, hp2c⟩
      · intro h1
        obtain ⟨hu10, hxa, hxb, hya, hyb, hq⟩ := hih.nv1 (by simpa only [exSym, stepSym, hlbl] using h1)
        simpa only [exSym, stepSym, hlbl, reduceCtorEq, false_and, ↓reduceIte] using ⟨hu10, hya, hyb, hadd_noU1 hxa hya, hadd_noU1 hxb hyb, hq⟩
      · simpa only [exSym, stepSym, hlbl, reduceCtorEq, false_and, ↓reduceIte, hidx1] using hih.y_eq
      · rw [hidx2, ht2]; simpa only [exSym, stepSym, hlbl, reduceCtorEq, false_and, ↓reduceIte] using hnext_sum
    | p2 =>
      dsimp only [sp, lbl, idx] at htree'; rw [hlbl] at htree'
      have hcond : ¬ (sumAt a b (N₁ + idx)).Prime ∧ lpf (sumAt a b (N₁ + idx)) = 2 := by
        rw [hlbl] at hlbl_def; dsimp only [classifyStep] at hlbl_def
        split_ifs at hlbl_def with h1 h2 h3 h4 h5
        all_goals try cases hlbl_def
        exact ⟨h1, h3⟩
      have hmul : term a b (N₁ + idx + 2) * 2 = sumAt a b (N₁ + idx) := by
        rw [term_add_two, ← hcond.2]; exact redMulLpf (by omega) hcond.1
      have hdiv2 : (term a b (N₁ + idx + 2) : ℝ) = (sumAt a b (N₁ + idx) : ℝ) / 2 := by
        have : (term a b (N₁ + idx + 2) : ℝ) * 2 = (sumAt a b (N₁ + idx) : ℝ) := by exact_mod_cast hmul
        linarith
      obtain ⟨m, hm2, hpow2⟩ := pow_two_of_lpf_eq_two (by omega) hcond.1 hcond.2
      unfold checkTransitionOk at htok; dsimp only [lbl, idx] at htok; rw [hlbl] at htok
      simp only [Bool.and_eq_true] at htok
      refine ⟨by simp only [exSym, stepSym, hlbl, Nat.add_assoc],
        by simp only [exSym, stepSym, hlbl, List.length_append, List.length_singleton, hih.path_len],
        by simpa only [exSym, hlbl] using htree',
        by simpa only [exSym, hlbl, reduceCtorEq, false_and, ↓reduceIte] using hih.u0_nonneg,
        by simpa only [exSym, stepSym, hlbl, reduceCtorEq, false_and, ↓reduceIte] using hih.u0_le,
        by simpa only [exSym, hlbl, reduceCtorEq, false_and, ↓reduceIte] using hih.u1_nonneg,
        by simpa only [exSym, stepSym, hlbl, reduceCtorEq, false_and, ↓reduceIte] using hih.u1_le,
        ?_, ?_, by simpa only [exSym, stepSym, hlbl, reduceCtorEq, false_and, ↓reduceIte] using hih.nv2, ?_, ?_, ?_⟩
      · intro h0
        obtain ⟨h1, h2, hxa, hxb, hya, hyb, _⟩ := hih.nv0 (by simpa only [exSym, stepSym, hlbl] using h0)
        simp only [exSym, stepSym, hlbl, reduceCtorEq, ↓reduceIte, false_and]
        refine ⟨h1, h2, hya, hyb, hdiv2_const (hadd_const hxa hya), hdiv2_const (hadd_const hxb hyb), ?_⟩
        intro sa sb hsome
        simp only [Option.some.injEq, Prod.mk.injEq] at hsome
        rcases hsome with ⟨rfl, rfl⟩
        exact ⟨hadd_const hxa hya, hadd_const hxb hyb⟩
      · intro h1
        obtain ⟨hu10, hxa, hxb, hya, hyb, hq⟩ := hih.nv1 (by simpa only [exSym, stepSym, hlbl] using h1)
        simpa only [exSym, stepSym, hlbl, reduceCtorEq, false_and, ↓reduceIte] using ⟨hu10, hya, hyb, hdiv2_noU1 (hadd_noU1 hxa hya), hdiv2_noU1 (hadd_noU1 hxb hyb), hq⟩
      · simpa only [exSym, stepSym, hlbl, reduceCtorEq, false_and, ↓reduceIte, hidx1] using hih.y_eq
      · rw [hidx2, hdiv2, hnext_sum]
        simp only [exSym, stepSym, hlbl, reduceCtorEq, false_and, ↓reduceIte, Poly2.evalR_div2 htok.1.2, Poly2.evalR_div2 htok.2]
        ring
      · intro sa sb hsome
        simp only [exSym, stepSym, hlbl, reduceCtorEq, false_and, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome ⊢
        rcases hsome with ⟨rfl, rfl⟩
        exact ⟨m, hm2, by rw [← hpow2]; exact hnext_sum⟩
    | p3_odd =>
      dsimp only [sp, lbl, idx] at htree'; rw [hlbl] at htree'
      have hcond : ¬ (sumAt a b (N₁ + idx)).Prime ∧ lpf (sumAt a b (N₁ + idx)) = 3 := by
        rw [hlbl] at hlbl_def; dsimp only [classifyStep] at hlbl_def
        split_ifs at hlbl_def with h1 h2 h3 h4 h5
        all_goals try cases hlbl_def
        exact ⟨h1, h4⟩
      have hmul : term a b (N₁ + idx + 2) * 3 = sumAt a b (N₁ + idx) := by
        rw [term_add_two, ← hcond.2]; exact redMulLpf (by omega) hcond.1
      have hdiv3 : (term a b (N₁ + idx + 2) : ℝ) = (sumAt a b (N₁ + idx) : ℝ) / 3 := by
        have : (term a b (N₁ + idx + 2) : ℝ) * 3 = (sumAt a b (N₁ + idx) : ℝ) := by exact_mod_cast hmul
        linarith
      unfold checkTransitionOk at htok; dsimp only [lbl, idx] at htok; rw [hlbl] at htok
      simp only [Bool.and_eq_true] at htok
      refine ⟨by simp only [exSym, stepSym, hlbl, Nat.add_assoc],
        by simp only [exSym, stepSym, hlbl, List.length_append, List.length_singleton, hih.path_len],
        by simpa only [exSym, hlbl] using htree',
        by simpa only [exSym, hlbl, reduceCtorEq, false_and, ↓reduceIte] using hih.u0_nonneg,
        by simpa only [exSym, stepSym, hlbl, reduceCtorEq, false_and, ↓reduceIte] using hih.u0_le,
        by simpa only [exSym, hlbl, reduceCtorEq, false_and, ↓reduceIte] using hih.u1_nonneg,
        by simpa only [exSym, stepSym, hlbl, reduceCtorEq, false_and, ↓reduceIte] using hih.u1_le,
        ?_, ?_, by simpa only [exSym, stepSym, hlbl, reduceCtorEq, false_and, ↓reduceIte] using hih.nv2,
        ?_, ?_, by simpa only [exSym, stepSym, hlbl, reduceCtorEq, false_and, ↓reduceIte] using hih.p2_eq⟩
      · intro h0
        obtain ⟨h1, h2, hxa, hxb, hya, hyb, hp2c⟩ := hih.nv0 (by simpa only [exSym, stepSym, hlbl] using h0)
        simpa only [exSym, stepSym, hlbl, reduceCtorEq, false_and, ↓reduceIte] using ⟨h1, h2, hya, hyb, hdiv3_const (hadd_const hxa hya), hdiv3_const (hadd_const hxb hyb), hp2c⟩
      · intro h1
        obtain ⟨hu10, hxa, hxb, hya, hyb, hq⟩ := hih.nv1 (by simpa only [exSym, stepSym, hlbl] using h1)
        simpa only [exSym, stepSym, hlbl, reduceCtorEq, false_and, ↓reduceIte] using ⟨hu10, hya, hyb, hdiv3_noU1 (hadd_noU1 hxa hya), hdiv3_noU1 (hadd_noU1 hxb hyb), hq⟩
      · simpa only [exSym, stepSym, hlbl, reduceCtorEq, false_and, ↓reduceIte, hidx1] using hih.y_eq
      · rw [hidx2, hdiv3, hnext_sum]
        simp only [exSym, stepSym, hlbl, reduceCtorEq, false_and, ↓reduceIte, Poly2.evalR_div3 htok.1, Poly2.evalR_div3 htok.2]
        ring
    | p3_ev =>
      dsimp only [sp, lbl, idx] at htree'; rw [hlbl] at htree'
      have hcond : ¬ (sumAt a b (N₁ + idx)).Prime ∧ lpf (sumAt a b (N₁ + idx)) = 3 := by
        rw [hlbl] at hlbl_def; dsimp only [classifyStep] at hlbl_def
        split_ifs at hlbl_def with h1 h2 h3 h4 h5
        all_goals try cases hlbl_def
        exact ⟨h1, h4⟩
      have hmul : term a b (N₁ + idx + 2) * 3 = sumAt a b (N₁ + idx) := by
        rw [term_add_two, ← hcond.2]; exact redMulLpf (by omega) hcond.1
      have hdiv3 : (term a b (N₁ + idx + 2) : ℝ) = (sumAt a b (N₁ + idx) : ℝ) / 3 := by
        have : (term a b (N₁ + idx + 2) : ℝ) * 3 = (sumAt a b (N₁ + idx) : ℝ) := by exact_mod_cast hmul
        linarith
      unfold checkTransitionOk at htok; dsimp only [lbl, idx] at htok; rw [hlbl] at htok
      simp only [Bool.and_eq_true] at htok
      refine ⟨by simp only [exSym, stepSym, hlbl, Nat.add_assoc],
        by simp only [exSym, stepSym, hlbl, List.length_append, List.length_singleton, hih.path_len],
        by simpa only [exSym, hlbl] using htree',
        by simpa only [exSym, hlbl, reduceCtorEq, false_and, ↓reduceIte] using hih.u0_nonneg,
        by simpa only [exSym, stepSym, hlbl, reduceCtorEq, false_and, ↓reduceIte] using hih.u0_le,
        by simpa only [exSym, hlbl, reduceCtorEq, false_and, ↓reduceIte] using hih.u1_nonneg,
        by simpa only [exSym, stepSym, hlbl, reduceCtorEq, false_and, ↓reduceIte] using hih.u1_le,
        ?_, ?_, by simpa only [exSym, stepSym, hlbl, reduceCtorEq, false_and, ↓reduceIte] using hih.nv2,
        ?_, ?_, by simpa only [exSym, stepSym, hlbl, reduceCtorEq, false_and, ↓reduceIte] using hih.p2_eq⟩
      · intro h0
        obtain ⟨h1, h2, hxa, hxb, hya, hyb, hp2c⟩ := hih.nv0 (by simpa only [exSym, stepSym, hlbl] using h0)
        simpa only [exSym, stepSym, hlbl, reduceCtorEq, false_and, ↓reduceIte] using ⟨h1, h2, hya, hyb, hdiv3_const (hadd_const hxa hya), hdiv3_const (hadd_const hxb hyb), hp2c⟩
      · intro h1
        obtain ⟨hu10, hxa, hxb, hya, hyb, hq⟩ := hih.nv1 (by simpa only [exSym, stepSym, hlbl] using h1)
        simpa only [exSym, stepSym, hlbl, reduceCtorEq, false_and, ↓reduceIte] using ⟨hu10, hya, hyb, hdiv3_noU1 (hadd_noU1 hxa hya), hdiv3_noU1 (hadd_noU1 hxb hyb), hq⟩
      · simpa only [exSym, stepSym, hlbl, reduceCtorEq, false_and, ↓reduceIte, hidx1] using hih.y_eq
      · rw [hidx2, hdiv3, hnext_sum]
        simp only [exSym, stepSym, hlbl, reduceCtorEq, false_and, ↓reduceIte, Poly2.evalR_div3 htok.1, Poly2.evalR_div3 htok.2]
        ring
    | pq =>
      dsimp only [sp, lbl, idx] at htree'; rw [hlbl] at htree'
      have hcond : ¬ (sumAt a b (N₁ + idx)).Prime ∧ lpf (sumAt a b (N₁ + idx)) ≠ 2 ∧ lpf (sumAt a b (N₁ + idx)) ≠ 3 := by
        rw [hlbl] at hlbl_def; dsimp only [classifyStep] at hlbl_def
        split_ifs at hlbl_def with h1 h2 h3 h4 h5
        all_goals try cases hlbl_def
        exact ⟨h1, h3, h4⟩
      set q := lpf (sumAt a b (N₁ + idx))
      have hq_prime : q.Prime := lpf_prime_of_two_le (by omega)
      have hq5 : 5 ≤ q := by
        have h2 := hq_prime.two_le
        have hne4 : q ≠ 4 := fun h => by rw [h] at hq_prime; exact absurd hq_prime (by decide)
        omega
      have hmul : term a b (N₁ + idx + 2) * q = sumAt a b (N₁ + idx) := by
        rw [term_add_two]; exact redMulLpf (by omega) hcond.1
      have hdivq : (term a b (N₁ + idx + 2) : ℝ) = (sumAt a b (N₁ + idx) : ℝ) * (1 / (q : ℝ)) := by
        have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hq_prime.ne_zero
        have : (term a b (N₁ + idx + 2) : ℝ) * (q : ℝ) = (sumAt a b (N₁ + idx) : ℝ) := by exact_mod_cast hmul
        field_simp; linarith
      set q_cap := if (st.path == [.pr, .p3_odd] || st.path == [.pr, .p3_ev]) &&
                      (s0.tag == .PR_END || s0.tag == .P3O) then 7 else 5
      have hq_ge_cap : q_cap ≤ q := by
        dsimp only [q_cap]
        split_ifs with hpr_end
        · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hpr_end
          have hY0_tag : (term a b (N₁ + start)).Prime ∧ 5 < term a b (N₁ + start) := by
            rcases hpr_end.2 with ht | ht <;> rw [ht] at htag
            · exact htag
            · exact ⟨htag.1, htag.2.1⟩
          have hr2 : r = 2 := by
            rcases hpr_end.1 with hp | hp <;> (have hpl := hih.path_len; rw [hp] at hpl; exact hpl.symm)
          have hstep0_kind : orbK a b K0 N₁ start = .pr := by
            have h2 := hr2; subst h2
            dsimp [st, res, exSym, stepSym] at hpr_end
            cases hk0 : orbK a b K0 N₁ start <;> cases hk1 : orbK a b K0 N₁ (start + 1) <;>
              simp [hk0, hk1, SymSt.init] at hpr_end
            all_goals rfl
          have hstep1_kind : orbK a b K0 N₁ (start + 1) = .p3_odd ∨ orbK a b K0 N₁ (start + 1) = .p3_ev := by
            have h2 := hr2; subst h2
            dsimp [st, res, exSym, stepSym] at hpr_end
            cases hk0 : orbK a b K0 N₁ start <;> cases hk1 : orbK a b K0 N₁ (start + 1) <;>
              simp [hk0, hk1, SymSt.init] at hpr_end
            · left; rfl
            · right; rfl
          have h0pr : (sumAt a b (N₁ + start)).Prime := by
            unfold orbK at hstep0_kind; dsimp only [classifyStep] at hstep0_kind
            by_contra hnp; unfold sumAt at hnp; rw [if_neg hnp] at hstep0_kind
            split_ifs at hstep0_kind <;> cases hstep0_kind
          have h2eq : term a b (N₁ + start + 2) = term a b (N₁ + start) + term a b (N₁ + start + 1) := by
            rw [term_add_two, reduceSum_prime_eq h0pr]; rfl
          have h1p3 : ¬ (sumAt a b (N₁ + start + 1)).Prime ∧ lpf (sumAt a b (N₁ + start + 1)) = 3 := by
            rcases hstep1_kind with h1 | h1 <;> (
              unfold orbK at h1; dsimp only [classifyStep] at h1
              rw [show N₁ + (start + 1) = N₁ + start + 1 by omega] at h1
              split_ifs at h1 with c1 c2 c3 c4 c5
              all_goals try cases h1
              exact ⟨c1, c4⟩)
          have h3eq : term a b (N₁ + start + 3) * 3 = term a b (N₁ + start) + 2 * term a b (N₁ + start + 1) := by
            have hm := redMulLpf (sumAt_ge_four a b orb.ha orb.hb (by have := orb.hN₀; omega) |>.trans' (by omega)) h1p3.1
            rw [h1p3.2] at hm
            have hs1 : sumAt a b (N₁ + start + 1) = term a b (N₁ + start) + 2 * term a b (N₁ + start + 1) := by
              unfold sumAt; rw [h2eq]; omega
            rw [← hs1]; exact hm
          have hs_eq : sumAt a b (N₁ + idx) =
              term a b (N₁ + start) + term a b (N₁ + start + 1) +
              (term a b (N₁ + start) + 2 * term a b (N₁ + start + 1)) / 3 := by
            have : N₁ + idx = N₁ + start + 2 := by omega
            rw [this]; unfold sumAt
            rw [show N₁ + start + 2 + 1 = N₁ + start + 3 by omega, h2eq]
            have hdiv3 : term a b (N₁ + start + 3) = (term a b (N₁ + start) + 2 * term a b (N₁ + start + 1)) / 3 := by omega
            rw [hdiv3]
          have h3dvd : 3 ∣ term a b (N₁ + start) + 2 * term a b (N₁ + start + 1) := ⟨term a b (N₁ + start + 3), by omega⟩
          have hq7 := rule_PR_END hY0_tag.1 hY0_tag.2 h3dvd (hs_eq ▸ hq_prime) (hs_eq ▸ hq5) (hs_eq ▸ lpf_dvd_of_two_le (by omega))
          rw [← hs_eq] at hq7
          exact hq7
        · exact hq5
      unfold checkTransitionOk at htok; dsimp only [lbl, idx] at htok; rw [hlbl] at htok
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at htok
      rcases htok with ⟨⟨hnv_eq, hsa_c⟩, hsb_c⟩ | ⟨⟨hnv_eq, hsa_c⟩, hsb_c⟩
      · obtain ⟨_, hu1_0, _, _, hya_c, hyb_c, hp2c⟩ := hih.nv0 hnv_eq
        have hu0'_nn : 0 ≤ (1 : ℝ) / (q : ℝ) := by positivity
        have hu0'_le : (1 : ℝ) / (q : ℝ) ≤ 1 / (q_cap : ℝ) := by
          have hqc : 0 < q_cap := by dsimp [q_cap]; split_ifs <;> decide
          exact one_div_le_one_div_of_le (by exact_mod_cast hqc) (by exact_mod_cast hq_ge_cap)
        refine ⟨by simp only [exSym, stepSym, hlbl, Nat.add_assoc],
          by simp only [exSym, stepSym, hlbl, List.length_append, List.length_singleton, hih.path_len],
          by simpa only [exSym, hlbl] using htree',
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa only [exSym, hlbl, hnv_eq, and_self, ↓reduceIte] using hu0'_nn
        · simpa only [exSym, stepSym, hlbl, hnv_eq, beq_self_eq_true, and_self, ↓reduceIte] using hu0'_le
        · simpa only [exSym, hlbl, hnv_eq, show (0 = 1) = False by decide, and_false, ↓reduceIte] using hih.u1_nonneg
        · simpa only [exSym, stepSym, hlbl, hnv_eq, beq_self_eq_true, show (0 = 1) = False by decide, and_false, ↓reduceIte] using hih.u1_le
        · intro h; simp [exSym, stepSym, hlbl, hnv_eq] at h
        · intro _; simp only [exSym, stepSym, hlbl, hnv_eq, ↓reduceIte, and_self, show (0 = 1) = False by decide, and_false, beq_self_eq_true]
          exact ⟨hu1_0, hconst_noU1 hya_c, hconst_noU1 hyb_c, hmulVar0_noU1 hsa_c, hmulVar0_noU1 hsb_c,
            q, hq_prime, hq5, hq_ge_cap, rfl⟩
        · intro h; simp [exSym, stepSym, hlbl, hnv_eq] at h
        · simp only [exSym, stepSym, hlbl, hnv_eq, ↓reduceIte, and_self, show (0 = 1) = False by decide, and_false, beq_self_eq_true, hidx1]
          rw [hih.y_eq, Poly2.evalR_eq_of_isConst hya_c u0 u1 (1 / (q : ℝ)) u1,
              Poly2.evalR_eq_of_isConst hyb_c u0 u1 (1 / (q : ℝ)) u1]
        · rw [hidx2, hdivq, hnext_sum]
          simp only [exSym, stepSym, hlbl, hnv_eq, ↓reduceIte, and_self, show (0 = 1) = False by decide, and_false, beq_self_eq_true]
          rw [Poly2.evalR_mulVar0 hsa_c, Poly2.evalR_mulVar0 hsb_c,
              Poly2.evalR_eq_of_isConst hsa_c (1 / (q : ℝ)) u1 u0 u1,
              Poly2.evalR_eq_of_isConst hsb_c (1 / (q : ℝ)) u1 u0 u1]
          ring
        · intro sa sb hsome
          have hsome' : st.p2Data = some (sa, sb) := by simpa only [exSym, stepSym, hlbl, hnv_eq] using hsome
          obtain ⟨m, hm2, hpow⟩ := hih.p2_eq sa sb hsome'
          obtain ⟨hsac, hsbc⟩ := hp2c sa sb hsome'
          refine ⟨m, hm2, ?_⟩
          simp only [exSym, hlbl, hnv_eq, ↓reduceIte, and_self, show (0 = 1) = False by decide, and_false]
          rw [hpow, Poly2.evalR_eq_of_isConst hsac u0 u1 (1 / (q : ℝ)) u1,
              Poly2.evalR_eq_of_isConst hsbc u0 u1 (1 / (q : ℝ)) u1]
      · obtain ⟨_, _, _, hya_nu1, hyb_nu1, q₀, hq0p, hq0_5, hq0ge, hu0eq⟩ := hih.nv1 hnv_eq
        have hu1'_nn : 0 ≤ (1 : ℝ) / (q : ℝ) := by positivity
        have hu1'_le : (1 : ℝ) / (q : ℝ) ≤ 1 / (q_cap : ℝ) := by
          have hqc : 0 < q_cap := by dsimp [q_cap]; split_ifs <;> decide
          exact one_div_le_one_div_of_le (by exact_mod_cast hqc) (by exact_mod_cast hq_ge_cap)
        refine ⟨by simp only [exSym, stepSym, hlbl, Nat.add_assoc],
          by simp only [exSym, stepSym, hlbl, List.length_append, List.length_singleton, hih.path_len],
          by simpa only [exSym, hlbl] using htree',
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa only [exSym, hlbl, hnv_eq, show (1 = 0) = False by decide, and_false, ↓reduceIte] using hih.u0_nonneg
        · simpa only [exSym, stepSym, hlbl, hnv_eq, show (1 == 0) = false by decide, Bool.false_eq_true, show (1 = 0) = False by decide, and_false, ↓reduceIte] using hih.u0_le
        · simpa only [exSym, hlbl, hnv_eq, and_self, ↓reduceIte] using hu1'_nn
        · simpa only [exSym, stepSym, hlbl, hnv_eq, show (1 == 0) = false by decide, Bool.false_eq_true, and_self, ↓reduceIte] using hu1'_le
        · intro h; simp [exSym, stepSym, hlbl, hnv_eq] at h
        · intro h; simp [exSym, stepSym, hlbl, hnv_eq] at h
        · intro _; simp only [exSym, stepSym, hlbl, hnv_eq, show (1 == 0) = false by decide, Bool.false_eq_true,
            show (1 = 0) = False by decide, ↓reduceIte, and_false, and_self]
          exact ⟨q₀, q, hq0p, hq_prime, hq0_5, hq5, hq0ge, hq_ge_cap, hu0eq, rfl⟩
        · simp only [exSym, stepSym, hlbl, hnv_eq, show (1 == 0) = false by decide, Bool.false_eq_true,
            show (1 = 0) = False by decide, ↓reduceIte, and_false, and_self, hidx1]
          rw [hih.y_eq, Poly2.evalR_eq_of_noU1 hya_nu1 u0 u1 (1 / (q : ℝ)),
              Poly2.evalR_eq_of_noU1 hyb_nu1 u0 u1 (1 / (q : ℝ))]
        · rw [hidx2, hdivq, hnext_sum]
          simp only [exSym, stepSym, hlbl, hnv_eq, show (1 == 0) = false by decide, Bool.false_eq_true,
            show (1 = 0) = False by decide, ↓reduceIte, and_false, and_self]
          rw [Poly2.evalR_mulVar1 hsa_c, Poly2.evalR_mulVar1 hsb_c,
              Poly2.evalR_eq_of_noU1 hsa_c u0 (1 / (q : ℝ)) u1,
              Poly2.evalR_eq_of_noU1 hsb_c u0 (1 / (q : ℝ)) u1]
          ring
        · intro sa sb hsome
          have hns := chkNdSp (chkTrNd htree')
          have hsome' : (stepSym s0 (exSym a b K0 N₁ s0 start r).1 (orbA a b K0 N₁ (start + r + 1)) .pq).p2Data = some (sa, sb) := by
            simpa only [exSym, hlbl] using hsome
          have hp2s := hns.p2 sa sb hsome'
          have hnv2 : (stepSym s0 (exSym a b K0 N₁ s0 start r).1 (orbA a b K0 N₁ (start + r + 1)) .pq).nv = 2 := by
            simp [stepSym, hnv_eq]
          have := hp2s.nv_le1; omega
lemma execSym_path_eq_map (a b K0 N₁ : ℕ) (s0 : TNode) (start : ℕ) :
    ∀ r : ℕ, (∀ i < r, orbK a b K0 N₁ (start + i) ≠ .Ib) →
      (exSym a b K0 N₁ s0 start r).1.path =
        (List.range r).map (fun i => orbK a b K0 N₁ (start + i)) := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro hnib
    have hprev := ih (fun i hi => hnib i (by omega))
    have hr := hnib r (by omega)
    dsimp only [exSym]
    rw [List.range_succ, List.map_append, List.map_singleton, ← hprev]
    cases hk : orbK a b K0 N₁ (start + r) with
    | Ib => exact absurd hk hr
    | pr | p2 | p3_odd | p3_ev | pq => rfl
lemma tagInv_step {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ} (hK0 : 5 ≤ K0) (hN1 : orb.N₀ ≤ N₁)
    (hno : NoU0Sm a b K0 N₁)
    {ε : ℝ} (hε : 0 < ε) (hε1000 : ε ≤ 1 / 1000)
    (hmax5 : ∀ n ≥ N₁, 5 < max (term a b n) (term a b (n + 1)))
    {start d : ℕ} {s0 : TNode}
    (hs0_valid : valT s0 = true)
    (hs0_auto : orbA a b K0 N₁ start = s0.toAuto)
    (htag : TagInv ε (term a b (N₁ + start)) (term a b (N₁ + start + 1)) s0.tag)
    (hd8 : d ≤ 8) (hnib : ∀ i < d, orbK a b K0 N₁ (start + i) ≠ .Ib) :
    let res := exSym a b K0 N₁ s0 start d
    let st := res.1
    let Y₀ := term a b (N₁ + start)
    let z₀ := term a b (N₁ + start + 1)
    let Y₁ := term a b (N₁ + start + d + 1)
    let z₁ := term a b (N₁ + start + d + 2)
    let sp := orbA a b K0 N₁ (start + d + 1)
    let effTag : TTag :=
      if sp.sb == .U2 then
        if (z₁ : ℝ) ≤ ε * (Y₁ : ℝ) then
          if (z₀ : ℝ) ≤ ε * (Y₀ : ℝ) then nextTag st
          else if st.path.getLast? == some .pr then .PR_END
          else .NORM
        else .NORM
      else .NORM
    TagInv ε Y₁ z₁ effTag := by
  have hsnd := exSnd orb hK0 hN1 hno hε hε1000 hs0_valid hs0_auto htag hd8 hnib
  have hpmap := execSym_path_eq_map a b K0 N₁ s0 start d hnib
  set res := exSym a b K0 N₁ s0 start d
  set st := res.1
  set u0 := res.2.1
  set u1 := res.2.2
  have hlast_pr : st.path.getLast? = some .pr → (term a b (N₁ + start + d + 1)).Prime := by
    intro hlast
    have hd_pos : 1 ≤ d := by
      by_contra h0; have : d = 0 := by omega
      subst this; simp [st, res, exSym, SymSt.init] at hlast
    have hmap_last : st.path.getLast? = some (orbK a b K0 N₁ (start + (d - 1))) := by
      rw [hpmap, show d = (d - 1) + 1 by omega, List.range_succ, List.map_append,
          List.map_singleton, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      rfl
    rw [hmap_last] at hlast
    have hk : orbK a b K0 N₁ (start + (d - 1)) = .pr := Option.some.inj hlast
    have hpr : (sumAt a b (N₁ + (start + (d - 1)))).Prime := by
      unfold orbK at hk; dsimp only [classifyStep] at hk
      by_contra hnp; unfold sumAt at hnp; rw [if_neg hnp] at hk
      split_ifs at hk <;> cases hk
    have hidx : N₁ + start + d + 1 = N₁ + (start + (d - 1)) + 2 := by omega
    rw [hidx, term_add_two, reduceSum_prime_eq hpr]
    exact hpr
  have hY1_gt5_of_norm : (term a b (N₁ + start + d + 2) : ℝ) ≤ ε * (term a b (N₁ + start + d + 1) : ℝ) →
      5 < term a b (N₁ + start + d + 1) := by
    intro hn1
    have hle : term a b (N₁ + start + d + 2) ≤ term a b (N₁ + start + d + 1) := by
      have : (term a b (N₁ + start + d + 2) : ℝ) ≤ (term a b (N₁ + start + d + 1) : ℝ) := by
        nlinarith only [hn1, hε1000, Nat.cast_nonneg (α := ℝ) (term a b (N₁ + start + d + 1))]
      exact_mod_cast this
    have hm := hmax5 (N₁ + start + d + 1) (by omega)
    rw [show N₁ + start + d + 1 + 1 = N₁ + start + d + 2 by omega, max_eq_left hle] at hm
    exact hm
  dsimp only
  split_ifs with hsb hnorm1 hnorm0 hpr
  ·
    have hY1_gt5 := hY1_gt5_of_norm hnorm1
    unfold nextTag
    split_ifs with hp3o hpr_end
    ·
      simp only [Bool.and_eq_true, beq_iff_eq] at hp3o
      have hp_eq : st.path = [.pr, .p3_odd, .pq, .pr, .pr] := hp3o.2
      refine ⟨hlast_pr (by rw [hp_eq]; rfl), hY1_gt5, fun _ => ?_⟩
      have hd5 : d = 5 := by have := hsnd.path_len; rw [hp_eq] at this; exact this.symm
      subst hd5
      rw [hp_eq] at hpmap
      have hk0 : orbK a b K0 N₁ start = .pr := by
        have := congrArg (fun l => l[0]?) hpmap; simpa using this.symm
      have hk1 : orbK a b K0 N₁ (start + 1) = .p3_odd := by
        have := congrArg (fun l => l[1]?) hpmap; simpa using this.symm
      have hk2 : orbK a b K0 N₁ (start + 2) = .pq := by
        have := congrArg (fun l => l[2]?) hpmap; simpa using this.symm
      have hk3 : orbK a b K0 N₁ (start + 3) = .pr := by
        have := congrArg (fun l => l[3]?) hpmap; simpa using this.symm
      have hk4 : orbK a b K0 N₁ (start + 4) = .pr := by
        have := congrArg (fun l => l[4]?) hpmap; simpa using this.symm
      have h0pr : (sumAt a b (N₁ + start)).Prime := by
        unfold orbK at hk0; dsimp only [classifyStep] at hk0
        by_contra hnp; unfold sumAt at hnp; rw [if_neg hnp] at hk0; split_ifs at hk0 <;> cases hk0
      have ht2 : term a b (N₁ + start + 2) = term a b (N₁ + start) + term a b (N₁ + start + 1) := by
        rw [term_add_two, reduceSum_prime_eq h0pr]; rfl
      have h1cond : ¬ (sumAt a b (N₁ + start + 1)).Prime ∧ lpf (sumAt a b (N₁ + start + 1)) = 3 ∧
          sumAt a b (N₁ + start + 1) % 6 = 3 := by
        unfold orbK at hk1; dsimp only [classifyStep] at hk1
        rw [show N₁ + (start + 1) = N₁ + start + 1 by omega] at hk1
        split_ifs at hk1 with c1 c2 c3 c4 c5
        all_goals try cases hk1
        exact ⟨c1, c4, c5⟩
      have hs1_ge4 : 4 ≤ sumAt a b (N₁ + start + 1) := sumAt_ge_four a b orb.ha orb.hb (by have := orb.hN₀; omega)
      obtain ⟨b_exp, hb2, hbpow⟩ := pow_three_of_lpf_eq_three_odd (by omega) h1cond.1 h1cond.2.1 h1cond.2.2
      have h3v1 : 3 * (3 ^ (b_exp - 1) : ℕ) = term a b (N₁ + start) + 2 * term a b (N₁ + start + 1) := by
        have hs1 : sumAt a b (N₁ + start + 1) = term a b (N₁ + start) + 2 * term a b (N₁ + start + 1) := by
          unfold sumAt; rw [ht2]; omega
        calc 3 * 3 ^ (b_exp - 1) = 3 ^ (b_exp - 1 + 1) := by rw [pow_succ]; ring
          _ = 3 ^ b_exp := by rw [Nat.sub_add_cancel (by omega)]
          _ = sumAt a b (N₁ + start + 1) := hbpow.symm
          _ = term a b (N₁ + start) + 2 * term a b (N₁ + start + 1) := hs1
      have hnv1 : st.nv = 1 := by
        simp [st, res, exSym, stepSym, hk0, hk1, hk2, hk3, hk4, SymSt.init]
      obtain ⟨hu1_0, _, _, _, _, q₁, hq1p, hq1_5, _, hu0_eq⟩ := hsnd.nv1 hnv1
      have hst_ya : st.ya = ⟨6, 48, 0, 0⟩ ∧ st.yb = ⟨12, 60, 0, 0⟩ := by
        simp [st, res, exSym, stepSym, hk0, hk1, hk2, hk3, hk4, SymSt.init,
          Poly2.add, Poly2.div3, Poly2.mulVar, Poly2.zero, Poly2.one]
      have hY1_eq := hsnd.y_eq
      rw [hst_ya.1, hst_ya.2, hu0_eq, hu1_0] at hY1_eq
      unfold Poly2.evalR at hY1_eq; dsimp at hY1_eq
      have hY0_rel : (term a b (N₁ + start) : ℝ) = 3 * (3 ^ (b_exp - 1) : ℝ) - 2 * (term a b (N₁ + start + 1) : ℝ) := by
        have : (3 : ℝ) * ((3 ^ (b_exp - 1) : ℕ) : ℝ) = (term a b (N₁ + start) : ℝ) + 2 * (term a b (N₁ + start + 1) : ℝ) := by
          exact_mod_cast h3v1
        push_cast at this; linarith only [this]
      refine ⟨b_exp - 1, q₁, term a b (N₁ + start + 1), hq1p, hq1_5, ?_, ?_⟩
      · rw [hY1_eq, hY0_rel]; ring
      · have hY0_le : (term a b (N₁ + start) : ℝ) ≤ 3 * (3 ^ (b_exp - 1) : ℝ) := by
          linarith only [hY0_rel, Nat.cast_nonneg (α := ℝ) (term a b (N₁ + start + 1))]
        have h1 := mul_le_mul_of_nonneg_left hY0_le hε.le
        linarith only [hnorm0, h1]
    · exact ⟨hlast_pr (beq_iff_eq.1 hpr_end), hY1_gt5⟩
    · trivial
  · exact ⟨hlast_pr (beq_iff_eq.1 hpr), hY1_gt5_of_norm hnorm1⟩
  · trivial
  · trivial
  · trivial
lemma efCpSnd {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ} (hK0 : 5 ≤ K0) (hN1 : orb.N₀ ≤ N₁)
    (hno : NoU0Sm a b K0 N₁)
    {ε : ℝ} (hε : 0 < ε) (hε1000 : ε ≤ 1 / 1000)
    {start d : ℕ} {s0 : TNode}
    (hs0_valid : valT s0 = true)
    (hs0_auto : orbA a b K0 N₁ start = s0.toAuto)
    (hnorm : (term a b (N₁ + start + 1) : ℝ) ≤ ε * (term a b (N₁ + start) : ℝ))
    (htag : TagInv ε (term a b (N₁ + start)) (term a b (N₁ + start + 1)) s0.tag)
    (hd8 : d ≤ 8) (hnib : ∀ i < d, orbK a b K0 N₁ (start + i) ≠ .Ib) :
    let res := exSym a b K0 N₁ s0 start d
    let st := res.1
    let (eq0, eq1) := effCaps s0 st
    0 < eq0 ∧ 0 < eq1 ∧ res.2.1 ≤ 1 / (eq0 : ℝ) ∧ res.2.2 ≤ 1 / (eq1 : ℝ) := by
  have hsnd := exSnd orb hK0 hN1 hno hε hε1000 hs0_valid hs0_auto htag hd8 hnib
  have hns := chkNdSp (chkTrNd hsnd.tree_ok)
  dsimp only [effCaps]
  split_ifs with hp3o
  · simp only [Bool.and_eq_true, beq_iff_eq] at hp3o
    rcases hp3o with ⟨htag_eq, hp_eq⟩
    have hd5 : d = 5 := by have := hsnd.path_len; rw [hp_eq] at this; exact this.symm
    subst hd5
    have hpmap := execSym_path_eq_map a b K0 N₁ s0 start 5 hnib
    rw [hp_eq] at hpmap
    have hk0 : orbK a b K0 N₁ start = .pr := by have := congrArg (fun l => l[0]?) hpmap; simpa using this.symm
    have hk1 : orbK a b K0 N₁ (start + 1) = .pr := by have := congrArg (fun l => l[1]?) hpmap; simpa using this.symm
    have hk2 : orbK a b K0 N₁ (start + 2) = .pq := by have := congrArg (fun l => l[2]?) hpmap; simpa using this.symm
    have hk3 : orbK a b K0 N₁ (start + 3) = .pr := by have := congrArg (fun l => l[3]?) hpmap; simpa using this.symm
    have hk4 : orbK a b K0 N₁ (start + 4) = .p3_odd := by have := congrArg (fun l => l[4]?) hpmap; simpa using this.symm
    have hnv1 : (exSym a b K0 N₁ s0 start 5).1.nv = 1 := by
      simp [exSym, stepSym, hk0, hk1, hk2, hk3, hk4, SymSt.init]
    obtain ⟨hu1_0, _, _, _, _, q2, hq2p, hq2_5, _, hu0_eq⟩ := hsnd.nv1 hnv1
    have h4cond : ¬ (sumAt a b (N₁ + start + 4)).Prime ∧ lpf (sumAt a b (N₁ + start + 4)) = 3 ∧
        sumAt a b (N₁ + start + 4) % 6 = 3 := by
      unfold orbK at hk4; dsimp only [classifyStep] at hk4
      rw [show N₁ + (start + 4) = N₁ + start + 4 by omega] at hk4
      split_ifs at hk4 with c1 c2 c3 c4 c5
      all_goals try cases hk4
      exact ⟨c1, c4, c5⟩
    have hs4_ge4 : 4 ≤ sumAt a b (N₁ + start + 4) := sumAt_ge_four a b orb.ha orb.hb (by have := orb.hN₀; omega)
    obtain ⟨c_exp, hc2, hcpow⟩ := pow_three_of_lpf_eq_three_odd (by omega) h4cond.1 h4cond.2.1 h4cond.2.2
    have hv4_pow : term a b (N₁ + start + 6) = 3 ^ (c_exp - 1) := by
      have h1 : term a b (N₁ + start + 6) * 3 = 3 ^ (c_exp - 1) * 3 := by
        calc term a b (N₁ + start + 6) * 3
            = reduceSum (sumAt a b (N₁ + start + 4)) * lpf (sumAt a b (N₁ + start + 4)) := by
                rw [h4cond.2.1]; rfl
          _ = sumAt a b (N₁ + start + 4) := redMulLpf (by omega) h4cond.1
          _ = 3 ^ c_exp := hcpow
          _ = 3 ^ (c_exp - 1) * 3 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      omega
    have hst_y : (exSym a b K0 N₁ s0 start 5).1.ya = ⟨6, 24, 0, 0⟩ ∧
        (exSym a b K0 N₁ s0 start 5).1.yb = ⟨12, 36, 0, 0⟩ := by
      simp [exSym, stepSym, hk0, hk1, hk2, hk3, hk4, SymSt.init,
        Poly2.add, Poly2.div3, Poly2.mulVar, Poly2.zero, Poly2.one]
    have hv4_eq := hsnd.y_eq
    rw [hst_y.1, hst_y.2, hu0_eq, hu1_0] at hv4_eq
    unfold Poly2.evalR at hv4_eq; dsimp at hv4_eq
    rw [htag_eq] at htag
    obtain ⟨a_exp, q₁, z_p, hq1p, hq1_5, hY0_eq, hzp_le⟩ := htag.2.2 hnorm
    have h17 : 17 ≤ q2 := rule_P3O hε hε1000 hq1p hq1_5 hq2p hq2_5 ⟨a_exp, rfl⟩ ⟨c_exp - 1, hv4_pow⟩
      (by push_cast; exact hY0_eq) (by push_cast; exact hzp_le) hnorm (by rw [hv4_eq]; ring)
    refine ⟨by decide, by decide, ?_, by rw [hu1_0]; norm_num⟩
    rw [hu0_eq]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h17)
  · exact ⟨hns.q0_pos, hns.q1_pos, hsnd.u0_le, hsnd.u1_le⟩
noncomputable def epNd {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (hK0 : 5 ≤ K0) (hN1 : orb.N₀ ≤ N₁)
    (hno : NoU0Sm a b K0 N₁)
    (ε : ℝ) : ℕ → TNode
  | 0 =>
    let au := orbA a b K0 N₁ (epIdx orb hK0 hN1 hno 0)
    ⟨au.i, au.j, au.sb, .NORM⟩
  | j + 1 =>
    let s0 := epNd orb hK0 hN1 hno ε j
    let start := epIdx orb hK0 hN1 hno j
    let d := nxtIb orb hK0 hN1 hno start
    let st := (exSym a b K0 N₁ s0 start d).1
    let sp := orbA a b K0 N₁ (start + d + 1)
    let Y₀ := term a b (N₁ + start)
    let z₀ := term a b (N₁ + start + 1)
    let Y₁ := term a b (N₁ + start + d + 1)
    let z₁ := term a b (N₁ + start + d + 2)
    let effTag : TTag :=
      if sp.sb == .U2 then
        if (z₁ : ℝ) ≤ ε * (Y₁ : ℝ) then
          if (z₀ : ℝ) ≤ ε * (Y₀ : ℝ) then nextTag st
          else if st.path.getLast? == some .pr then .PR_END
          else .NORM
        else .NORM
      else .NORM
    ⟨sp.i, sp.j, sp.sb, effTag⟩
lemma epNdSp {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (hK0 : 5 ≤ K0) (hN1 : orb.N₀ ≤ N₁)
    (hno : NoU0Sm a b K0 N₁)
    {ε : ℝ} (hε : 0 < ε) (hε1000 : ε ≤ 1 / 1000)
    (hmax5 : ∀ n ≥ N₁, 5 < max (term a b n) (term a b (n + 1))) :
    ∀ j : ℕ,
      let s := epNd orb hK0 hN1 hno ε j
      let start := epIdx orb hK0 hN1 hno j
      valT s = true ∧
      orbA a b K0 N₁ start = s.toAuto ∧
      TagInv ε (term a b (N₁ + start)) (term a b (N₁ + start + 1)) s.tag := by
  have htr := orbit_track orb hK0 hN1 hno
  intro j
  induction j with
  | zero =>
    have hsp := epSp orb hK0 hN1 hno 0
    have hv := (htr (epIdx orb hK0 hN1 hno 0)).2.1
    refine ⟨?_, ?_, trivial⟩
    · unfold valT epNd; dsimp only
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
      exact ⟨hv, by rcases hsp.2.2.1 with h | h <;> [exact Or.inr h; exact Or.inl ⟨h, trivial⟩]⟩
    · unfold epNd TNode.toAuto; cases orbA a b K0 N₁ (epIdx orb hK0 hN1 hno 0); rfl
  | succ j ih =>
    obtain ⟨hv0, hau0, htag0⟩ := ih
    have hsp := epSp orb hK0 hN1 hno j
    have hsp1 := epSp orb hK0 hN1 hno (j + 1)
    have hnext_eq : epIdx orb hK0 hN1 hno (j + 1) =
        epIdx orb hK0 hN1 hno j + nxtIb orb hK0 hN1 hno (epIdx orb hK0 hN1 hno j) + 1 :=
      hsp.2.2.2.1
    have hv1 := (htr (epIdx orb hK0 hN1 hno (j + 1))).2.1
    refine ⟨?_, ?_, ?_⟩
    · unfold valT epNd; dsimp only
      rw [← hnext_eq]
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
      refine ⟨hv1, ?_⟩
      rcases hsp1.2.2.1 with h | h
      · exact Or.inr h
      · left; refine ⟨h, ?_⟩
        simp only [orbA, h, reduceCtorEq, ↓reduceIte]
    · unfold epNd TNode.toAuto; dsimp only; rw [← hnext_eq]
    · rw [hnext_eq]
      have ht := tagInv_step orb hK0 hN1 hno hε hε1000 hmax5 hv0 hau0 htag0
        hsp.2.2.2.2.1 hsp.2.2.2.2.2.2
      simpa [epNd, Nat.add_assoc] using ht
noncomputable def lyapFun (ε : ℝ) (s : TNode) (Y z : ℕ) : ℝ :=
  if (z : ℝ) ≤ ε * (Y : ℝ) then (lyapV s : ℝ) * (Y : ℝ)
  else 1750 * max (Y : ℝ) (z : ℝ)
lemma tenMaxLy {ε : ℝ} (hε1 : ε ≤ 1) (s : TNode) (Y z : ℕ) :
    10 * max (Y : ℝ) (z : ℝ) ≤ lyapFun ε s Y z := by
  unfold lyapFun
  split_ifs with hn
  · have hV : (10 : ℝ) ≤ (lyapV s : ℝ) := by exact_mod_cast (lyapV_bounds s).1
    have hzle : (z : ℝ) ≤ (Y : ℝ) := le_trans hn (by nlinarith [Nat.cast_nonneg (α := ℝ) Y])
    rw [max_eq_left hzle]
    nlinarith [Nat.cast_nonneg (α := ℝ) Y]
  · nlinarith [le_max_left (Y : ℝ) (z : ℝ), Nat.cast_nonneg (α := ℝ) Y]
def isRegP2 {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (hK0 : 5 ≤ K0) (hN1 : orb.N₀ ≤ N₁)
    (hno : NoU0Sm a b K0 N₁)
    (ε : ℝ) (j : ℕ) : Prop :=
  let start := epIdx orb hK0 hN1 hno j
  let d := nxtIb orb hK0 hN1 hno start
  let s0 := epNd orb hK0 hN1 hno ε j
  let res := exSym a b K0 N₁ s0 start d
  let Y₀ := term a b (N₁ + start)
  let z₀ := term a b (N₁ + start + 1)
  let Y₁ := term a b (N₁ + start + d + 1)
  let z₁ := term a b (N₁ + start + d + 2)
  (z₀ : ℝ) ≤ ε * (Y₀ : ℝ) ∧
  (z₁ : ℝ) ≤ ε * (Y₁ : ℝ) ∧
  ∃ sa sb, res.1.p2Data = some (sa, sb) ∧
    (Y₀ : ℝ) ≤ 1000000 * (sa.evalR res.2.1 res.2.2 * (Y₀ : ℝ) + sb.evalR res.2.1 res.2.2 * (z₀ : ℝ))
lemma epGlobBd {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (hK0 : 5 ≤ K0) (hN1 : orb.N₀ ≤ N₁)
    (hno : NoU0Sm a b K0 N₁)
    {ε : ℝ} (hε : 0 < ε) (hε1000 : ε ≤ 1 / 1000)
    (hmax5 : ∀ n ≥ N₁, 5 < max (term a b n) (term a b (n + 1))) (j : ℕ) :
    let start := epIdx orb hK0 hN1 hno j
    let d := nxtIb orb hK0 hN1 hno start
    let Y₀ := term a b (N₁ + start)
    let z₀ := term a b (N₁ + start + 1)
    let Y₁ := term a b (N₁ + start + d + 1)
    let z₁ := term a b (N₁ + start + d + 2)
    (Y₁ : ℝ) ≤ (71 / 6 : ℝ) * max (Y₀ : ℝ) (z₀ : ℝ) ∧
    (z₁ : ℝ) ≤ (52 / 3 : ℝ) * max (Y₀ : ℝ) (z₀ : ℝ) / (K0 : ℝ) ∧
    ∀ r ≤ d, (term a b (N₁ + start + r) : ℝ) ≤ (71 / 6 : ℝ) * max (Y₀ : ℝ) (z₀ : ℝ) := by
  have hspec := epNdSp orb hK0 hN1 hno hε hε1000 hmax5 j
  have hsp := epSp orb hK0 hN1 hno j
  set start := epIdx orb hK0 hN1 hno j
  set d := nxtIb orb hK0 hN1 hno start
  set s0 := epNd orb hK0 hN1 hno ε j
  set M0 : ℝ := max (term a b (N₁ + start) : ℝ) (term a b (N₁ + start + 1) : ℝ)
  have hM0_nn : 0 ≤ M0 := le_trans (Nat.cast_nonneg _) (le_max_left _ _)
  have hY0_le : (term a b (N₁ + start) : ℝ) ≤ M0 := le_max_left _ _
  have hz0_le : (term a b (N₁ + start + 1) : ℝ) ≤ M0 := le_max_right _ _
  have hsnd := exSnd orb hK0 hN1 hno hε hε1000 hspec.1 hspec.2.1
    hspec.2.2 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2
  have hns := chkNdSp (chkTrNd hsnd.tree_ok)
  set st := (exSym a b K0 N₁ s0 start d).1
  set u0 := (exSym a b K0 N₁ s0 start d).2.1
  set u1 := (exSym a b K0 N₁ s0 start d).2.2
  have hden_pos : (0 : ℝ) < 18 * (st.q0 : ℝ) * (st.q1 : ℝ) := by have := hns.q0_pos; have := hns.q1_pos; positivity
  have hya_le := st.ya.evalR_le_cap hns.q0_pos hns.q1_pos hsnd.u0_nonneg hsnd.u0_le hsnd.u1_nonneg hsnd.u1_le
  have hyb_le := st.yb.evalR_le_cap hns.q0_pos hns.q1_pos hsnd.u0_nonneg hsnd.u0_le hsnd.u1_nonneg hsnd.u1_le
  have hY1_bd : (term a b (N₁ + start + d + 1) : ℝ) ≤ (71 / 6 : ℝ) * M0 := by
    rw [hsnd.y_eq]
    have hnn1 := st.ya.evalR_nonneg hsnd.u0_nonneg hsnd.u1_nonneg
    have hnn2 := st.yb.evalR_nonneg hsnd.u0_nonneg hsnd.u1_nonneg
    have hsum_bd : st.ya.evalR u0 u1 + st.yb.evalR u0 u1 ≤ 71 / 6 := by
      have hnat : ((st.ya.evalCapNum st.q0 st.q1 + st.yb.evalCapNum st.q0 st.q1 : ℕ) : ℝ) * 6 ≤
          71 * (18 * (st.q0 : ℝ) * (st.q1 : ℝ)) := by
        have : ((st.ya.evalCapNum st.q0 st.q1 + st.yb.evalCapNum st.q0 st.q1) * 6 : ℕ) ≤ 71 * 18 * st.q0 * st.q1 := hns.y_cap
        have hr : (((st.ya.evalCapNum st.q0 st.q1 + st.yb.evalCapNum st.q0 st.q1) * 6 : ℕ) : ℝ) ≤
            ((71 * 18 * st.q0 * st.q1 : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at hr ⊢; linarith only [hr]
      push_cast at hnat
      have hdiv : ((st.ya.evalCapNum st.q0 st.q1 : ℝ) + (st.yb.evalCapNum st.q0 st.q1 : ℝ)) /
          (18 * (st.q0 : ℝ) * (st.q1 : ℝ)) ≤ 71 / 6 := by
        rw [div_le_iff₀ hden_pos]; linarith only [hnat]
      linarith only [hya_le, hyb_le, hdiv, add_div (st.ya.evalCapNum st.q0 st.q1 : ℝ) (st.yb.evalCapNum st.q0 st.q1 : ℝ) (18 * (st.q0 : ℝ) * (st.q1 : ℝ))]
    nlinarith only [hY0_le, hz0_le, hnn1, hnn2, hsum_bd, hM0_nn]
  have hz1_bd : (term a b (N₁ + start + d + 2) : ℝ) ≤ (52 / 3 : ℝ) * M0 / (K0 : ℝ) := by
    have hib : orbK a b K0 N₁ (start + d) = .Ib := hsp.2.2.2.2.2.1
    have hcond : ¬ (sumAt a b (N₁ + start + d)).Prime ∧ K0 < lpf (sumAt a b (N₁ + start + d)) := by
      unfold orbK at hib; dsimp only [classifyStep] at hib
      rw [show N₁ + (start + d) = N₁ + start + d by omega] at hib
      split_ifs at hib with c1 c2 c3 c4 c5
      all_goals try cases hib
      exact ⟨c1, c2⟩
    have hs_ge4 : 4 ≤ sumAt a b (N₁ + start + d) := sumAt_ge_four a b orb.ha orb.hb (by have := orb.hN₀; omega)
    have hmul : term a b (N₁ + start + d + 2) * lpf (sumAt a b (N₁ + start + d)) = sumAt a b (N₁ + start + d) := by
      rw [term_add_two]; exact redMulLpf (by omega) hcond.1
    have hK0_mul : (term a b (N₁ + start + d + 2) : ℝ) * (K0 : ℝ) ≤ (sumAt a b (N₁ + start + d) : ℝ) := by
      have : term a b (N₁ + start + d + 2) * K0 ≤ sumAt a b (N₁ + start + d) := by
        rw [← hmul]; exact Nat.mul_le_mul_left _ (le_of_lt hcond.2)
      exact_mod_cast this
    have hsum_le : (sumAt a b (N₁ + start + d) : ℝ) ≤ (52 / 3 : ℝ) * M0 := by
      have hseq : (sumAt a b (N₁ + start + d) : ℝ) =
          (st.xa.evalR u0 u1 + st.ya.evalR u0 u1) * (term a b (N₁ + start) : ℝ) +
          (st.xb.evalR u0 u1 + st.yb.evalR u0 u1) * (term a b (N₁ + start + 1) : ℝ) := by
        unfold sumAt; push_cast
        rw [hsnd.x_eq, hsnd.y_eq]; ring
      rw [hseq]
      have htot := ((st.xa.add st.xb).add (st.ya.add st.yb)).evalR_le_cap hns.q0_pos hns.q1_pos
        hsnd.u0_nonneg hsnd.u0_le hsnd.u1_nonneg hsnd.u1_le
      rw [Poly2.evalR_add, Poly2.evalR_add, Poly2.evalR_add] at htot
      have hnat : (((st.xa.add st.xb).add (st.ya.add st.yb)).evalCapNum st.q0 st.q1 : ℝ) * 3 ≤
          52 * (18 * (st.q0 : ℝ) * (st.q1 : ℝ)) := by
        have hr : ((((st.xa.add st.xb).add (st.ya.add st.yb)).evalCapNum st.q0 st.q1 * 3 : ℕ) : ℝ) ≤
            ((52 * 18 * st.q0 * st.q1 : ℕ) : ℝ) := by exact_mod_cast hns.s_cap
        push_cast at hr; linarith
      have hdiv : (((st.xa.add st.xb).add (st.ya.add st.yb)).evalCapNum st.q0 st.q1 : ℝ) /
          (18 * (st.q0 : ℝ) * (st.q1 : ℝ)) ≤ 52 / 3 := by
        rw [div_le_iff₀ hden_pos]; linarith
      have hnn1 := st.xa.evalR_nonneg hsnd.u0_nonneg hsnd.u1_nonneg
      have hnn2 := st.xb.evalR_nonneg hsnd.u0_nonneg hsnd.u1_nonneg
      have hnn3 := st.ya.evalR_nonneg hsnd.u0_nonneg hsnd.u1_nonneg
      have hnn4 := st.yb.evalR_nonneg hsnd.u0_nonneg hsnd.u1_nonneg
      nlinarith
    rw [le_div_iff₀ (by exact_mod_cast (show 0 < K0 by omega))]
    linarith
  refine ⟨hY1_bd, hz1_bd, fun r hr => ?_⟩
  have hsndr := exSnd orb hK0 hN1 hno hε hε1000 hspec.1 hspec.2.1
    hspec.2.2 (le_trans hr hsp.2.2.2.2.1) (fun i hi => hsp.2.2.2.2.2.2 i (lt_of_lt_of_le hi hr))
  have hnsr := chkNdSp (chkTrNd hsndr.tree_ok)
  set str := (exSym a b K0 N₁ s0 start r).1
  set u0r := (exSym a b K0 N₁ s0 start r).2.1
  set u1r := (exSym a b K0 N₁ s0 start r).2.2
  have hdenr : (0 : ℝ) < 18 * (str.q0 : ℝ) * (str.q1 : ℝ) := by have := hnsr.q0_pos; have := hnsr.q1_pos; positivity
  have hxar := str.xa.evalR_le_cap hnsr.q0_pos hnsr.q1_pos hsndr.u0_nonneg hsndr.u0_le hsndr.u1_nonneg hsndr.u1_le
  have hxbr := str.xb.evalR_le_cap hnsr.q0_pos hnsr.q1_pos hsndr.u0_nonneg hsndr.u0_le hsndr.u1_nonneg hsndr.u1_le
  rw [hsndr.x_eq]
  have hnn1 := str.xa.evalR_nonneg hsndr.u0_nonneg hsndr.u1_nonneg
  have hnn2 := str.xb.evalR_nonneg hsndr.u0_nonneg hsndr.u1_nonneg
  have hnat : ((str.xa.evalCapNum str.q0 str.q1 + str.xb.evalCapNum str.q0 str.q1 : ℕ) : ℝ) * 6 ≤
      71 * (18 * (str.q0 : ℝ) * (str.q1 : ℝ)) := by
    have hr' : (((str.xa.evalCapNum str.q0 str.q1 + str.xb.evalCapNum str.q0 str.q1) * 6 : ℕ) : ℝ) ≤
        ((71 * 18 * str.q0 * str.q1 : ℕ) : ℝ) := by exact_mod_cast hnsr.x_cap
    push_cast at hr' ⊢; linarith only [hr']
  push_cast at hnat
  have hdiv : ((str.xa.evalCapNum str.q0 str.q1 : ℝ) + (str.xb.evalCapNum str.q0 str.q1 : ℝ)) /
      (18 * (str.q0 : ℝ) * (str.q1 : ℝ)) ≤ 71 / 6 := by
    rw [div_le_iff₀ hdenr]; linarith only [hnat]
  have hsum_bd : str.xa.evalR u0r u1r + str.xb.evalR u0r u1r ≤ 71 / 6 := by
    linarith only [hxar, hxbr, hdiv, add_div (str.xa.evalCapNum str.q0 str.q1 : ℝ) (str.xb.evalCapNum str.q0 str.q1 : ℝ) (18 * (str.q0 : ℝ) * (str.q1 : ℝ))]
  nlinarith only [hY0_le, hz0_le, hnn1, hnn2, hsum_bd, hM0_nn]
theorem lyapCtr {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (hK0 : 5 ≤ K0) (hN1 : orb.N₀ ≤ N₁)
    (hno : NoU0Sm a b K0 N₁)
    {ε : ℝ} (hε : 0 < ε) (hε1000 : ε ≤ 1 / 1000)
    (hK0_eps : (10 ^ 8 : ℝ) / ε ≤ (K0 : ℝ))
    (hmax5 : ∀ n ≥ N₁, 5 < max (term a b n) (term a b (n + 1))) (j : ℕ)
    (hnreg : ¬ isRegP2 orb hK0 hN1 hno ε j) :
    let t := epIdx orb hK0 hN1 hno
    let s0 := epNd orb hK0 hN1 hno ε j
    let s1 := epNd orb hK0 hN1 hno ε (j + 1)
    lyapFun ε s1 (term a b (N₁ + t (j + 1))) (term a b (N₁ + t (j + 1) + 1)) ≤
      (99 / 100 : ℝ) * lyapFun ε s0 (term a b (N₁ + t j)) (term a b (N₁ + t j + 1)) := by
  have htr := orbit_track orb hK0 hN1 hno
  have hspec := epNdSp orb hK0 hN1 hno hε hε1000 hmax5 j
  have hsp := epSp orb hK0 hN1 hno j
  have hgb := epGlobBd orb hK0 hN1 hno hε hε1000 hmax5 j
  set start := epIdx orb hK0 hN1 hno j
  set d := nxtIb orb hK0 hN1 hno start
  set s0 := epNd orb hK0 hN1 hno ε j
  set s1 := epNd orb hK0 hN1 hno ε (j + 1)
  have ht1 : epIdx orb hK0 hN1 hno (j + 1) = start + d + 1 := hsp.2.2.2.1
  set Y₀ := term a b (N₁ + start)
  set z₀ := term a b (N₁ + start + 1)
  set Y₁ := term a b (N₁ + start + d + 1)
  set z₁ := term a b (N₁ + start + d + 2)
  have hY0_nn : (0 : ℝ) ≤ (Y₀ : ℝ) := Nat.cast_nonneg _
  have hz0_nn : (0 : ℝ) ≤ (z₀ : ℝ) := Nat.cast_nonneg _
  have hY1_nn : (0 : ℝ) ≤ (Y₁ : ℝ) := Nat.cast_nonneg _
  have hz1_nn : (0 : ℝ) ≤ (z₁ : ℝ) := Nat.cast_nonneg _
  set M0 : ℝ := max (Y₀ : ℝ) (z₀ : ℝ)
  have hM0_nn : 0 ≤ M0 := le_trans hY0_nn (le_max_left _ _)
  have hz1_tiny : (z₁ : ℝ) ≤ (52 / 3 : ℝ) * ε / 10 ^ 8 * M0 := by
    have hK0p : (0 : ℝ) < (K0 : ℝ) := by exact_mod_cast (show 0 < K0 by omega)
    have h1 : (52 / 3 : ℝ) * M0 / (K0 : ℝ) ≤ (52 / 3 : ℝ) * M0 / ((10 ^ 8 : ℝ) / ε) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hK0_eps
    have h2 : (52 / 3 : ℝ) * M0 / ((10 ^ 8 : ℝ) / ε) = (52 / 3 : ℝ) * ε / 10 ^ 8 * M0 := by
      field_simp
    exact le_trans hgb.2.1 (h2 ▸ h1)
  have hV0_lo : (10 : ℝ) ≤ (lyapV s0 : ℝ) := by exact_mod_cast (lyapV_bounds s0).1
  have hV1_hi : (lyapV s1 : ℝ) ≤ 70 := by exact_mod_cast (lyapV_bounds s1).2
  change lyapFun ε s1 (term a b (N₁ + epIdx orb hK0 hN1 hno (j + 1)))
      (term a b (N₁ + epIdx orb hK0 hN1 hno (j + 1) + 1)) ≤ (99 / 100 : ℝ) * lyapFun ε s0 Y₀ z₀
  rw [ht1, show N₁ + (start + d + 1) = N₁ + start + d + 1 by omega,
      show N₁ + start + d + 1 + 1 = N₁ + start + d + 2 by omega]
  change lyapFun ε s1 Y₁ z₁ ≤ (99 / 100 : ℝ) * lyapFun ε s0 Y₀ z₀
  by_cases hn0 : (z₀ : ℝ) ≤ ε * (Y₀ : ℝ)
  ·
    have hM0_eq : M0 = (Y₀ : ℝ) := max_eq_left (by nlinarith only [hn0, hε1000, hY0_nn])
    by_cases hn1 : (z₁ : ℝ) ≤ ε * (Y₁ : ℝ)
    ·
      unfold lyapFun; rw [if_pos hn1, if_pos hn0]
      have hsnd := exSnd orb hK0 hN1 hno hε hε1000 hspec.1 hspec.2.1
        hspec.2.2 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2
      set st := (exSym a b K0 N₁ s0 start d).1
      set u0 := (exSym a b K0 N₁ s0 start d).2.1
      set u1 := (exSym a b K0 N₁ s0 start d).2.2
      have hns := chkNdSp (chkTrNd hsnd.tree_ok)
      cases hp2 : st.p2Data with
      | none =>
        by_cases hd0 : d = 0
        · have hY1_eq : (Y₁ : ℝ) = (z₀ : ℝ) := by dsimp [Y₁, z₀]; rw [hd0]
          rw [hY1_eq]
          have h1 : (z₀ : ℝ) ≤ (1 / 1000 : ℝ) * (Y₀ : ℝ) :=
            le_trans hn0 (mul_le_mul_of_nonneg_right hε1000 hY0_nn)
          have h2 : (lyapV s1 : ℝ) * (z₀ : ℝ) ≤ 70 * ((1 / 1000 : ℝ) * (Y₀ : ℝ)) :=
            mul_le_mul hV1_hi h1 hz0_nn (by norm_num)
          have h3 : (10 : ℝ) * (Y₀ : ℝ) ≤ (lyapV s0 : ℝ) * (Y₀ : ℝ) :=
            mul_le_mul_of_nonneg_right hV0_lo hY0_nn
          linarith only [h2, h3, hY0_nn]
        · have hpath_ne : st.path.isEmpty = false := by
            cases hpe : st.path
            · have := hsnd.path_len; rw [hpe] at this; simp at this; omega
            · rfl
          have heff := efCpSnd orb hK0 hN1 hno hε hε1000 hspec.1 hspec.2.1
            hn0 hspec.2.2 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2
          set eq0 := (effCaps s0 st).1
          set eq1 := (effCaps s0 st).2
          have hya_c : st.ya.evalR u0 u1 ≤ (st.ya.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) :=
            st.ya.evalR_le_cap heff.1 heff.2.1 hsnd.u0_nonneg heff.2.2.1 hsnd.u1_nonneg heff.2.2.2
          have hyb_c : st.yb.evalR u0 u1 ≤ (st.yb.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) :=
            st.yb.evalR_le_cap heff.1 heff.2.1 hsnd.u0_nonneg heff.2.2.1 hsnd.u1_nonneg heff.2.2.2
          have hsp_mem : orbA a b K0 N₁ (start + d + 1) ∈ ibEdges st.cur := by
            rw [hsnd.cur_eq]; exact (htr (start + d)).2.2.1 hsp.2.2.2.2.2.1
          have hs1_eq : s1 = nxtT st (orbA a b K0 N₁ (start + d + 1)) := by
            dsimp [s1, epNd, nxtT]
            rw [if_pos hn1, if_pos hn0]
          have hnp2 := hns.nonP2 hp2 hpath_ne
          have hlyap_nat := (hnp2.edge (orbA a b K0 N₁ (start + d + 1)) hsp_mem).1
          rw [← hs1_eq] at hlyap_nat
          have hlyap_r : ((1000 * (st.ya.evalCapNum eq0 eq1 : ℝ) + (st.yb.evalCapNum eq0 eq1 : ℝ)) * (lyapV s1 : ℝ)) * 100 ≤
              99 * (lyapV s0 : ℝ) * 1000 * (18 * (eq0 : ℝ) * (eq1 : ℝ)) := by
            have : (((1000 * st.ya.evalCapNum eq0 eq1 + st.yb.evalCapNum eq0 eq1) * lyapV s1 * 100 : ℕ) : ℝ) ≤
                ((99 * lyapV s0 * 1000 * 18 * eq0 * eq1 : ℕ) : ℝ) := by exact_mod_cast hlyap_nat
            push_cast at this; linarith only [this]
          have hden_pos : (0 : ℝ) < 18 * (eq0 : ℝ) * (eq1 : ℝ) := by
            have := heff.1; have := heff.2.1; positivity
          have hcomb : (st.ya.evalR u0 u1 + (1 / 1000 : ℝ) * st.yb.evalR u0 u1) * (lyapV s1 : ℝ) ≤
              (99 / 100 : ℝ) * (lyapV s0 : ℝ) := by
            have h1 : st.ya.evalR u0 u1 + (1 / 1000 : ℝ) * st.yb.evalR u0 u1 ≤
                (1000 * (st.ya.evalCapNum eq0 eq1 : ℝ) + (st.yb.evalCapNum eq0 eq1 : ℝ)) /
                  (1000 * (18 * (eq0 : ℝ) * (eq1 : ℝ))) := by
              have hadd : (st.ya.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) +
                  (1 / 1000 : ℝ) * ((st.yb.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ))) =
                  (1000 * (st.ya.evalCapNum eq0 eq1 : ℝ) + (st.yb.evalCapNum eq0 eq1 : ℝ)) /
                  (1000 * (18 * (eq0 : ℝ) * (eq1 : ℝ))) := by field_simp
              linarith only [hya_c, hyb_c, hadd]
            have h2 : (1000 * (st.ya.evalCapNum eq0 eq1 : ℝ) + (st.yb.evalCapNum eq0 eq1 : ℝ)) /
                (1000 * (18 * (eq0 : ℝ) * (eq1 : ℝ))) * (lyapV s1 : ℝ) ≤ (99 / 100 : ℝ) * (lyapV s0 : ℝ) := by
              rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
              linarith only [hlyap_r]
            exact le_trans (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)) h2
          have hY1_le : (Y₁ : ℝ) ≤ (st.ya.evalR u0 u1 + (1 / 1000 : ℝ) * st.yb.evalR u0 u1) * (Y₀ : ℝ) := by
            rw [show (Y₁ : ℝ) = st.ya.evalR u0 u1 * (Y₀ : ℝ) + st.yb.evalR u0 u1 * (z₀ : ℝ) from hsnd.y_eq]
            have hyb_nn : 0 ≤ st.yb.evalR u0 u1 := st.yb.evalR_nonneg hsnd.u0_nonneg hsnd.u1_nonneg
            have hz0_1000 : (z₀ : ℝ) ≤ (1 / 1000 : ℝ) * (Y₀ : ℝ) :=
              le_trans hn0 (mul_le_mul_of_nonneg_right hε1000 hY0_nn)
            have hyb_z := mul_le_mul_of_nonneg_left hz0_1000 hyb_nn
            linarith only [hyb_z]
          calc (lyapV s1 : ℝ) * (Y₁ : ℝ)
              ≤ (lyapV s1 : ℝ) * ((st.ya.evalR u0 u1 + (1 / 1000 : ℝ) * st.yb.evalR u0 u1) * (Y₀ : ℝ)) :=
                mul_le_mul_of_nonneg_left hY1_le (Nat.cast_nonneg _)
            _ = ((st.ya.evalR u0 u1 + (1 / 1000 : ℝ) * st.yb.evalR u0 u1) * (lyapV s1 : ℝ)) * (Y₀ : ℝ) := by ring
            _ ≤ ((99 / 100 : ℝ) * (lyapV s0 : ℝ)) * (Y₀ : ℝ) := mul_le_mul_of_nonneg_right hcomb hY0_nn
            _ = (99 / 100 : ℝ) * ((lyapV s0 : ℝ) * (Y₀ : ℝ)) := by ring
      | some p =>
        rcases p with ⟨sa, sb⟩
        have hsmall : 1000000 * (sa.evalR u0 u1 * (Y₀ : ℝ) + sb.evalR u0 u1 * (z₀ : ℝ)) < (Y₀ : ℝ) := by
          by_contra hge; push Not at hge
          exact hnreg ⟨hn0, hn1, sa, sb, hp2, hge⟩
        have hp2s := hns.p2 sa sb hp2
        have hY1_small : (Y₁ : ℝ) ≤ 2 * (sa.evalR u0 u1 * (Y₀ : ℝ) + sb.evalR u0 u1 * (z₀ : ℝ)) + 12 * (z₀ : ℝ) := by
          have hyb_le71 : st.yb.evalR u0 u1 ≤ 71 / 6 := by
            have hyb_c : st.yb.evalR u0 u1 ≤ (st.yb.evalCapNum st.q0 st.q1 : ℝ) / (18 * (st.q0 : ℝ) * (st.q1 : ℝ)) :=
              st.yb.evalR_le_cap hns.q0_pos hns.q1_pos hsnd.u0_nonneg hsnd.u0_le hsnd.u1_nonneg hsnd.u1_le
            have hnat : (st.yb.evalCapNum st.q0 st.q1 : ℝ) * 6 ≤ 71 * (18 * (st.q0 : ℝ) * (st.q1 : ℝ)) := by
              have hle_n : st.yb.evalCapNum st.q0 st.q1 * 6 ≤ 71 * 18 * st.q0 * st.q1 :=
                Nat.le_trans (Nat.mul_le_mul_right 6 (Nat.le_add_left _ _)) hns.y_cap
              have hr : ((st.yb.evalCapNum st.q0 st.q1 * 6 : ℕ) : ℝ) ≤ ((71 * 18 * st.q0 * st.q1 : ℕ) : ℝ) := by exact_mod_cast hle_n
              push_cast at hr; linarith only [hr]
            have hden : (0 : ℝ) < 18 * (st.q0 : ℝ) * (st.q1 : ℝ) := by have := hns.q0_pos; have := hns.q1_pos; positivity
            have hdiv : (st.yb.evalCapNum st.q0 st.q1 : ℝ) / (18 * (st.q0 : ℝ) * (st.q1 : ℝ)) ≤ 71 / 6 := by
              rw [div_le_iff₀ hden]; linarith only [hnat]
            linarith only [hyb_c, hdiv]
          have hya_le_2sa : st.ya.evalR u0 u1 ≤ 2 * sa.evalR u0 u1 := by
            have hya_c2 : st.ya.c2 = 0 ∧ st.ya.c12 = 0 := by
              have h := hp2s.ya_noU1; unfold Poly2.noU1 at h; simpa only [Bool.and_eq_true, beq_iff_eq] using h
            have hsa_c2 : sa.c2 = 0 ∧ sa.c12 = 0 := by
              have h := hp2s.sa_noU1; unfold Poly2.noU1 at h; simpa only [Bool.and_eq_true, beq_iff_eq] using h
            have hu0_nn : 0 ≤ u0 := hsnd.u0_nonneg
            have hu0_le : u0 ≤ 1 / (st.q0 : ℝ) := hsnd.u0_le
            unfold Poly2.evalR; rw [hya_c2.1, hya_c2.2, hsa_c2.1, hsa_c2.2]; simp only [Nat.cast_zero, zero_mul, add_zero]
            by_cases hsa0 : sa.c0 = 0
            · have hya0 : st.ya.c0 = 0 := by
                rcases hp2s.den_pos with h | h
                · exact absurd h (by omega)
                · exact h.2
              have hle : st.ya.c1 ≤ 2 * sa.c1 := by have := hp2s.alpha_le2; simpa [hsa0] using this
              rw [hsa0, hya0]; simp only [Nat.cast_zero, zero_add]
              have hcr : (st.ya.c1 : ℝ) ≤ 2 * (sa.c1 : ℝ) := by exact_mod_cast hle
              have hm := mul_le_mul_of_nonneg_right hcr hu0_nn
              linarith only [hm]
            · have hle : st.ya.c0 * st.q0 + st.ya.c1 ≤ 2 * (sa.c0 * st.q0 + sa.c1) := by
                have := hp2s.alpha_le2; simpa [hsa0] using this
              have hmono_r : (st.ya.c0 : ℝ) * (sa.c1 : ℝ) ≤ (st.ya.c1 : ℝ) * (sa.c0 : ℝ) := by exact_mod_cast hp2s.inc
              have hle_r : (st.ya.c0 : ℝ) * (st.q0 : ℝ) + (st.ya.c1 : ℝ) ≤ 2 * ((sa.c0 : ℝ) * (st.q0 : ℝ) + (sa.c1 : ℝ)) := by
                exact_mod_cast hle
              have hsa0_pos : (0 : ℝ) < (sa.c0 : ℝ) := by exact_mod_cast (show 0 < sa.c0 by omega)
              have hq0_r : (0 : ℝ) < (st.q0 : ℝ) := by exact_mod_cast hns.q0_pos
              have h1 : ((st.ya.c0 : ℝ) + (st.ya.c1 : ℝ) * u0) * ((sa.c0 : ℝ) * (st.q0 : ℝ) + (sa.c1 : ℝ)) ≤
                  ((st.ya.c0 : ℝ) * (st.q0 : ℝ) + (st.ya.c1 : ℝ)) * ((sa.c0 : ℝ) + (sa.c1 : ℝ) * u0) := by
                have hq0_mul : u0 * (st.q0 : ℝ) ≤ 1 := by
                  have := (le_div_iff₀ hq0_r).1 hu0_le; linarith only [this]
                have hdiff : ((st.ya.c0 : ℝ) * (st.q0 : ℝ) + (st.ya.c1 : ℝ)) * ((sa.c0 : ℝ) + (sa.c1 : ℝ) * u0) -
                    ((st.ya.c0 : ℝ) + (st.ya.c1 : ℝ) * u0) * ((sa.c0 : ℝ) * (st.q0 : ℝ) + (sa.c1 : ℝ)) =
                    (1 - u0 * (st.q0 : ℝ)) * ((st.ya.c1 : ℝ) * (sa.c0 : ℝ) - (st.ya.c0 : ℝ) * (sa.c1 : ℝ)) := by ring
                have hnn : 0 ≤ (1 - u0 * (st.q0 : ℝ)) * ((st.ya.c1 : ℝ) * (sa.c0 : ℝ) - (st.ya.c0 : ℝ) * (sa.c1 : ℝ)) :=
                  mul_nonneg (by linarith only [hq0_mul]) (by linarith only [hmono_r])
                linarith only [hdiff, hnn]
              have hpos_den : 0 < (sa.c0 : ℝ) * (st.q0 : ℝ) + (sa.c1 : ℝ) := by positivity
              have hsa_nn : 0 ≤ (sa.c0 : ℝ) + (sa.c1 : ℝ) * u0 := by positivity
              have h2 : ((st.ya.c0 : ℝ) + (st.ya.c1 : ℝ) * u0) * ((sa.c0 : ℝ) * (st.q0 : ℝ) + (sa.c1 : ℝ)) ≤
                  2 * ((sa.c0 : ℝ) + (sa.c1 : ℝ) * u0) * ((sa.c0 : ℝ) * (st.q0 : ℝ) + (sa.c1 : ℝ)) := by
                have hm := mul_le_mul_of_nonneg_right hle_r hsa_nn
                linarith only [h1, hm]
              have h3 : (st.ya.c0 : ℝ) + (st.ya.c1 : ℝ) * u0 ≤ 2 * ((sa.c0 : ℝ) + (sa.c1 : ℝ) * u0) :=
                le_of_mul_le_mul_right h2 hpos_den
              linarith only [h3]
          have hsb_nn : 0 ≤ sb.evalR u0 u1 := sb.evalR_nonneg hsnd.u0_nonneg hsnd.u1_nonneg
          rw [show (Y₁ : ℝ) = st.ya.evalR u0 u1 * (Y₀ : ℝ) + st.yb.evalR u0 u1 * (z₀ : ℝ) from hsnd.y_eq]
          have h1 := mul_le_mul_of_nonneg_right hya_le_2sa hY0_nn
          have h2 := mul_le_mul_of_nonneg_right hyb_le71 hz0_nn
          have h3 : 0 ≤ sb.evalR u0 u1 * (z₀ : ℝ) := mul_nonneg hsb_nn hz0_nn
          linarith only [h1, h2, h3]
        have hz0_1000 : (z₀ : ℝ) ≤ (1 / 1000 : ℝ) * (Y₀ : ℝ) :=
          le_trans hn0 (mul_le_mul_of_nonneg_right hε1000 hY0_nn)
        have hY1_tiny : (Y₁ : ℝ) ≤ (1 / 50 : ℝ) * (Y₀ : ℝ) := by
          linarith only [hY1_small, hsmall, hz0_1000]
        have h1 : (lyapV s1 : ℝ) * (Y₁ : ℝ) ≤ 70 * ((1 / 50 : ℝ) * (Y₀ : ℝ)) :=
          mul_le_mul hV1_hi hY1_tiny hY1_nn (by norm_num)
        have h2 : (10 : ℝ) * (Y₀ : ℝ) ≤ (lyapV s0 : ℝ) * (Y₀ : ℝ) :=
          mul_le_mul_of_nonneg_right hV0_lo hY0_nn
        linarith only [h1, h2, hY0_nn]
    · push Not at hn1
      unfold lyapFun; rw [if_neg (not_le.2 hn1), if_pos hn0]
      have hY1_tiny : (Y₁ : ℝ) ≤ (52 / 3 : ℝ) / 10 ^ 8 * (Y₀ : ℝ) := by
        rw [hM0_eq] at hz1_tiny
        have : ε * (Y₁ : ℝ) ≤ ε * ((52 / 3 : ℝ) / 10 ^ 8 * (Y₀ : ℝ)) := by linarith only [hn1, hz1_tiny]
        exact le_of_mul_le_mul_left this hε
      have hz1_le : (z₁ : ℝ) ≤ (52 / 3 : ℝ) / 10 ^ 8 * (Y₀ : ℝ) := by
        rw [hM0_eq] at hz1_tiny
        have h1 : (52 / 3 : ℝ) * ε / 10 ^ 8 * (Y₀ : ℝ) ≤ (52 / 3 : ℝ) * 1 / 10 ^ 8 * (Y₀ : ℝ) := by
          have : ε ≤ 1 := by linarith only [hε1000]
          have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 52 / 3 / 10 ^ 8)) hY0_nn
          linarith only [hm]
        linarith only [hz1_tiny, h1]
      have hmax_le : max (Y₁ : ℝ) (z₁ : ℝ) ≤ (52 / 3 : ℝ) / 10 ^ 8 * (Y₀ : ℝ) := max_le hY1_tiny hz1_le
      have h2 : (10 : ℝ) * (Y₀ : ℝ) ≤ (lyapV s0 : ℝ) * (Y₀ : ℝ) := mul_le_mul_of_nonneg_right hV0_lo hY0_nn
      linarith only [hmax_le, h2, hY0_nn]
  · push Not at hn0
    by_cases hn1 : (z₁ : ℝ) ≤ ε * (Y₁ : ℝ)
    · unfold lyapFun; rw [if_pos hn1, if_neg (not_le.2 hn0)]
      have hY1_le : (Y₁ : ℝ) ≤ (71 / 6 : ℝ) * M0 := hgb.1
      have h1 : (lyapV s1 : ℝ) * (Y₁ : ℝ) ≤ 70 * ((71 / 6 : ℝ) * M0) :=
        mul_le_mul hV1_hi hY1_le hY1_nn (by norm_num)
      linarith only [h1, hM0_nn]
    · push Not at hn1
      unfold lyapFun; rw [if_neg (not_le.2 hn1), if_neg (not_le.2 hn0)]
      have hY1_tiny : (Y₁ : ℝ) ≤ (52 / 3 : ℝ) / 10 ^ 8 * M0 := by
        have : ε * (Y₁ : ℝ) ≤ ε * ((52 / 3 : ℝ) / 10 ^ 8 * M0) := by linarith only [hn1, hz1_tiny]
        exact le_of_mul_le_mul_left this hε
      have hz1_le : (z₁ : ℝ) ≤ (52 / 3 : ℝ) / 10 ^ 8 * M0 := by
        have : ε ≤ 1 := by linarith only [hε1000]
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 52 / 3 / 10 ^ 8)) hM0_nn
        linarith only [hz1_tiny, hm]
      have hmax_le : max (Y₁ : ℝ) (z₁ : ℝ) ≤ (52 / 3 : ℝ) / 10 ^ 8 * M0 := max_le hY1_tiny hz1_le
      linarith only [hmax_le, hM0_nn]
theorem exInfRP2 {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (hK0 : 5 ≤ K0) (hN1 : orb.N₀ ≤ N₁)
    (hno : NoU0Sm a b K0 N₁)
    {ε : ℝ} (hε : 0 < ε) (hε1000 : ε ≤ 1 / 1000)
    (hK0_eps : (10 ^ 8 : ℝ) / ε ≤ (K0 : ℝ))
    (hmax5 : ∀ n ≥ N₁, 5 < max (term a b n) (term a b (n + 1))) :
    ∀ J : ℕ, ∃ j ≥ J, isRegP2 orb hK0 hN1 hno ε j := by
  intro J
  by_contra hnone
  push Not at hnone
  set t := epIdx orb hK0 hN1 hno
  set L : ℕ → ℝ := fun k =>
    lyapFun ε (epNd orb hK0 hN1 hno ε k) (term a b (N₁ + t k)) (term a b (N₁ + t k + 1))
  have hL_le : ∀ m : ℕ, L (J + m) ≤ L J := by
    intro m
    induction m with
    | zero => exact le_refl _
    | succ m ih =>
      have hc := lyapCtr orb hK0 hN1 hno hε hε1000 hK0_eps hmax5 (J + m) (hnone (J + m) (by omega))
      have hL_nn : 0 ≤ L (J + m) := le_trans (by positivity) (tenMaxLy (by linarith) _ _ _)
      have : L (J + (m + 1)) = L (J + m + 1) := rfl
      rw [this]; nlinarith
  have ht_mono : ∀ m : ℕ, t J + m ≤ t (J + m) := by
    intro m
    induction m with
    | zero => exact le_refl _
    | succ m ih =>
      have hsp := epSp orb hK0 hN1 hno (J + m)
      have : t (J + (m + 1)) = t (J + m) + nxtIb orb hK0 hN1 hno (t (J + m)) + 1 := hsp.2.2.2.1
      omega
  obtain ⟨N_big, _, hbig⟩ := orb.unbounded (Nat.ceil (L J / 10) + 1)
  let m := N_big
  have hge : N_big ≤ N₁ + t (J + m) := by have := ht_mono m; omega
  have hgt := hbig (N₁ + t (J + m)) hge
  have h10 := tenMaxLy (by linarith : ε ≤ 1) (epNd orb hK0 hN1 hno ε (J + m))
    (term a b (N₁ + t (J + m))) (term a b (N₁ + t (J + m) + 1))
  have hmax_cast : (max (term a b (N₁ + t (J + m))) (term a b (N₁ + t (J + m) + 1)) : ℝ) =
      max (term a b (N₁ + t (J + m)) : ℝ) (term a b (N₁ + t (J + m) + 1) : ℝ) := by
    push_cast; rfl
  have hlt_r : ((Nat.ceil (L J / 10) + 1 : ℕ) : ℝ) <
      max (term a b (N₁ + t (J + m)) : ℝ) (term a b (N₁ + t (J + m) + 1) : ℝ) := by
    rw [← hmax_cast]; exact_mod_cast hgt
  have hceil : L J / 10 ≤ (Nat.ceil (L J / 10) : ℝ) := Nat.le_ceil _
  have hLJ := hL_le m
  push_cast at hlt_r
  linarith
def D_nat : Set ℝ :=
  Set.insert (0 : ℝ) (Set.range (fun n : ℕ => (1 : ℝ) / ((n + 5 : ℕ) : ℝ)))
lemma zero_mem_D_nat : (0 : ℝ) ∈ D_nat :=
  Set.mem_insert 0 _
lemma inv_nat_mem_D_nat {q : ℕ} (hq : 5 ≤ q) : (1 : ℝ) / (q : ℝ) ∈ D_nat := by
  refine Set.mem_insert_of_mem _ ⟨q - 5, ?_⟩
  dsimp only
  have : q - 5 + 5 = q := by omega
  rw [this]
lemma D_nat_nonneg {x : ℝ} (hx : x ∈ D_nat) : 0 ≤ x := by
  rcases hx with rfl | ⟨n, rfl⟩
  · exact le_refl 0
  · positivity
lemma isCompact_D_nat : IsCompact D_nat := by
  have htend : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 5 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => ((n + 5 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
      have : (fun n : ℕ => ((n + 5 : ℕ) : ℝ)) = (fun n : ℕ => (n : ℝ)) ∘ (fun n => n + 5) := rfl
      rw [this]
      exact tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 5)
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h1
  exact htend.isCompact_insert_range
lemma D_nat_isolated (n : ℕ) :
    ∃ r > 0, ∀ x ∈ D_nat, |x - 1 / ((n + 5 : ℕ) : ℝ)| < r → x = 1 / ((n + 5 : ℕ) : ℝ) := by
  let r : ℝ := 1 / (((n + 5 : ℕ) : ℝ) * ((n + 6 : ℕ) : ℝ))
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨r, hr, fun x hx hlt => ?_⟩
  rcases hx with rfl | ⟨m, rfl⟩
  · exfalso
    rw [zero_sub, abs_neg, abs_of_pos (by positivity)] at hlt
    have h1 : r ≤ 1 / ((n + 5 : ℕ) : ℝ) := by
      dsimp [r]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (1 : ℝ) ≤ ((n + 6 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 6 by omega)
      nlinarith [show (0 : ℝ) < ((n + 5 : ℕ) : ℝ) by positivity]
    linarith
  · by_contra hne
    have hmn : m ≠ n := fun h => hne (by rw [h])
    have hpos_m : (0 : ℝ) < ((m + 5 : ℕ) : ℝ) := by positivity
    have hpos_n : (0 : ℝ) < ((n + 5 : ℕ) : ℝ) := by positivity
    have hpos_n6 : (0 : ℝ) < ((n + 6 : ℕ) : ℝ) := by positivity
    rcases lt_or_gt_of_ne hmn with hmlt | hmgt
    · have hle : ((m + 5 : ℕ) : ℝ) ≤ ((n + 4 : ℕ) : ℝ) := by exact_mod_cast (show m + 5 ≤ n + 4 by omega)
      have hdiff : 1 / ((m + 5 : ℕ) : ℝ) - 1 / ((n + 5 : ℕ) : ℝ) =
          (((n + 5 : ℕ) : ℝ) - ((m + 5 : ℕ) : ℝ)) / (((m + 5 : ℕ) : ℝ) * ((n + 5 : ℕ) : ℝ)) := by
        field_simp
      have hge1 : (1 : ℝ) ≤ ((n + 5 : ℕ) : ℝ) - ((m + 5 : ℕ) : ℝ) := by
        have : ((m + 5 : ℕ) : ℝ) + 1 ≤ ((n + 5 : ℕ) : ℝ) := by exact_mod_cast (show m + 5 + 1 ≤ n + 5 by omega)
        linarith
      have hge_r : r ≤ 1 / ((m + 5 : ℕ) : ℝ) - 1 / ((n + 5 : ℕ) : ℝ) := by
        rw [hdiff]; dsimp [r]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hmn6 : ((m + 5 : ℕ) : ℝ) ≤ ((n + 6 : ℕ) : ℝ) := by exact_mod_cast (show m + 5 ≤ n + 6 by omega)
        have hm1 : 1 * (((m + 5 : ℕ) : ℝ) * ((n + 5 : ℕ) : ℝ)) ≤
            (((n + 5 : ℕ) : ℝ) - ((m + 5 : ℕ) : ℝ)) * (((n + 5 : ℕ) : ℝ) * ((n + 6 : ℕ) : ℝ)) :=
          mul_le_mul hge1 (by nlinarith only [hmn6, hpos_n]) (by positivity) (by linarith only [hge1])
        linarith only [hm1]
      rw [abs_of_pos (by linarith)] at hlt
      linarith
    · have hge_r : r ≤ 1 / ((n + 5 : ℕ) : ℝ) - 1 / ((m + 5 : ℕ) : ℝ) := by
        have h1 : 1 / ((m + 5 : ℕ) : ℝ) ≤ 1 / ((n + 6 : ℕ) : ℝ) :=
          one_div_le_one_div_of_le hpos_n6 (by exact_mod_cast (show n + 6 ≤ m + 5 by omega))
        have h2 : 1 / ((n + 5 : ℕ) : ℝ) - 1 / ((n + 6 : ℕ) : ℝ) = r := by
          dsimp [r]; field_simp; push_cast; ring
        linarith
      rw [abs_sub_comm, abs_of_pos (by linarith)] at hlt
      linarith
theorem rwo_compactness {r : ℕ} {f : (Fin r → ℝ) → ℝ}
    (hcont : ContinuousOn f (Set.pi Set.univ fun _ : Fin r => D_nat))
    (hmono : ∀ u v : Fin r → ℝ, (∀ i, u i ∈ D_nat) → (∀ i, v i ∈ D_nat) → (∀ i, u i ≤ v i) → f u ≤ f v)
    (T : ℝ) :
    ∃ δ > 0, ∀ u : Fin r → ℝ, (∀ i, u i ∈ D_nat) → f u < T → f u + δ ≤ T := by
  by_contra h
  push Not at h
  have hex : ∀ k : ℕ, ∃ u : Fin r → ℝ, (∀ i, u i ∈ D_nat) ∧ f u < T ∧ T - 1 / ((k + 1 : ℕ) : ℝ) < f u := by
    intro k
    obtain ⟨u, huD, hlt, hgt⟩ := h (1 / ((k + 1 : ℕ) : ℝ)) (by positivity)
    exact ⟨u, huD, hlt, by linarith⟩
  choose u huD hu_lt hu_gt using hex
  have hcomp : IsCompact (Set.pi Set.univ fun _ : Fin r => D_nat) :=
    isCompact_univ_pi (fun _ => isCompact_D_nat)
  obtain ⟨u_star, hu_star_mem, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq (fun k => fun i _ => huD k i)
  have hf_tend : Filter.Tendsto (fun k => f (u (φ k))) Filter.atTop (nhds (f u_star)) :=
    (hcont u_star hu_star_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_tend
        (Filter.Eventually.of_forall fun k i _ => huD (φ k) i))
  have hT_tend : Filter.Tendsto (fun k => f (u (φ k))) Filter.atTop (nhds T) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun k => T - 1 / (((φ k) + 1 : ℕ) : ℝ)) (h := fun _ => T) ?_ tendsto_const_nhds
      (fun k => le_of_lt (hu_gt (φ k))) (fun k => le_of_lt (hu_lt (φ k)))
    have h0 : Filter.Tendsto (fun k => 1 / (((φ k) + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      have htop : Filter.Tendsto (fun k => (((φ k) + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
        have : (fun k => (((φ k) + 1 : ℕ) : ℝ)) = (fun n : ℕ => (n : ℝ)) ∘ (fun n => n + 1) ∘ φ := rfl
        rw [this]
        exact tendsto_natCast_atTop_atTop.comp ((Filter.tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
      simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp htop
    simpa using tendsto_const_nhds.sub h0
  have hf_eq_T : f u_star = T := tendsto_nhds_unique hf_tend hT_tend
  have hge_coord : ∀ i : Fin r, ∃ Ki : ℕ, ∀ k ≥ Ki, u_star i ≤ u (φ k) i := by
    intro i
    have hi_mem : u_star i ∈ D_nat := hu_star_mem i trivial
    rcases hi_mem with h0 | ⟨n, hn⟩
    · exact ⟨0, fun k _ => by rw [h0]; exact D_nat_nonneg (huD (φ k) i)⟩
    · obtain ⟨rad, hrad, hiso⟩ := D_nat_isolated n
      have hci : Filter.Tendsto (fun k => u (φ k) i) Filter.atTop (nhds (u_star i)) :=
        (continuous_apply i).continuousAt.tendsto.comp hφ_tend
      obtain ⟨Ki, hKi⟩ := (Metric.tendsto_atTop.1 hci) rad hrad
      refine ⟨Ki, fun k hk => ?_⟩
      have hd := hKi k hk
      rw [Real.dist_eq, ← hn] at hd
      have heq := hiso (u (φ k) i) (huD (φ k) i) hd
      dsimp only at hn
      rw [heq, hn]
  choose Ki hKi using hge_coord
  let K : ℕ := Finset.univ.sup Ki
  have hall_le : ∀ i : Fin r, u_star i ≤ u (φ K) i := fun i => hKi i K (Finset.le_sup (Finset.mem_univ i))
  have hfle := hmono u_star (u (φ K)) (fun i => hu_star_mem i trivial) (fun i => huD (φ K) i) hall_le
  have hltK := hu_lt (φ K)
  linarith
noncomputable def p2Alpha (sa ya : Poly2) (u : ℝ) : ℝ :=
  if sa.c0 == 0 then (ya.c1 : ℝ) / (sa.c1 : ℝ)
  else ((ya.c0 : ℝ) + (ya.c1 : ℝ) * u) / ((sa.c0 : ℝ) + (sa.c1 : ℝ) * u)
noncomputable def p2Beta (sa sb ya yb : Poly2) (u : ℝ) : ℝ :=
  yb.evalR u 0 - p2Alpha sa ya u * sb.evalR u 0
lemma p2Alpha_nonneg (sa ya : Poly2) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ p2Alpha sa ya u := by
  unfold p2Alpha; split_ifs <;> positivity
lemma p2Alpha_mono {sa ya : Poly2}
    (hden : 0 < sa.c0 ∨ (0 < sa.c1 ∧ ya.c0 = 0))
    (hinc : ya.c0 * sa.c1 ≤ ya.c1 * sa.c0)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    p2Alpha sa ya u ≤ p2Alpha sa ya v := by
  unfold p2Alpha
  split_ifs with h0
  · exact le_refl _
  · have hsa0 : 0 < sa.c0 := by
      simp only [beq_iff_eq] at h0
      rcases hden with h | h <;> omega
    have hdu : 0 < (sa.c0 : ℝ) + (sa.c1 : ℝ) * u := by
      have : (0 : ℝ) < (sa.c0 : ℝ) := by exact_mod_cast hsa0
      have : (0 : ℝ) ≤ (sa.c1 : ℝ) * u := by positivity
      linarith
    have hdv : 0 < (sa.c0 : ℝ) + (sa.c1 : ℝ) * v := by
      have hv : 0 ≤ v := le_trans hu huv
      have : (0 : ℝ) < (sa.c0 : ℝ) := by exact_mod_cast hsa0
      have : (0 : ℝ) ≤ (sa.c1 : ℝ) * v := by positivity
      linarith
    rw [div_le_div_iff₀ hdu hdv]
    have hinc_r : (ya.c0 : ℝ) * (sa.c1 : ℝ) ≤ (ya.c1 : ℝ) * (sa.c0 : ℝ) := by exact_mod_cast hinc
    nlinarith
lemma p2Alpha_continuousOn {sa ya : Poly2} (hden : 0 < sa.c0 ∨ (0 < sa.c1 ∧ ya.c0 = 0)) :
    ContinuousOn (p2Alpha sa ya) D_nat := by
  unfold p2Alpha
  split_ifs with h0
  · exact continuousOn_const
  · have hsa0 : 0 < sa.c0 := by
      simp only [beq_iff_eq] at h0
      rcases hden with h | h <;> omega
    refine ContinuousOn.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) (fun u hu => ?_)
    have hnn := D_nat_nonneg hu
    have : (0 : ℝ) < (sa.c0 : ℝ) := by exact_mod_cast hsa0
    have : (0 : ℝ) ≤ (sa.c1 : ℝ) * u := by positivity
    linarith
def collectSym (s0 : TNode) : ℕ → SymSt → List SymSt
  | 0, st => [st]
  | fuel + 1, st =>
    st :: (nonIbEdges st.cur).flatMap (fun e => collectSym s0 fuel (stepSym s0 st e.1 e.2))
lemma checkSymNode_of_mem_collectSym {s0 : TNode} {fuel : ℕ} {st : SymSt}
    (htree : chkTree s0 fuel st = true) :
    ∀ x ∈ collectSym s0 fuel st, chkNode s0 x = true := by
  induction fuel generalizing st with
  | zero =>
    intro x hx
    simp only [collectSym, List.mem_singleton] at hx
    subst hx; exact chkTrNd htree
  | succ fuel ih =>
    intro x hx
    simp only [collectSym, List.mem_cons, List.mem_flatMap] at hx
    rcases hx with rfl | ⟨e, he, hmem⟩
    · exact chkTrNd htree
    · exact ih (checkSymTree_step htree he).2.2 x hmem
lemma mem_collectSym_mono {s0 : TNode} {fuel : ℕ} {st x : SymSt}
    (hx : x ∈ collectSym s0 fuel st) : x ∈ collectSym s0 (fuel + 1) st := by
  induction fuel generalizing st with
  | zero =>
    simp only [collectSym, List.mem_singleton] at hx
    subst hx; simp [collectSym]
  | succ fuel ih =>
    rw [collectSym] at hx
    rw [collectSym]
    simp only [List.mem_cons, List.mem_flatMap] at hx ⊢
    rcases hx with rfl | ⟨e, he, hmem⟩
    · left; rfl
    · right; exact ⟨e, he, ih hmem⟩
lemma exMemCol {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (hK0 : 5 ≤ K0) (hN1 : orb.N₀ ≤ N₁)
    (hno : NoU0Sm a b K0 N₁)
    {start : ℕ} {s0 : TNode} (hs0_auto : orbA a b K0 N₁ start = s0.toAuto)
    {r : ℕ} (hr8 : r ≤ 8) (hnib : ∀ i < r, orbK a b K0 N₁ (start + i) ≠ .Ib) :
    (exSym a b K0 N₁ s0 start r).1 ∈ collectSym s0 8 (SymSt.init s0) := by
  have htr := orbit_track orb hK0 hN1 hno
  have hcur_all : ∀ m ≤ r, (exSym a b K0 N₁ s0 start m).1.cur = orbA a b K0 N₁ (start + m) := by
    intro m hm
    induction m with
    | zero => simp [exSym, SymSt.init, hs0_auto]
    | succ m ih =>
      have hn := hnib m (by omega)
      dsimp only [exSym]
      cases hk : orbK a b K0 N₁ (start + m) with
      | Ib => exact absurd hk hn
      | pr | p2 | p3_odd | p3_ev | pq => simp [stepSym, Nat.add_assoc]
  have hstep_mem : ∀ k m, m + k = r →
      (exSym a b K0 N₁ s0 start r).1 ∈ collectSym s0 k (exSym a b K0 N₁ s0 start m).1 := by
    intro k
    induction k with
    | zero =>
      intro m hm; have : m = r := by omega
      subst this; simp [collectSym]
    | succ k ih =>
      intro m hm
      have hih := ih (m + 1) (by omega)
      have hn : orbK a b K0 N₁ (start + m) ≠ .Ib := hnib m (by omega)
      have hedge : (orbA a b K0 N₁ (start + m + 1), orbK a b K0 N₁ (start + m)) ∈
          nonIbEdges (exSym a b K0 N₁ s0 start m).1.cur := by
        rw [hcur_all m (by omega)]
        exact (htr (start + m)).2.2.2 hn
      simp only [collectSym, List.mem_cons, List.mem_flatMap]
      right
      refine ⟨(orbA a b K0 N₁ (start + m + 1), orbK a b K0 N₁ (start + m)), hedge, ?_⟩
      exact hih
  have hbase := hstep_mem r 0 (by omega)
  have hpad : ∀ (n : ℕ) {f : ℕ} {x : SymSt}, x ∈ collectSym s0 f (SymSt.init s0) →
      x ∈ collectSym s0 (f + n) (SymSt.init s0) := by
    intro n
    induction n with
    | zero => intro _ _ hx; exact hx
    | succ n ih => intro f x hx; exact mem_collectSym_mono (ih hx)
  have h8 : r + (8 - r) = 8 := by omega
  rw [← h8]
  exact hpad (8 - r) hbase
def reachSet : Set (TNode × SymSt) :=
  { p | p.1 ∈ allTNs ∧ p.2 ∈ collectSym p.1 8 (SymSt.init p.1) }
lemma reachFin : reachSet.Finite := by
  refine (allTNs.finite_toSet.biUnion fun s0 _ =>
    ((collectSym s0 8 (SymSt.init s0)).map fun st => (s0, st)).finite_toSet).subset ?_
  rintro ⟨s0, st⟩ ⟨hs0, hst⟩
  exact Set.mem_biUnion hs0 (List.mem_map.2 ⟨st, hst, rfl⟩)
noncomputable def allReach : Finset (TNode × SymSt) :=
  reachFin.toFinset
lemma memReach (s0 : TNode) (st : SymSt) :
    (s0, st) ∈ allReach ↔ s0 ∈ allTNs ∧ st ∈ collectSym s0 8 (SymSt.init s0) := by
  unfold allReach
  rw [Set.Finite.mem_toFinset]
  rfl
noncomputable def p2Outs : Finset (Poly2 × Poly2) :=
  allReach.biUnion fun p =>
    match p.2.p2Data with
    | none => ∅
    | some (sa, _) => {(sa, p.2.ya)}
noncomputable def np2Yas : Finset Poly2 :=
  allReach.image fun p => p.2.ya
noncomputable def p2Ins : Finset Poly2 :=
  allReach.biUnion fun p =>
    match p.2.p2Data with
    | none => ∅
    | some (sa, _) => {sa}
lemma allP2OutPairs_ok : ∀ q ∈ p2Outs,
    (0 < q.1.c0 ∨ (0 < q.1.c1 ∧ q.2.c0 = 0)) ∧ q.2.c0 * q.1.c1 ≤ q.2.c1 * q.1.c0 := by
  intro q hq
  unfold p2Outs at hq
  rw [Finset.mem_biUnion] at hq
  obtain ⟨⟨s0, st⟩, hmem, hq'⟩ := hq
  cases hp2 : st.p2Data with
  | none => rw [hp2] at hq'; simp at hq'
  | some ps =>
    rcases ps with ⟨sa, sb⟩
    rw [hp2, Finset.mem_singleton] at hq'
    subst hq'
    obtain ⟨hs0', hst_col⟩ := (memReach s0 st).1 hmem
    have htree := List.all_eq_true.1 all_sym_trees_ok s0 hs0'
    have hns := chkNdSp (checkSymNode_of_mem_collectSym htree st hst_col)
    have hp2s := hns.p2 sa sb hp2
    exact ⟨hp2s.den_pos, hp2s.inc⟩
noncomputable def dyadicTarget : Fin 7 → ℝ
  | ⟨0, _⟩ => 1 / 8
  | ⟨1, _⟩ => 1 / 4
  | ⟨2, _⟩ => 1 / 2
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 4
  | ⟨6, _⟩ => 8
lemma exists_dyadicTarget_of_pow_two_ratio {m₀ m₁ : ℕ}
    (hlo : (1 / 16 : ℝ) < ((2 ^ m₁ : ℕ) : ℝ) / ((2 ^ m₀ : ℕ) : ℝ))
    (hhi : ((2 ^ m₁ : ℕ) : ℝ) / ((2 ^ m₀ : ℕ) : ℝ) < 16) :
    ∃ i : Fin 7, ((2 ^ m₁ : ℕ) : ℝ) / ((2 ^ m₀ : ℕ) : ℝ) = dyadicTarget i := by
  have h2m0 : (0 : ℝ) < ((2 ^ m₀ : ℕ) : ℝ) := by positivity
  have hlo' : ((2 ^ m₀ : ℕ) : ℝ) < 16 * ((2 ^ m₁ : ℕ) : ℝ) := by
    rw [lt_div_iff₀ h2m0] at hlo; linarith
  have hhi' : ((2 ^ m₁ : ℕ) : ℝ) < 16 * ((2 ^ m₀ : ℕ) : ℝ) := by
    rw [div_lt_iff₀ h2m0] at hhi; linarith
  have hlo_n : 2 ^ m₀ < 2 ^ (m₁ + 4) := by
    have : ((2 ^ m₀ : ℕ) : ℝ) < ((2 ^ (m₁ + 4) : ℕ) : ℝ) := by
      push_cast at hlo' ⊢; rw [pow_add]; norm_num; linarith
    exact_mod_cast this
  have hhi_n : 2 ^ m₁ < 2 ^ (m₀ + 4) := by
    have : ((2 ^ m₁ : ℕ) : ℝ) < ((2 ^ (m₀ + 4) : ℕ) : ℝ) := by
      push_cast at hhi' ⊢; rw [pow_add]; norm_num; linarith
    exact_mod_cast this
  have hm0_lt : m₀ < m₁ + 4 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 hlo_n
  have hm1_lt : m₁ < m₀ + 4 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 hhi_n
  have hcases : (m₁ + 3 = m₀) ∨ (m₁ + 2 = m₀) ∨ (m₁ + 1 = m₀) ∨ (m₁ = m₀) ∨
      (m₁ = m₀ + 1) ∨ (m₁ = m₀ + 2) ∨ (m₁ = m₀ + 3) := by omega
  rcases hcases with h | h | h | h | h | h | h
  · refine ⟨⟨0, by decide⟩, ?_⟩; rw [← h]; push_cast; rw [pow_add]; norm_num [dyadicTarget]; field_simp
  · refine ⟨⟨1, by decide⟩, ?_⟩; rw [← h]; push_cast; rw [pow_add]; norm_num [dyadicTarget]; field_simp
  · refine ⟨⟨2, by decide⟩, ?_⟩; rw [← h]; push_cast; rw [pow_add]; norm_num [dyadicTarget]; field_simp
  · refine ⟨⟨3, by decide⟩, ?_⟩; rw [h]; norm_num [dyadicTarget]
  · refine ⟨⟨4, by decide⟩, ?_⟩; rw [h]; push_cast; rw [pow_add]; norm_num [dyadicTarget]
  · refine ⟨⟨5, by decide⟩, ?_⟩; rw [h]; push_cast; rw [pow_add]; norm_num [dyadicTarget]
  · refine ⟨⟨6, by decide⟩, ?_⟩; rw [h]; push_cast; rw [pow_add]; norm_num [dyadicTarget]
theorem exists_delta1 :
    ∃ Δ₁ : ℝ, 0 < Δ₁ ∧
      ∀ (pOut : Poly2 × Poly2) (_ : pOut ∈ p2Outs)
        (t : ℕ) (_ : t ≤ 800)
        (seq : Fin t → Poly2) (_ : ∀ i, seq i ∈ np2Yas)
        (pIn : Poly2) (_ : pIn ∈ p2Ins)
        (u0 : ℝ) (_ : u0 ∈ D_nat)
        (us : Fin t → ℝ × ℝ) (_ : ∀ i, (us i).1 ∈ D_nat ∧ (us i).2 ∈ D_nat)
        (u_end : ℝ) (_ : u_end ∈ D_nat)
        (ti : Fin 7),
        let M := p2Alpha pOut.1 pOut.2 u0 * (∏ i : Fin t, (seq i).evalR (us i).1 (us i).2) * pIn.evalR u_end 0
        M < dyadicTarget ti → M + Δ₁ ≤ dyadicTarget ti := by
  let Cfg := p2Outs × (Σ t : Fin 801, Fin t.val → np2Yas) × p2Ins × Fin 7
  have hper : ∀ cfg : Cfg, ∃ δ > 0,
      ∀ (u : Fin (2 * cfg.2.1.1.val + 2) → ℝ), (∀ k, u k ∈ D_nat) →
        let M := p2Alpha cfg.1.1.1 cfg.1.1.2 (u ⟨0, by omega⟩) *
          (∏ i : Fin cfg.2.1.1.val, (cfg.2.1.2 i).1.evalR (u ⟨2 * i.val + 1, by omega⟩) (u ⟨2 * i.val + 2, by omega⟩)) *
          cfg.2.2.1.1.evalR (u ⟨2 * cfg.2.1.1.val + 1, by omega⟩) 0
        M < dyadicTarget cfg.2.2.2 → M + δ ≤ dyadicTarget cfg.2.2.2 := by
    rintro ⟨⟨pOut, hpOut⟩, ⟨⟨t, ht⟩, seq⟩, ⟨pIn, hpIn⟩, ti⟩
    have hpOut_ok := allP2OutPairs_ok pOut hpOut
    let f : (Fin (2 * t + 2) → ℝ) → ℝ := fun u =>
      p2Alpha pOut.1 pOut.2 (u ⟨0, by omega⟩) *
      (∏ i : Fin t, (seq i).1.evalR (u ⟨2 * i.val + 1, by omega⟩) (u ⟨2 * i.val + 2, by omega⟩)) *
      pIn.evalR (u ⟨2 * t + 1, by omega⟩) 0
    have hcont : ContinuousOn f (Set.pi Set.univ fun _ : Fin (2 * t + 2) => D_nat) := by
      refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
      · exact (p2Alpha_continuousOn hpOut_ok.1).comp (continuous_apply _).continuousOn (fun u hu => hu _ trivial)
      · refine continuousOn_finsetProd _ fun i _ => ?_
        unfold Poly2.evalR
        have hc1 : ContinuousOn (fun u : Fin (2 * t + 2) → ℝ => u ⟨2 * i.val + 1, by omega⟩)
            (Set.pi Set.univ fun _ : Fin (2 * t + 2) => D_nat) :=
          (continuous_apply _).continuousOn
        have hc2 : ContinuousOn (fun u : Fin (2 * t + 2) → ℝ => u ⟨2 * i.val + 2, by omega⟩)
            (Set.pi Set.univ fun _ : Fin (2 * t + 2) => D_nat) :=
          (continuous_apply _).continuousOn
        exact (((continuousOn_const.add (continuousOn_const.mul hc1)).add
          (continuousOn_const.mul hc2)).add ((continuousOn_const.mul hc1).mul hc2)).div_const 18
      · unfold Poly2.evalR
        have hc : ContinuousOn (fun u : Fin (2 * t + 2) → ℝ => u ⟨2 * t + 1, by omega⟩)
            (Set.pi Set.univ fun _ : Fin (2 * t + 2) => D_nat) :=
          (continuous_apply _).continuousOn
        exact (((continuousOn_const.add (continuousOn_const.mul hc)).add
          continuousOn_const).add ((continuousOn_const.mul hc).mul continuousOn_const)).div_const 18
    have hmono : ∀ u v : Fin (2 * t + 2) → ℝ, (∀ k, u k ∈ D_nat) → (∀ k, v k ∈ D_nat) →
        (∀ k, u k ≤ v k) → f u ≤ f v := by
      intro u v hu hv huv
      dsimp only [f]
      have h1 := p2Alpha_mono hpOut_ok.1 hpOut_ok.2 (D_nat_nonneg (hu ⟨0, by omega⟩)) (huv ⟨0, by omega⟩)
      have h2 : ∏ i : Fin t, (seq i).1.evalR (u ⟨2 * i.val + 1, by omega⟩) (u ⟨2 * i.val + 2, by omega⟩) ≤
          ∏ i : Fin t, (seq i).1.evalR (v ⟨2 * i.val + 1, by omega⟩) (v ⟨2 * i.val + 2, by omega⟩) :=
        Finset.prod_le_prod (fun i _ => (seq i).1.evalR_nonneg (D_nat_nonneg (hu _)) (D_nat_nonneg (hu _)))
          (fun i _ => (seq i).1.evalR_mono (D_nat_nonneg (hu _)) (D_nat_nonneg (hu _)) (huv _) (huv _))
      have h3 := pIn.evalR_mono (D_nat_nonneg (hu ⟨2 * t + 1, by omega⟩)) (le_refl 0) (huv ⟨2 * t + 1, by omega⟩) (le_refl 0)
      have h1nn := p2Alpha_nonneg pOut.1 pOut.2 (D_nat_nonneg (hu ⟨0, by omega⟩))
      have h2nn : 0 ≤ ∏ i : Fin t, (seq i).1.evalR (u ⟨2 * i.val + 1, by omega⟩) (u ⟨2 * i.val + 2, by omega⟩) :=
        Finset.prod_nonneg (fun i _ => (seq i).1.evalR_nonneg (D_nat_nonneg (hu _)) (D_nat_nonneg (hu _)))
      have h3nn := pIn.evalR_nonneg (D_nat_nonneg (hu ⟨2 * t + 1, by omega⟩)) (le_refl 0)
      exact mul_le_mul (mul_le_mul h1 h2 h2nn (le_trans h1nn h1)) h3 h3nn
        (mul_nonneg (le_trans h1nn h1) (le_trans h2nn h2))
    exact rwo_compactness hcont hmono (dyadicTarget ti)
  choose δ hδ_pos hδ_spec using hper
  by_cases hne : (Finset.univ : Finset Cfg).Nonempty
  · refine ⟨(Finset.univ : Finset Cfg).inf' hne δ, ?_, ?_⟩
    · rw [Finset.lt_inf'_iff]; intro c _; exact hδ_pos c
    · intro pOut hpOut t ht seq hseq pIn hpIn u0 hu0 us hus u_end huend ti
      dsimp only
      intro hlt
      let cfg : Cfg := (⟨pOut, hpOut⟩, ⟨⟨t, by omega⟩, fun i => ⟨seq i, hseq i⟩⟩, ⟨pIn, hpIn⟩, ti)
      let u : Fin (2 * t + 2) → ℝ := fun k =>
        if h0 : k.val = 0 then u0
        else if hend : k.val = 2 * t + 1 then u_end
        else if k.val % 2 = 1 then (us ⟨(k.val - 1) / 2, by omega⟩).1
        else (us ⟨(k.val - 2) / 2, by omega⟩).2
      have huD : ∀ k, u k ∈ D_nat := by
        intro k; dsimp only [u]
        split_ifs
        · exact hu0
        · exact huend
        · exact (hus _).1
        · exact (hus _).2
      have hspec := hδ_spec cfg u huD
      have hMeq : p2Alpha pOut.1 pOut.2 (u ⟨0, by omega⟩) *
          (∏ i : Fin t, (seq i).evalR (u ⟨2 * i.val + 1, by omega⟩) (u ⟨2 * i.val + 2, by omega⟩)) *
          pIn.evalR (u ⟨2 * t + 1, by omega⟩) 0 =
          p2Alpha pOut.1 pOut.2 u0 * (∏ i : Fin t, (seq i).evalR (us i).1 (us i).2) * pIn.evalR u_end 0 := by
        congr 1
        · congr 1
          apply Finset.prod_congr rfl; intro i _
          have h1 : u ⟨2 * i.val + 1, by omega⟩ = (us i).1 := by
            dsimp only [u]
            rw [dif_neg (by omega), dif_neg (by omega), if_pos (by omega)]
            congr 2; exact Fin.ext (by dsimp only; omega)
          have h2 : u ⟨2 * i.val + 2, by omega⟩ = (us i).2 := by
            dsimp only [u]
            rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega)]
            congr 2; exact Fin.ext (by dsimp only; omega)
          rw [h1, h2]
        · congr 1; dsimp only [u]; rw [dif_neg (by omega), dif_pos rfl]
      have hinf_le : (Finset.univ : Finset Cfg).inf' hne δ ≤ δ cfg := Finset.inf'_le δ (Finset.mem_univ cfg)
      dsimp only [cfg] at hspec
      rw [hMeq] at hspec
      linarith [hspec hlt]
  · refine ⟨1, zero_lt_one, fun pOut hpOut t ht seq hseq pIn hpIn _ _ _ _ _ _ ti => ?_⟩
    exfalso
    exact hne ⟨(⟨pOut, hpOut⟩, ⟨⟨t, by omega⟩, fun i => ⟨seq i, hseq i⟩⟩, ⟨pIn, hpIn⟩, ti), Finset.mem_univ _⟩
lemma pow_two_ratio_le_one_of_lt_two {m₀ m₁ : ℕ}
    (hlt : ((2 ^ m₁ : ℕ) : ℝ) < 2 * ((2 ^ m₀ : ℕ) : ℝ)) :
    ((2 ^ m₁ : ℕ) : ℝ) ≤ ((2 ^ m₀ : ℕ) : ℝ) := by
  have hnat : 2 ^ m₁ < 2 ^ (m₀ + 1) := by
    have : ((2 ^ m₁ : ℕ) : ℝ) < ((2 ^ (m₀ + 1) : ℕ) : ℝ) := by push_cast at hlt ⊢; rw [pow_succ]; linarith
    exact_mod_cast this
  have hm : m₁ ≤ m₀ := by
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 hnat; omega
  exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm
lemma pow_two_ratio_le_four_of_lt_eight {m₀ m₁ : ℕ}
    (hlt : ((2 ^ m₁ : ℕ) : ℝ) < 8 * ((2 ^ m₀ : ℕ) : ℝ)) :
    ((2 ^ m₁ : ℕ) : ℝ) ≤ 4 * ((2 ^ m₀ : ℕ) : ℝ) := by
  have hnat : 2 ^ m₁ < 2 ^ (m₀ + 3) := by
    have : ((2 ^ m₁ : ℕ) : ℝ) < ((2 ^ (m₀ + 3) : ℕ) : ℝ) := by push_cast at hlt ⊢; rw [pow_add]; norm_num; linarith
    exact_mod_cast this
  have hm : m₁ ≤ m₀ + 2 := by
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 hnat; omega
  have hpow : 2 ^ m₁ ≤ 2 ^ (m₀ + 2) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm
  have : ((2 ^ m₁ : ℕ) : ℝ) ≤ ((2 ^ (m₀ + 2) : ℕ) : ℝ) := by exact_mod_cast hpow
  push_cast at this ⊢; rw [pow_add] at this; norm_num at this; linarith
lemma not_pow_two_between_two_and_four {m₀ m₁ : ℕ}
    (hlo : 2 * ((2 ^ m₀ : ℕ) : ℝ) < ((2 ^ m₁ : ℕ) : ℝ))
    (hhi : ((2 ^ m₁ : ℕ) : ℝ) < 4 * ((2 ^ m₀ : ℕ) : ℝ)) : False := by
  have h1 : 2 ^ (m₀ + 1) < 2 ^ m₁ := by
    have : ((2 ^ (m₀ + 1) : ℕ) : ℝ) < ((2 ^ m₁ : ℕ) : ℝ) := by push_cast at hlo ⊢; rw [pow_succ]; linarith
    exact_mod_cast this
  have h2 : 2 ^ m₁ < 2 ^ (m₀ + 2) := by
    have : ((2 ^ m₁ : ℕ) : ℝ) < ((2 ^ (m₀ + 2) : ℕ) : ℝ) := by push_cast at hhi ⊢; rw [pow_add]; norm_num; linarith
    exact_mod_cast this
  have hm1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 h1
  have hm2 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 h2
  omega
lemma pow_99_100_800_le : ((99 / 100 : ℝ) ^ 800) ≤ 1 / 2000 := by
  have h70 : ((99 / 100 : ℝ) ^ 70) ≤ 1 / 2 := by norm_num
  have h770 : ((99 / 100 : ℝ) ^ 770) ≤ (1 / 2 : ℝ) ^ 11 := by
    rw [show (770 : ℕ) = 70 * 11 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h70 11
  have h30 : ((99 / 100 : ℝ) ^ 30) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have h800 : ((99 / 100 : ℝ) ^ 800) = ((99 / 100 : ℝ) ^ 770) * ((99 / 100 : ℝ) ^ 30) := by
    rw [← pow_add]
  rw [h800]
  have h2048 : (1 / 2 : ℝ) ^ 11 ≤ 1 / 2000 := by norm_num
  have hmul := mul_le_mul h770 h30 (by positivity) (by positivity)
  rw [mul_one] at hmul
  exact le_trans hmul h2048
lemma p2_node_decomp {s0 : TNode} {st : SymSt} {sa sb : Poly2} {u0 u1 Y₀ z₀ Y₁ P2 : ℝ}
    (hnode : chkNode s0 st = true) (hp2 : st.p2Data = some (sa, sb))
    (hu0l : 0 ≤ u0) (hu0u : u0 ≤ 1 / (st.q0 : ℝ))
    (hY1 : Y₁ = st.ya.evalR u0 u1 * Y₀ + st.yb.evalR u0 u1 * z₀)
    (hP2 : P2 = sa.evalR u0 u1 * Y₀ + sb.evalR u0 u1 * z₀) :
    Y₁ = p2Alpha sa st.ya u0 * P2 + p2Beta sa sb st.ya st.yb u0 * z₀ ∧
    0 ≤ p2Alpha sa st.ya u0 ∧ p2Alpha sa st.ya u0 ≤ 2 ∧
    |p2Beta sa sb st.ya st.yb u0| ≤ 3 ∧
    (0 ≤ p2Beta sa sb st.ya st.yb u0 ∨
      (p2Beta sa sb st.ya st.yb u0 ≤ 0 ∧
        ∀ sp ∈ ibEdges st.cur,
          let spN := nxtT st sp
          p2Alpha sa st.ya u0 * mAnyR spN < 198 / 100 ∨
          (isS12 s0 = true ∧ p2Alpha sa st.ya u0 * mAnyR spN ≤ 4) ∨
          (isLS spN = true ∧ p2Alpha sa st.ya u0 = 2 / 3))) := by
  have hns := chkNdSp hnode
  have hp2s := hns.p2 sa sb hp2
  have hq0r : (0 : ℝ) < (st.q0 : ℝ) := by exact_mod_cast hns.q0_pos
  have hu0q0 : u0 * (st.q0 : ℝ) ≤ 1 := by
    have := (le_div_iff₀ hq0r).1 hu0u; linarith
  have hsa_nu1 := hp2s.sa_noU1
  have hsb_nu1 := hp2s.sb_noU1
  have hya_nu1 := hp2s.ya_noU1
  have hyb_nu1 := hp2s.yb_noU1
  have hden_disj := hp2s.den_pos
  have hinc := hp2s.inc
  have halph_le2 := hp2s.alpha_le2
  have hbeta_sign := hp2s.beta_sign
  have hbeta_bd := hp2s.beta_bd
  have hya_eq : st.ya.evalR u0 u1 = p2Alpha sa st.ya u0 * sa.evalR u0 u1 := by
    rw [Poly2.evalR_eq_of_noU1 hya_nu1 u0 u1 0, Poly2.evalR_eq_of_noU1 hsa_nu1 u0 u1 0]
    unfold Poly2.evalR p2Alpha
    have hcya : st.ya.c2 = 0 ∧ st.ya.c12 = 0 := by unfold Poly2.noU1 at hya_nu1; simp_all
    have hcsa : sa.c2 = 0 ∧ sa.c12 = 0 := by unfold Poly2.noU1 at hsa_nu1; simp_all
    rw [hcya.1, hcya.2, hcsa.1, hcsa.2]; simp only [Nat.cast_zero, zero_mul, add_zero]
    split_ifs with h0
    · simp only [beq_iff_eq] at h0
      have hya0 : st.ya.c0 = 0 := by rcases hden_disj with h | h <;> omega
      have hsa1 : (sa.c1 : ℝ) ≠ 0 := by
        have : 0 < sa.c1 := by rcases hden_disj with h | h <;> omega
        exact_mod_cast this.ne'
      rw [h0, hya0]; simp only [Nat.cast_zero, zero_add]; field_simp
    · simp only [beq_iff_eq] at h0
      have hsa0 : 0 < sa.c0 := by rcases hden_disj with h | h <;> omega
      have hden_pos : (0 : ℝ) < (sa.c0 : ℝ) + (sa.c1 : ℝ) * u0 := by
        have : (0 : ℝ) < (sa.c0 : ℝ) := by exact_mod_cast hsa0
        have : (0 : ℝ) ≤ (sa.c1 : ℝ) * u0 := by positivity
        linarith
      field_simp [hden_pos.ne']
  have hY1_decomp : Y₁ = p2Alpha sa st.ya u0 * P2 + p2Beta sa sb st.ya st.yb u0 * z₀ := by
    rw [hY1, hP2, hya_eq]
    unfold p2Beta
    rw [Poly2.evalR_eq_of_noU1 hyb_nu1 u0 u1 0, Poly2.evalR_eq_of_noU1 hsb_nu1 u0 u1 0]
    ring
  have halpha_le_cap : p2Alpha sa st.ya u0 ≤
      ((if sa.c0 == 0 then st.ya.c1 else st.ya.c0 * st.q0 + st.ya.c1 : ℕ) : ℝ) /
      ((if sa.c0 == 0 then sa.c1 else sa.c0 * st.q0 + sa.c1 : ℕ) : ℝ) := by
    have hm := p2Alpha_mono hden_disj hinc hu0l hu0u
    refine le_trans hm ?_
    unfold p2Alpha
    split_ifs with h0
    · exact le_refl _
    · push_cast; field_simp [hq0r.ne']; exact le_refl _
  have halpha_le2 : p2Alpha sa st.ya u0 ≤ 2 := by
    refine le_trans halpha_le_cap ?_
    have hden_p : (0 : ℝ) < ((if sa.c0 == 0 then sa.c1 else sa.c0 * st.q0 + sa.c1 : ℕ) : ℝ) := by
      split_ifs with h0
      · simp only [beq_iff_eq] at h0; exact_mod_cast (by rcases hden_disj with h | h <;> omega : 0 < sa.c1)
      · simp only [beq_iff_eq] at h0
        have hsa0 : 0 < sa.c0 := by rcases hden_disj with h | h <;> omega
        have hq0p : 0 < st.q0 := hns.q0_pos
        exact_mod_cast (show 0 < sa.c0 * st.q0 + sa.c1 by nlinarith only [hsa0, hq0p])
    rw [div_le_iff₀ hden_p]
    exact_mod_cast halph_le2
  set k0 : ℤ := (st.yb.c0 : ℤ) * sa.c0 - (st.ya.c0 : ℤ) * sb.c0
  set k1 : ℤ := (st.yb.c0 : ℤ) * sa.c1 + (st.yb.c1 : ℤ) * sa.c0 -
                (st.ya.c0 : ℤ) * sb.c1 - (st.ya.c1 : ℤ) * sb.c0
  set k2 : ℤ := (st.yb.c1 : ℤ) * sa.c1 - (st.ya.c1 : ℤ) * sb.c1
  have hbeta_formula : (sa.c0 = 0 → p2Beta sa sb st.ya st.yb u0 = ((k1 : ℝ) + (k2 : ℝ) * u0) / (18 * (sa.c1 : ℝ))) ∧
      (sa.c0 ≠ 0 → p2Beta sa sb st.ya st.yb u0 =
        ((k0 : ℝ) + (k1 : ℝ) * u0 + (k2 : ℝ) * u0 ^ 2) / (18 * ((sa.c0 : ℝ) + (sa.c1 : ℝ) * u0))) := by
    have hcyb : st.yb.c2 = 0 ∧ st.yb.c12 = 0 := by unfold Poly2.noU1 at hyb_nu1; simp_all
    have hcsb : sb.c2 = 0 ∧ sb.c12 = 0 := by unfold Poly2.noU1 at hsb_nu1; simp_all
    constructor
    · intro h0
      have hya0 : st.ya.c0 = 0 := by rcases hden_disj with h | h <;> omega
      have hsa1 : (sa.c1 : ℝ) ≠ 0 := by exact_mod_cast (show sa.c1 ≠ 0 by rcases hden_disj with h | h <;> omega)
      unfold p2Beta p2Alpha Poly2.evalR
      simp only [h0, hcyb.1, hcyb.2, hcsb.1, hcsb.2, beq_self_eq_true, ↓reduceIte,
        Nat.cast_zero, zero_mul, mul_zero, add_zero]
      dsimp only [k1, k2]; rw [h0, hya0]; push_cast; field_simp; ring
    · intro h0
      have hsa0 : 0 < sa.c0 := by omega
      have hden_pos : (0 : ℝ) < (sa.c0 : ℝ) + (sa.c1 : ℝ) * u0 := by
        have : (0 : ℝ) < (sa.c0 : ℝ) := by exact_mod_cast hsa0
        have : (0 : ℝ) ≤ (sa.c1 : ℝ) * u0 := by positivity
        linarith
      unfold p2Beta p2Alpha Poly2.evalR
      rw [if_neg (by simp [h0]), hcyb.1, hcyb.2, hcsb.1, hcsb.2]
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      dsimp only [k0, k1, k2]; push_cast; field_simp [hden_pos.ne']; ring
  have hbeta_abs : |p2Beta sa sb st.ya st.yb u0| ≤ 3 := by
    by_cases h0 : sa.c0 = 0
    · rw [hbeta_formula.1 h0]
      have hsa1p : (0 : ℝ) < (sa.c1 : ℝ) := by exact_mod_cast (show 0 < sa.c1 by rcases hden_disj with h | h <;> omega)
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 18 * (sa.c1 : ℝ)), div_le_iff₀ (by positivity)]
      have hbd : k1.natAbs * st.q0 + k2.natAbs ≤ 3 * sa.c1 * st.q0 * 18 := by
        have := hbeta_bd; dsimp only at this; rw [if_pos h0] at this; exact this.2
      have hbd_r : |(k1 : ℝ)| * (st.q0 : ℝ) + |(k2 : ℝ)| ≤ 3 * (sa.c1 : ℝ) * (st.q0 : ℝ) * 18 := by
        have h1 : |(k1 : ℝ)| = (k1.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have h2 : |(k2 : ℝ)| = (k2.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [h1, h2]; exact_mod_cast hbd
      have htri : |(k1 : ℝ) + (k2 : ℝ) * u0| ≤ |(k1 : ℝ)| + |(k2 : ℝ)| * u0 := by
        calc |(k1 : ℝ) + (k2 : ℝ) * u0| ≤ |(k1 : ℝ)| + |(k2 : ℝ) * u0| := abs_add_le _ _
          _ = |(k1 : ℝ)| + |(k2 : ℝ)| * u0 := by rw [abs_mul, abs_of_nonneg hu0l]
      have hmul : (|(k1 : ℝ)| + |(k2 : ℝ)| * u0) * (st.q0 : ℝ) ≤ |(k1 : ℝ)| * (st.q0 : ℝ) + |(k2 : ℝ)| := by
        have hm := mul_le_mul_of_nonneg_left hu0q0 (abs_nonneg (k2 : ℝ))
        linarith only [hm]
      have hfinal : (|(k1 : ℝ) + (k2 : ℝ) * u0|) * (st.q0 : ℝ) ≤ (3 * (18 * (sa.c1 : ℝ))) * (st.q0 : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right htri hq0r.le
        linarith only [hm, hmul, hbd_r]
      exact le_of_mul_le_mul_right hfinal hq0r
    · rw [hbeta_formula.2 h0]
      have hsa0p : (0 : ℝ) < (sa.c0 : ℝ) := by exact_mod_cast (show 0 < sa.c0 by omega)
      have hden_pos : (0 : ℝ) < (sa.c0 : ℝ) + (sa.c1 : ℝ) * u0 := by
        have hnn : (0 : ℝ) ≤ (sa.c1 : ℝ) * u0 := by positivity
        linarith only [hsa0p, hnn]
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 18 * ((sa.c0 : ℝ) + (sa.c1 : ℝ) * u0)),
          div_le_iff₀ (by positivity)]
      have hbd : k0.natAbs * st.q0 * st.q0 + k1.natAbs * st.q0 + k2.natAbs ≤
          3 * sa.c0 * st.q0 * st.q0 * 18 := by
        have := hbeta_bd; dsimp only at this; rw [if_neg h0] at this; exact this
      have hbd_r : |(k0 : ℝ)| * (st.q0 : ℝ) ^ 2 + |(k1 : ℝ)| * (st.q0 : ℝ) + |(k2 : ℝ)| ≤
          3 * (sa.c0 : ℝ) * (st.q0 : ℝ) ^ 2 * 18 := by
        have h0' : |(k0 : ℝ)| = (k0.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have h1' : |(k1 : ℝ)| = (k1.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have h2' : |(k2 : ℝ)| = (k2.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [h0', h1', h2']
        have : ((k0.natAbs * st.q0 * st.q0 + k1.natAbs * st.q0 + k2.natAbs : ℕ) : ℝ) ≤
            ((3 * sa.c0 * st.q0 * st.q0 * 18 : ℕ) : ℝ) := by exact_mod_cast hbd
        push_cast at this; linarith only [this]
      have htri : |(k0 : ℝ) + (k1 : ℝ) * u0 + (k2 : ℝ) * u0 ^ 2| ≤ |(k0 : ℝ)| + |(k1 : ℝ)| * u0 + |(k2 : ℝ)| * u0 ^ 2 := by
        calc _ ≤ |(k0 : ℝ) + (k1 : ℝ) * u0| + |(k2 : ℝ) * u0 ^ 2| := abs_add_le _ _
          _ ≤ |(k0 : ℝ)| + |(k1 : ℝ) * u0| + |(k2 : ℝ) * u0 ^ 2| := by linarith only [abs_add_le (k0 : ℝ) ((k1 : ℝ) * u0)]
          _ = |(k0 : ℝ)| + |(k1 : ℝ)| * u0 + |(k2 : ℝ)| * u0 ^ 2 := by rw [abs_mul, abs_mul, abs_of_nonneg hu0l, abs_of_nonneg (sq_nonneg u0)]
      have hq2p : (0 : ℝ) < (st.q0 : ℝ) ^ 2 := sq_pos_of_pos hq0r
      have hu0_sq : u0 ^ 2 * (st.q0 : ℝ) ^ 2 ≤ 1 := by
        have h1 : (u0 * (st.q0 : ℝ)) ^ 2 ≤ 1 ^ 2 := by nlinarith only [hu0q0, mul_nonneg hu0l hq0r.le]
        linarith only [h1]
      have hmul : (|(k0 : ℝ)| + |(k1 : ℝ)| * u0 + |(k2 : ℝ)| * u0 ^ 2) * (st.q0 : ℝ) ^ 2 ≤
          |(k0 : ℝ)| * (st.q0 : ℝ) ^ 2 + |(k1 : ℝ)| * (st.q0 : ℝ) + |(k2 : ℝ)| := by
        have h1 : |(k1 : ℝ)| * u0 * (st.q0 : ℝ) ^ 2 = |(k1 : ℝ)| * (st.q0 : ℝ) * (u0 * (st.q0 : ℝ)) := by ring
        have h2 : |(k1 : ℝ)| * (st.q0 : ℝ) * (u0 * (st.q0 : ℝ)) ≤ |(k1 : ℝ)| * (st.q0 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hu0q0 (by positivity)
        have h3 : |(k2 : ℝ)| * u0 ^ 2 * (st.q0 : ℝ) ^ 2 ≤ |(k2 : ℝ)| * 1 := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hu0_sq (abs_nonneg _)
        linarith only [h1, h2, h3]
      have hden_ge : (sa.c0 : ℝ) ≤ (sa.c0 : ℝ) + (sa.c1 : ℝ) * u0 := by linarith only [show (0 : ℝ) ≤ (sa.c1 : ℝ) * u0 by positivity]
      have hfinal : |(k0 : ℝ) + (k1 : ℝ) * u0 + (k2 : ℝ) * u0 ^ 2| * (st.q0 : ℝ) ^ 2 ≤
          (3 * (18 * ((sa.c0 : ℝ) + (sa.c1 : ℝ) * u0))) * (st.q0 : ℝ) ^ 2 := by
        have hm1 := mul_le_mul_of_nonneg_right htri hq2p.le
        have hm2 : 3 * (sa.c0 : ℝ) * (st.q0 : ℝ) ^ 2 * 18 ≤ (3 * (18 * ((sa.c0 : ℝ) + (sa.c1 : ℝ) * u0))) * (st.q0 : ℝ) ^ 2 := by
          have := mul_le_mul_of_nonneg_right hden_ge (show 0 ≤ 54 * (st.q0 : ℝ) ^ 2 by positivity)
          linarith only [this]
        linarith only [hm1, hmul, hbd_r, hm2]
      exact le_of_mul_le_mul_right hfinal hq2p
  refine ⟨hY1_decomp, p2Alpha_nonneg sa st.ya hu0l, halpha_le2, hbeta_abs, ?_⟩
  rcases hbeta_sign with hpos | hneg
  · left
    by_cases h0 : sa.c0 = 0
    · rw [hbeta_formula.1 h0]
      have hk1 : (0 : ℝ) ≤ (k1 : ℝ) := by exact_mod_cast hpos.2.1
      have hk2 : (0 : ℝ) ≤ (k2 : ℝ) := by exact_mod_cast hpos.2.2
      have hsa1 : (0 : ℝ) < (sa.c1 : ℝ) := by exact_mod_cast (show 0 < sa.c1 by rcases hden_disj with h | h <;> omega)
      positivity
    · rw [hbeta_formula.2 h0]
      have hk0 : (0 : ℝ) ≤ (k0 : ℝ) := by exact_mod_cast hpos.1
      have hk1 : (0 : ℝ) ≤ (k1 : ℝ) := by exact_mod_cast hpos.2.1
      have hk2 : (0 : ℝ) ≤ (k2 : ℝ) := by exact_mod_cast hpos.2.2
      have hsa0 : (0 : ℝ) < (sa.c0 : ℝ) := by exact_mod_cast (show 0 < sa.c0 by omega)
      positivity
  · right
    refine ⟨?_, fun sp hsp => ?_⟩
    · by_cases h0 : sa.c0 = 0
      · rw [hbeta_formula.1 h0]
        have hk1 : (k1 : ℝ) ≤ 0 := by exact_mod_cast hneg.2.1
        have hk2 : (k2 : ℝ) ≤ 0 := by exact_mod_cast hneg.2.2.1
        have hsa1 : (0 : ℝ) < (sa.c1 : ℝ) := by exact_mod_cast (show 0 < sa.c1 by rcases hden_disj with h | h <;> omega)
        exact div_nonpos_of_nonpos_of_nonneg (add_nonpos hk1 (mul_nonpos_of_nonpos_of_nonneg hk2 hu0l)) (by positivity)
      · rw [hbeta_formula.2 h0]
        have hk0 : (k0 : ℝ) ≤ 0 := by exact_mod_cast hneg.1
        have hk1 : (k1 : ℝ) ≤ 0 := by exact_mod_cast hneg.2.1
        have hk2 : (k2 : ℝ) ≤ 0 := by exact_mod_cast hneg.2.2.1
        have hsa0 : (0 : ℝ) < (sa.c0 : ℝ) := by exact_mod_cast (show 0 < sa.c0 by omega)
        exact div_nonpos_of_nonpos_of_nonneg
          (add_nonpos (add_nonpos hk0 (mul_nonpos_of_nonpos_of_nonneg hk1 hu0l))
            (mul_nonpos_of_nonpos_of_nonneg hk2 (sq_nonneg u0))) (by positivity)
    · have hsp_ok := hp2s.neg_filter hneg sp hsp
      set alphaNum := if sa.c0 == 0 then st.ya.c1 else st.ya.c0 * st.q0 + st.ya.c1
      set alphaDen := if sa.c0 == 0 then sa.c1 else sa.c0 * st.q0 + sa.c1
      have hden_p : (0 : ℝ) < (alphaDen : ℝ) := by
        dsimp only [alphaDen]; split_ifs with h0
        · simp only [beq_iff_eq] at h0; exact_mod_cast (by rcases hden_disj with h | h <;> omega : 0 < sa.c1)
        · simp only [beq_iff_eq] at h0
          have hsa0 : 0 < sa.c0 := by rcases hden_disj with h | h <;> omega
          have hq0p : 0 < st.q0 := hns.q0_pos
          exact_mod_cast (show 0 < sa.c0 * st.q0 + sa.c1 by nlinarith only [hsa0, hq0p])
      have hprod_le : p2Alpha sa st.ya u0 * mAnyR (nxtT st sp) ≤
          ((alphaNum : ℝ) / (alphaDen : ℝ)) * ((mAnyNum (nxtT st sp) : ℝ) / 315) :=
        mul_le_mul_of_nonneg_right halpha_le_cap (by unfold mAnyR; positivity)
      rcases hsp_ok with hlt198 | ⟨hs12, hle4⟩ | ⟨hloop, hsa1, hya1, h32⟩
      · left
        have h1 : ((alphaNum : ℝ) / (alphaDen : ℝ)) * ((mAnyNum (nxtT st sp) : ℝ) / 315) < 198 / 100 := by
          rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]
          have : ((alphaNum * mAnyNum (nxtT st sp) * 100 : ℕ) : ℝ) < ((198 * alphaDen * 315 : ℕ) : ℝ) := by
            exact_mod_cast hlt198
          push_cast at this; linarith
        exact lt_of_le_of_lt hprod_le h1
      · right; left; refine ⟨hs12, le_trans hprod_le ?_⟩
        rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
        have : ((alphaNum * mAnyNum (nxtT st sp) : ℕ) : ℝ) ≤ ((4 * alphaDen * 315 : ℕ) : ℝ) := by
          exact_mod_cast hle4
        push_cast at this; linarith
      · right; right; refine ⟨hloop, ?_⟩
        have hsa0 : sa.c0 ≠ 0 := by rcases hden_disj with h | h <;> omega
        unfold p2Alpha; rw [if_neg (by simp [hsa0]), hsa1, hya1]
        simp only [Nat.cast_zero, zero_mul, add_zero]
        have h32r : 3 * (st.ya.c0 : ℝ) = 2 * (sa.c0 : ℝ) := by exact_mod_cast h32
        have hsa0r : (sa.c0 : ℝ) ≠ 0 := by exact_mod_cast hsa0
        field_simp; linarith
noncomputable def nxtRP2 {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (hK0 : 5 ≤ K0) (hN1 : orb.N₀ ≤ N₁)
    (hno : NoU0Sm a b K0 N₁)
    {ε : ℝ} (hε : 0 < ε) (hε1000 : ε ≤ 1 / 1000)
    (hK0_eps : (10 ^ 8 : ℝ) / ε ≤ (K0 : ℝ))
    (hmax5 : ∀ n ≥ N₁, 5 < max (term a b n) (term a b (n + 1))) (J : ℕ) : ℕ :=
  WellFounded.min Nat.lt_wfRel.wf { j | J ≤ j ∧ isRegP2 orb hK0 hN1 hno ε j }
    (exInfRP2 orb hK0 hN1 hno hε hε1000 hK0_eps hmax5 J)
lemma nxtRP2Sp {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (hK0 : 5 ≤ K0) (hN1 : orb.N₀ ≤ N₁)
    (hno : NoU0Sm a b K0 N₁)
    {ε : ℝ} (hε : 0 < ε) (hε1000 : ε ≤ 1 / 1000)
    (hK0_eps : (10 ^ 8 : ℝ) / ε ≤ (K0 : ℝ))
    (hmax5 : ∀ n ≥ N₁, 5 < max (term a b n) (term a b (n + 1))) (J : ℕ) :
    let e := nxtRP2 orb hK0 hN1 hno hε hε1000 hK0_eps hmax5 J
    J ≤ e ∧ isRegP2 orb hK0 hN1 hno ε e ∧
    ∀ j, J ≤ j → j < e → ¬ isRegP2 orb hK0 hN1 hno ε j := by
  have hmem := WellFounded.min_mem Nat.lt_wfRel.wf { j | J ≤ j ∧ isRegP2 orb hK0 hN1 hno ε j }
    (exInfRP2 orb hK0 hN1 hno hε hε1000 hK0_eps hmax5 J)
  refine ⟨hmem.1, hmem.2, fun j hj hlt hreg => ?_⟩
  exact WellFounded.not_lt_min Nat.lt_wfRel.wf { j | J ≤ j ∧ isRegP2 orb hK0 hN1 hno ε j }
    (show j ∈ { j | J ≤ j ∧ isRegP2 orb hK0 hN1 hno ε j } from ⟨hj, hreg⟩) hlt
noncomputable def regP2Seq {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (hK0 : 5 ≤ K0) (hN1 : orb.N₀ ≤ N₁)
    (hno : NoU0Sm a b K0 N₁)
    {ε : ℝ} (hε : 0 < ε) (hε1000 : ε ≤ 1 / 1000)
    (hK0_eps : (10 ^ 8 : ℝ) / ε ≤ (K0 : ℝ))
    (hmax5 : ∀ n ≥ N₁, 5 < max (term a b n) (term a b (n + 1))) : ℕ → ℕ
  | 0 => nxtRP2 orb hK0 hN1 hno hε hε1000 hK0_eps hmax5 0
  | k + 1 => nxtRP2 orb hK0 hN1 hno hε hε1000 hK0_eps hmax5
      (regP2Seq orb hK0 hN1 hno hε hε1000 hK0_eps hmax5 k + 1)
private noncomputable abbrev epR {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (hK0 : 5 ≤ K0) (hN1 : orb.N₀ ≤ N₁) (hno : NoU0Sm a b K0 N₁) (ε : ℝ) (j : ℕ) :=
  exSym a b K0 N₁ (epNd orb hK0 hN1 hno ε j) (epIdx orb hK0 hN1 hno j)
    (nxtIb orb hK0 hN1 hno (epIdx orb hK0 hN1 hno j))
private lemma neNilLen {α : Type*} {l : List α} {n : ℕ}
    (hlen : l.length = n) (hpos : 1 ≤ n) : l.isEmpty = false := by
  cases l with
  | nil => simp at hlen; omega
  | cons _ _ => rfl
private lemma mAnyR_nonneg (s : TNode) : 0 ≤ mAnyR s :=
  div_nonneg (Nat.cast_nonneg _) (by norm_num)
private lemma ep_next_terms {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (hK0 : 5 ≤ K0) (hN1 : orb.N₀ ≤ N₁)
    (hno : NoU0Sm a b K0 N₁) (j : ℕ) :
    let ep := epIdx orb hK0 hN1 hno
    let d := nxtIb orb hK0 hN1 hno (ep j)
    term a b (N₁ + ep (j + 1)) = term a b (N₁ + ep j + d + 1) ∧
    term a b (N₁ + ep (j + 1) + 1) = term a b (N₁ + ep j + d + 2) := by
  have hsp := epSp orb hK0 hN1 hno j
  refine ⟨?_, ?_⟩
  · rw [hsp.2.2.2.1]; congr 1; omega
  · rw [hsp.2.2.2.1]; congr 1; omega
private lemma regP2C0 {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (hK0 : 5 ≤ K0) (hN1 : orb.N₀ ≤ N₁)
    (hno : NoU0Sm a b K0 N₁)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_1e6 : ε ≤ 1 / 1000000)
    (hK0_eps : (10 ^ 8 : ℝ) / ε ≤ (K0 : ℝ))
    (hmax5 : ∀ n ≥ N₁, 5 < max (term a b n) (term a b (n + 1)))
    {j0 j1 m₀ m₁ : ℕ} (hj_lt : j0 < j1)
    (hreg0 : isRegP2 orb hK0 hN1 hno ε j0)
    (hreg1 : isRegP2 orb hK0 hN1 hno ε j1)
    (hnreg_mid : ∀ j, j0 < j → j < j1 → ¬ isRegP2 orb hK0 hN1 hno ε j)
    (hL_pow : ∀ a_idx b_idx, j0 < a_idx → a_idx ≤ b_idx → b_idx ≤ j1 →
      lyapFun ε (epNd orb hK0 hN1 hno ε b_idx) (term a b (N₁ + epIdx orb hK0 hN1 hno b_idx))
        (term a b (N₁ + epIdx orb hK0 hN1 hno b_idx + 1)) ≤
      (99 / 100 : ℝ) ^ (b_idx - a_idx) *
      lyapFun ε (epNd orb hK0 hN1 hno ε a_idx) (term a b (N₁ + epIdx orb hK0 hN1 hno a_idx))
        (term a b (N₁ + epIdx orb hK0 hN1 hno a_idx + 1)))
    (hL_mono : ∀ a_idx b_idx, j0 < a_idx → a_idx ≤ b_idx → b_idx ≤ j1 →
      lyapFun ε (epNd orb hK0 hN1 hno ε b_idx) (term a b (N₁ + epIdx orb hK0 hN1 hno b_idx))
        (term a b (N₁ + epIdx orb hK0 hN1 hno b_idx + 1)) ≤
      lyapFun ε (epNd orb hK0 hN1 hno ε a_idx) (term a b (N₁ + epIdx orb hK0 hN1 hno a_idx))
        (term a b (N₁ + epIdx orb hK0 hN1 hno a_idx + 1)))
    (hL_j0_1_bd : lyapFun ε (epNd orb hK0 hN1 hno ε (j0 + 1))
      (term a b (N₁ + epIdx orb hK0 hN1 hno (j0 + 1)))
      (term a b (N₁ + epIdx orb hK0 hN1 hno (j0 + 1) + 1)) ≤ 210 * ((2 ^ m₀ : ℕ) : ℝ))
    (h2m1_le_halfL : ((2 ^ m₁ : ℕ) : ℝ) ≤ (1 / 2 : ℝ) *
      lyapFun ε (epNd orb hK0 hN1 hno ε j1)
        (term a b (N₁ + epIdx orb hK0 hN1 hno j1))
        (term a b (N₁ + epIdx orb hK0 hN1 hno j1 + 1)))
    (hY_mid_bd : ∀ j, j0 < j → j ≤ j1 → (term a b (N₁ + epIdx orb hK0 hN1 hno j) : ℝ) ≤ 21 * ((2 ^ m₀ : ℕ) : ℝ))
    (hcase0 : 800 ≤ j1 - (j0 + 1) ∨
      (∃ j, j0 + 1 ≤ j ∧ j < j1 ∧
        (ε * (term a b (N₁ + epIdx orb hK0 hN1 hno j) : ℝ) < (term a b (N₁ + epIdx orb hK0 hN1 hno j + 1) : ℝ) ∨
         nxtIb orb hK0 hN1 hno (epIdx orb hK0 hN1 hno j) = 0 ∨
         (epR orb hK0 hN1 hno ε j).1.p2Data.isSome = true))) :
    ((2 ^ m₁ : ℕ) : ℝ) ≤ (1 / 16 : ℝ) * ((2 ^ m₀ : ℕ) : ℝ) := by
  have hε1000 : ε ≤ 1 / 1000 := le_trans hε_1e6 (by norm_num)
  set ep := epIdx orb hK0 hN1 hno
  set nd := epNd orb hK0 hN1 hno ε
  set Y : ℕ → ℕ := fun j => term a b (N₁ + ep j)
  set Z : ℕ → ℕ := fun j => term a b (N₁ + ep j + 1)
  set L : ℕ → ℝ := fun j => lyapFun ε (nd j) (Y j) (Z j)
  set D : ℕ → ℕ := fun j => nxtIb orb hK0 hN1 hno (ep j)
  set R : ℕ → SymSt × ℝ × ℝ := fun j => exSym a b K0 N₁ (nd j) (ep j) (D j)
  have h2m0_nn : (0 : ℝ) ≤ ((2 ^ m₀ : ℕ) : ℝ) := by positivity
  rcases hcase0 with ht800 | ⟨j, hjlo, hjhi, hbad⟩
  · have hpow := hL_pow (j0 + 1) j1 (by omega) (by omega) (le_refl j1)
    have h800 : (99 / 100 : ℝ) ^ (j1 - (j0 + 1)) ≤ (99 / 100 : ℝ) ^ 800 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) ht800
    have h99 := pow_99_100_800_le
    have hL_nn : 0 ≤ L (j0 + 1) := le_trans (by positivity) (tenMaxLy (by linarith only [hε1000]) _ _ _)
    have h1 : (99 / 100 : ℝ) ^ (j1 - (j0 + 1)) * L (j0 + 1) ≤ (1 / 2000 : ℝ) * (210 * ((2 ^ m₀ : ℕ) : ℝ)) :=
      mul_le_mul (le_trans h800 h99) hL_j0_1_bd hL_nn (by norm_num)
    linarith only [h2m1_le_halfL, hpow, h1, h2m0_nn]
  · by_cases hcol : ∃ i, j0 + 1 ≤ i ∧ i < j1 ∧ ε * (Y i : ℝ) < (Z i : ℝ)
    · let S_col : Set ℕ := { i | j0 + 1 ≤ i ∧ i < j1 ∧ ε * (Y i : ℝ) < (Z i : ℝ) }
      let i0 := WellFounded.min Nat.lt_wfRel.wf S_col hcol
      have hi0 : j0 + 1 ≤ i0 ∧ i0 < j1 ∧ ε * (Y i0 : ℝ) < (Z i0 : ℝ) :=
        WellFounded.min_mem Nat.lt_wfRel.wf S_col hcol
      have hi0_gt : j0 + 1 < i0 := by
        have hnt := ep_next_terms orb hK0 hN1 hno j0
        have hn1 : (Z (j0 + 1) : ℝ) ≤ ε * (Y (j0 + 1) : ℝ) := by
          dsimp only [Y, Z]; rw [hnt.1, hnt.2]; exact hreg0.2.1
        by_contra hle; have : i0 = j0 + 1 := by omega
        rw [this] at hi0; linarith only [hn1, hi0.2.2]
      have hprev_norm : (Z (i0 - 1) : ℝ) ≤ ε * (Y (i0 - 1) : ℝ) := by
        by_contra hgt; push Not at hgt
        exact WellFounded.not_lt_min Nat.lt_wfRel.wf S_col
          (show i0 - 1 ∈ S_col from ⟨by omega, by omega, hgt⟩) (show i0 - 1 < i0 by omega)
      have hgb := epGlobBd orb hK0 hN1 hno hε_pos hε1000 hmax5 (i0 - 1)
      have hYp_nn : (0 : ℝ) ≤ (Y (i0 - 1) : ℝ) := Nat.cast_nonneg _
      have hM_eq : max (Y (i0 - 1) : ℝ) (Z (i0 - 1) : ℝ) = (Y (i0 - 1) : ℝ) :=
        max_eq_left (le_trans hprev_norm (by nlinarith only [hε1000, hYp_nn]))
      have hz_i0 : (Z i0 : ℝ) ≤ (52 / 3 : ℝ) * ε / 10 ^ 8 * (Y (i0 - 1) : ℝ) := by
        have h1 := hgb.2.1
        have hnt := ep_next_terms orb hK0 hN1 hno (i0 - 1)
        have hZeq : Z i0 = term a b (N₁ + ep (i0 - 1) + D (i0 - 1) + 2) := by
          rw [show i0 = (i0 - 1) + 1 by omega]; exact hnt.2
        rw [hZeq]
        rw [hM_eq] at h1
        have hK0p : (0 : ℝ) < (K0 : ℝ) := by exact_mod_cast (show 0 < K0 by omega)
        have h2 : (52 / 3 : ℝ) * (Y (i0 - 1) : ℝ) / (K0 : ℝ) ≤
            (52 / 3 : ℝ) * (Y (i0 - 1) : ℝ) / ((10 ^ 8 : ℝ) / ε) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hK0_eps
        have h3 : (52 / 3 : ℝ) * (Y (i0 - 1) : ℝ) / ((10 ^ 8 : ℝ) / ε) =
            (52 / 3 : ℝ) * ε / 10 ^ 8 * (Y (i0 - 1) : ℝ) := by field_simp
        exact le_trans h1 (h3 ▸ h2)
      have hY_i0 : (Y i0 : ℝ) ≤ (52 / 3 : ℝ) / 10 ^ 8 * (Y (i0 - 1) : ℝ) := by
        have : ε * (Y i0 : ℝ) ≤ ε * ((52 / 3 : ℝ) / 10 ^ 8 * (Y (i0 - 1) : ℝ)) := by linarith only [hi0.2.2, hz_i0]
        exact le_of_mul_le_mul_left this hε_pos
      have hL_i0 : L i0 ≤ 1750 * ((52 / 3 : ℝ) / 10 ^ 8 * (Y (i0 - 1) : ℝ)) := by
        dsimp only [L]; unfold lyapFun; rw [if_neg (not_le.2 hi0.2.2)]
        have hz_le : (Z i0 : ℝ) ≤ (52 / 3 : ℝ) / 10 ^ 8 * (Y (i0 - 1) : ℝ) := by
          have h1 : ε ≤ 1 := by linarith only [hε1000]
          have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 52 / 3 / 10 ^ 8)) hYp_nn
          linarith only [hz_i0, hm]
        have hmx : max (Y i0 : ℝ) (Z i0 : ℝ) ≤ (52 / 3 : ℝ) / 10 ^ 8 * (Y (i0 - 1) : ℝ) := max_le hY_i0 hz_le
        linarith only [hmx]
      have hYprev := hY_mid_bd (i0 - 1) (by omega) (by omega)
      have hLm := hL_mono i0 j1 (by omega) (by omega) (le_refl j1)
      linarith only [h2m1_le_halfL, hLm, hL_i0, hYprev, h2m0_nn]
    · push Not at hcol
      have hj_norm : (Z j : ℝ) ≤ ε * (Y j : ℝ) := hcol j hjlo hjhi
      have hj1_norm : (Z (j + 1) : ℝ) ≤ ε * (Y (j + 1) : ℝ) := by
        by_cases heq : j + 1 = j1
        · rw [heq]; exact hreg1.1
        · exact hcol (j + 1) (by omega) (by omega)
      have hYj := hY_mid_bd j (by omega) (by omega)
      have hYj_nn : (0 : ℝ) ≤ (Y j : ℝ) := Nat.cast_nonneg _
      have hZj_nn : (0 : ℝ) ≤ (Z j : ℝ) := Nat.cast_nonneg _
      have hLm := hL_mono (j + 1) j1 (by omega) (by omega) (le_refl j1)
      have hV : (lyapV (nd (j + 1)) : ℝ) ≤ 70 := by exact_mod_cast (lyapV_bounds _).2
      rcases hbad with hbad_col | hd0 | hp2_some
      · linarith only [hj_norm, hbad_col]
      · have hnt := ep_next_terms orb hK0 hN1 hno j
        have hY1_eq : Y (j + 1) = Z j := by dsimp only [Y, Z]; rw [hnt.1, hd0]
        have hZj_1e6 : (Z j : ℝ) ≤ (1 / 1000000 : ℝ) * (Y j : ℝ) :=
          le_trans hj_norm (mul_le_mul_of_nonneg_right hε_1e6 hYj_nn)
        have hL1 : L (j + 1) ≤ 70 * ((1 / 1000000 : ℝ) * (Y j : ℝ)) := by
          dsimp only [L]; unfold lyapFun; rw [if_pos hj1_norm, hY1_eq]
          exact mul_le_mul hV hZj_1e6 hZj_nn (by norm_num)
        linarith only [h2m1_le_halfL, hLm, hL1, hYj, h2m0_nn]
      · cases hp2j : (R j).1.p2Data with
        | none => rw [hp2j] at hp2_some; cases hp2_some
        | some ps =>
          rcases ps with ⟨saj, sbj⟩
          have hnotreg := hnreg_mid j (by omega) hjhi
          have hnt := ep_next_terms orb hK0 hN1 hno j
          have hsmall : 1000000 * (saj.evalR (R j).2.1 (R j).2.2 * (Y j : ℝ) +
              sbj.evalR (R j).2.1 (R j).2.2 * (Z j : ℝ)) < (Y j : ℝ) := by
            by_contra hge; push Not at hge
            refine hnotreg ⟨hj_norm, ?_, saj, sbj, hp2j, hge⟩
            rw [← hnt.1, ← hnt.2]; exact hj1_norm
          have hspecj := epNdSp orb hK0 hN1 hno hε_pos hε1000 hmax5 j
          have hspj := epSp orb hK0 hN1 hno j
          have hsndj := exSnd orb hK0 hN1 hno hε_pos hε1000 hspecj.1 hspecj.2.1
            hspecj.2.2 hspj.2.2.2.2.1 hspj.2.2.2.2.2.2
          have hYj1_eq : (Y (j + 1) : ℝ) = (R j).1.ya.evalR (R j).2.1 (R j).2.2 * (Y j : ℝ) +
              (R j).1.yb.evalR (R j).2.1 (R j).2.2 * (Z j : ℝ) := by
            dsimp only [Y]; rw [hnt.1]; exact hsndj.y_eq
          have hdecj := p2_node_decomp (chkTrNd hsndj.tree_ok) hp2j hsndj.u0_nonneg hsndj.u0_le hYj1_eq rfl
          have hY1_le : (Y (j + 1) : ℝ) ≤ 2 * (saj.evalR (R j).2.1 (R j).2.2 * (Y j : ℝ) +
              sbj.evalR (R j).2.1 (R j).2.2 * (Z j : ℝ)) + 3 * (Z j : ℝ) := by
            have hb := (abs_le.1 hdecj.2.2.2.1).2
            have hPnn : 0 ≤ saj.evalR (R j).2.1 (R j).2.2 * (Y j : ℝ) + sbj.evalR (R j).2.1 (R j).2.2 * (Z j : ℝ) := by
              have := saj.evalR_nonneg hsndj.u0_nonneg hsndj.u1_nonneg
              have := sbj.evalR_nonneg hsndj.u0_nonneg hsndj.u1_nonneg
              positivity
            have h1 := mul_le_mul_of_nonneg_right hdecj.2.2.1 hPnn
            have h2 := mul_le_mul_of_nonneg_right hb hZj_nn
            linarith only [hdecj.1, h1, h2]
          have hZj_1e6 : (Z j : ℝ) ≤ (1 / 1000000 : ℝ) * (Y j : ℝ) :=
            le_trans hj_norm (mul_le_mul_of_nonneg_right hε_1e6 hYj_nn)
          have hY1_tiny : (Y (j + 1) : ℝ) ≤ 5 / 1000000 * (Y j : ℝ) := by
            linarith only [hY1_le, hsmall, hZj_1e6]
          have hL1 : L (j + 1) ≤ 70 * (5 / 1000000 * (Y j : ℝ)) := by
            dsimp only [L]; unfold lyapFun; rw [if_pos hj1_norm]
            exact mul_le_mul hV hY1_tiny (Nat.cast_nonneg _) (by norm_num)
          linarith only [h2m1_le_halfL, hLm, hL1, hYj, h2m0_nn]
private lemma regP2ChS {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (hK0 : 5 ≤ K0) (hN1 : orb.N₀ ≤ N₁)
    (hno : NoU0Sm a b K0 N₁)
    {ε : ℝ} (hε_pos : 0 < ε) (hε1000 : ε ≤ 1 / 1000)
    (hmax5 : ∀ n ≥ N₁, 5 < max (term a b n) (term a b (n + 1))) (j : ℕ)
    (hnormj : (term a b (N₁ + epIdx orb hK0 hN1 hno j + 1) : ℝ) ≤ ε * (term a b (N₁ + epIdx orb hK0 hN1 hno j) : ℝ))
    (hnormj1 : (term a b (N₁ + epIdx orb hK0 hN1 hno (j + 1) + 1) : ℝ) ≤ ε * (term a b (N₁ + epIdx orb hK0 hN1 hno (j + 1)) : ℝ))
    (hdpos : 1 ≤ nxtIb orb hK0 hN1 hno (epIdx orb hK0 hN1 hno j))
    (hnp2 : (epR orb hK0 hN1 hno ε j).1.p2Data = none) :
    let ep := epIdx orb hK0 hN1 hno
    let nd := epNd orb hK0 hN1 hno ε
    let D := nxtIb orb hK0 hN1 hno (ep j)
    let R := exSym a b K0 N₁ (nd j) (ep j) D
    nd (j + 1) = nxtT R.1 (orbA a b K0 N₁ (ep j + D + 1)) ∧
    orbA a b K0 N₁ (ep j + D + 1) ∈ ibEdges R.1.cur ∧
    (lyapV (nd (j + 1)) : ℝ) * R.1.ya.evalR R.2.1 R.2.2 ≤ (lyapV (nd j) : ℝ) ∧
    R.1.yb.evalR R.2.1 R.2.2 ≤ 27 / 5 ∧
    R.1.ya.evalR R.2.1 R.2.2 * mAnyR (nd (j + 1)) ≤ mAnyR (nd j) ∧
    isS12 (nd (j + 1)) = false := by
  have htr := orbit_track orb hK0 hN1 hno
  set ep := epIdx orb hK0 hN1 hno
  set nd := epNd orb hK0 hN1 hno ε
  set D := nxtIb orb hK0 hN1 hno (ep j)
  set R := exSym a b K0 N₁ (nd j) (ep j) D
  have hspec := epNdSp orb hK0 hN1 hno hε_pos hε1000 hmax5 j
  have hsp := epSp orb hK0 hN1 hno j
  have hsnd := exSnd orb hK0 hN1 hno hε_pos hε1000 hspec.1 hspec.2.1
    hspec.2.2 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2
  have hnt := ep_next_terms orb hK0 hN1 hno j
  have hnormj1' : (term a b (N₁ + ep j + D + 2) : ℝ) ≤ ε * (term a b (N₁ + ep j + D + 1) : ℝ) := by
    rw [← hnt.1, ← hnt.2]; exact hnormj1
  have heff := efCpSnd orb hK0 hN1 hno hε_pos hε1000 hspec.1 hspec.2.1
    hnormj hspec.2.2 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2
  set eq0 := (effCaps (nd j) R.1).1
  set eq1 := (effCaps (nd j) R.1).2
  have hsp_mem : orbA a b K0 N₁ (ep j + D + 1) ∈ ibEdges R.1.cur := by
    rw [hsnd.cur_eq]; exact (htr (ep j + D)).2.2.1 hsp.2.2.2.2.2.1
  have hnd1 : nd (j + 1) = nxtT R.1 (orbA a b K0 N₁ (ep j + D + 1)) := by
    dsimp [nd, epNd, nxtT]; rw [if_pos hnormj1', if_pos hnormj]
  have hns := chkNdSp (chkTrNd hsnd.tree_ok)
  have hpne : R.1.path.isEmpty = false :=
    neNilLen hsnd.path_len hdpos
  have hchk := hns.nonP2 hnp2 hpne
  have hsp_chk := hchk.edge (orbA a b K0 N₁ (ep j + D + 1)) hsp_mem
  rw [← hnd1] at hsp_chk
  have hya_c : R.1.ya.evalR R.2.1 R.2.2 ≤ (R.1.ya.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) :=
    R.1.ya.evalR_le_cap heff.1 heff.2.1 hsnd.u0_nonneg heff.2.2.1 hsnd.u1_nonneg heff.2.2.2
  have hyb_c : R.1.yb.evalR R.2.1 R.2.2 ≤ (R.1.yb.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) :=
    R.1.yb.evalR_le_cap heff.1 heff.2.1 hsnd.u0_nonneg heff.2.2.1 hsnd.u1_nonneg heff.2.2.2
  have hden : (0 : ℝ) < 18 * (eq0 : ℝ) * (eq1 : ℝ) := by have := heff.1; have := heff.2.1; positivity
  refine ⟨hnd1, hsp_mem, ?_, ?_, ?_, hsp_chk.2.2.1⟩
  · have hly : (((1000 * R.1.ya.evalCapNum eq0 eq1 + R.1.yb.evalCapNum eq0 eq1) * lyapV (nd (j + 1)) * 100 : ℕ) : ℝ) ≤
        ((99 * lyapV (nd j) * 1000 * 18 * eq0 * eq1 : ℕ) : ℝ) := by exact_mod_cast hsp_chk.1
    push_cast at hly
    have hnn_b : (0 : ℝ) ≤ (R.1.yb.evalCapNum eq0 eq1 : ℝ) * (lyapV (nd (j + 1)) : ℝ) := by positivity
    have hnn_v : (0 : ℝ) ≤ (lyapV (nd j) : ℝ) * (18 * (eq0 : ℝ) * (eq1 : ℝ)) := by positivity
    have h1 : (R.1.ya.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) * (lyapV (nd (j + 1)) : ℝ) ≤ (lyapV (nd j) : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]; linarith only [hly, hnn_b, hnn_v]
    have h2 := mul_le_mul_of_nonneg_left hya_c (Nat.cast_nonneg (α := ℝ) (lyapV (nd (j + 1))))
    linarith only [h1, h2]
  · have hyb_r : ((R.1.yb.evalCapNum eq0 eq1 * 5 : ℕ) : ℝ) ≤ ((27 * 18 * eq0 * eq1 : ℕ) : ℝ) := by
      exact_mod_cast hchk.yb_le
    push_cast at hyb_r
    have h1 : (R.1.yb.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) ≤ 27 / 5 := by
      rw [div_le_iff₀ hden]; linarith only [hyb_r]
    exact le_trans hyb_c h1
  · have hM_r : ((R.1.ya.evalCapNum eq0 eq1 * mAnyNum (nd (j + 1)) : ℕ) : ℝ) ≤
        ((mAnyNum (nd j) * 18 * eq0 * eq1 : ℕ) : ℝ) := by exact_mod_cast hsp_chk.2.1
    push_cast at hM_r
    have h1 : (R.1.ya.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) * mAnyR (nd (j + 1)) ≤ mAnyR (nd j) := by
      unfold mAnyR; rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
      linarith only [hM_r]
    exact le_trans (mul_le_mul_of_nonneg_right hya_c (by unfold mAnyR; positivity)) h1
private lemma regP2ChP {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (hK0 : 5 ≤ K0) (hN1 : orb.N₀ ≤ N₁)
    (hno : NoU0Sm a b K0 N₁)
    {ε : ℝ} (hε_pos : 0 < ε) (hε1000 : ε ≤ 1 / 1000)
    (hmax5 : ∀ n ≥ N₁, 5 < max (term a b n) (term a b (n + 1)))
    {j0 j1 m₀ m₁ : ℕ} {sa0 sb0 sa1 sb1 : Poly2} (hj_lt : j0 < j1)
    (ht_lt : j1 - (j0 + 1) < 800)
    (hreg1_norm : (term a b (N₁ + epIdx orb hK0 hN1 hno j1 + 1) : ℝ) ≤ ε * (term a b (N₁ + epIdx orb hK0 hN1 hno j1) : ℝ))
    (hmid_norm : ∀ j, j0 + 1 ≤ j → j < j1 →
      (term a b (N₁ + epIdx orb hK0 hN1 hno j + 1) : ℝ) ≤ ε * (term a b (N₁ + epIdx orb hK0 hN1 hno j) : ℝ))
    (hY_mid_bd : ∀ j, j0 < j → j ≤ j1 → (term a b (N₁ + epIdx orb hK0 hN1 hno j) : ℝ) ≤ 21 * ((2 ^ m₀ : ℕ) : ℝ))
    (hZ0_bd : (term a b (N₁ + epIdx orb hK0 hN1 hno j0 + 1) : ℝ) ≤ 1000000 * ε * ((2 ^ m₀ : ℕ) : ℝ))
    (hdec0_eq : (term a b (N₁ + epIdx orb hK0 hN1 hno (j0 + 1)) : ℝ) =
      p2Alpha sa0 (epR orb hK0 hN1 hno ε j0).1.ya
        (epR orb hK0 hN1 hno ε j0).2.1 * ((2 ^ m₀ : ℕ) : ℝ) +
      p2Beta sa0 sb0 (epR orb hK0 hN1 hno ε j0).1.ya
        (epR orb hK0 hN1 hno ε j0).1.yb
        (epR orb hK0 hN1 hno ε j0).2.1 *
        (term a b (N₁ + epIdx orb hK0 hN1 hno j0 + 1) : ℝ))
    (hdec0_beta : |p2Beta sa0 sb0
      (epR orb hK0 hN1 hno ε j0).1.ya
      (epR orb hK0 hN1 hno ε j0).1.yb
      (epR orb hK0 hN1 hno ε j0).2.1| ≤ 3)
    (hm1_eq : ((2 ^ m₁ : ℕ) : ℝ) =
      sa1.evalR (epR orb hK0 hN1 hno ε j1).2.1
        (epR orb hK0 hN1 hno ε j1).2.2 *
        (term a b (N₁ + epIdx orb hK0 hN1 hno j1) : ℝ) +
      sb1.evalR (epR orb hK0 hN1 hno ε j1).2.1
        (epR orb hK0 hN1 hno ε j1).2.2 *
        (term a b (N₁ + epIdx orb hK0 hN1 hno j1 + 1) : ℝ))
    (hsa1_le4 : sa1.evalR (epR orb hK0 hN1 hno ε j1).2.1
      (epR orb hK0 hN1 hno ε j1).2.2 ≤ 4)
    (hsb1_le7 : sb1.evalR (epR orb hK0 hN1 hno ε j1).2.1
      (epR orb hK0 hN1 hno ε j1).2.2 ≤ 7)
    (hstep_lyap : ∀ r < j1 - (j0 + 1),
      let j := j0 + 1 + r
      let R := epR orb hK0 hN1 hno ε j
      (lyapV (epNd orb hK0 hN1 hno ε (j + 1)) : ℝ) * R.1.ya.evalR R.2.1 R.2.2 ≤
        (lyapV (epNd orb hK0 hN1 hno ε j) : ℝ) ∧
      R.1.yb.evalR R.2.1 R.2.2 ≤ 27 / 5) :
    let ep := epIdx orb hK0 hN1 hno
    let nd := epNd orb hK0 hN1 hno ε
    let R := fun j => exSym a b K0 N₁ (nd j) (ep j) (nxtIb orb hK0 hN1 hno (ep j))
    let t := j1 - (j0 + 1)
    let wProd := p2Alpha sa0 (R j0).1.ya (R j0).2.1 *
      (∏ i ∈ Finset.range t, (R (j0 + 1 + i)).1.ya.evalR (R (j0 + 1 + i)).2.1 (R (j0 + 1 + i)).2.2)
    |((2 ^ m₁ : ℕ) : ℝ) - (wProd * sa1.evalR (R j1).2.1 (R j1).2.2) * ((2 ^ m₀ : ℕ) : ℝ)| ≤
      10 ^ 8 * ε * ((2 ^ m₀ : ℕ) : ℝ) := by
  set ep := epIdx orb hK0 hN1 hno
  set nd := epNd orb hK0 hN1 hno ε
  set Y : ℕ → ℕ := fun j => term a b (N₁ + ep j)
  set Z : ℕ → ℕ := fun j => term a b (N₁ + ep j + 1)
  set D : ℕ → ℕ := fun j => nxtIb orb hK0 hN1 hno (ep j)
  set R : ℕ → SymSt × ℝ × ℝ := fun j => exSym a b K0 N₁ (nd j) (ep j) (D j)
  set t := j1 - (j0 + 1)
  let wStep : ℕ → ℝ := fun r => (R (j0 + 1 + r)).1.ya.evalR (R (j0 + 1 + r)).2.1 (R (j0 + 1 + r)).2.2
  let wProd : ℕ → ℝ := fun r => p2Alpha sa0 (R j0).1.ya (R j0).2.1 * (∏ i ∈ Finset.range r, wStep i)
  have h2m0_nn : (0 : ℝ) ≤ ((2 ^ m₀ : ℕ) : ℝ) := by positivity
  have hε_m0_nn : 0 ≤ ε * ((2 ^ m₀ : ℕ) : ℝ) := mul_nonneg hε_pos.le h2m0_nn
  have hE_bd : ∀ r ≤ t,
      (lyapV (nd (j0 + 1 + r)) : ℝ) * |(Y (j0 + 1 + r) : ℝ) - wProd r * ((2 ^ m₀ : ℕ) : ℝ)| ≤
        (210000000 + (r : ℝ) * 8820) * ε * ((2 ^ m₀ : ℕ) : ℝ) := by
    intro r hr
    induction r with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero, wProd, Finset.range_zero,
        Finset.prod_empty, mul_one]
      have hdiff : (Y (j0 + 1) : ℝ) - p2Alpha sa0 (R j0).1.ya (R j0).2.1 * ((2 ^ m₀ : ℕ) : ℝ) =
          p2Beta sa0 sb0 (R j0).1.ya (R j0).1.yb (R j0).2.1 * (Z j0 : ℝ) := by linarith only [hdec0_eq]
      rw [hdiff, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Z j0))]
      have hV : (lyapV (nd (j0 + 1)) : ℝ) ≤ 70 := by exact_mod_cast (lyapV_bounds _).2
      have h1 : |p2Beta sa0 sb0 (R j0).1.ya (R j0).1.yb (R j0).2.1| * (Z j0 : ℝ) ≤
          3 * (1000000 * ε * ((2 ^ m₀ : ℕ) : ℝ)) :=
        mul_le_mul hdec0_beta hZ0_bd (Nat.cast_nonneg _) (by norm_num)
      have h2 := mul_le_mul hV h1 (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) (by norm_num)
      linarith only [h2]
    | succ r ih =>
      have hih := ih (by omega)
      set j := j0 + 1 + r
      have hsp := epSp orb hK0 hN1 hno j
      have hspec := epNdSp orb hK0 hN1 hno hε_pos hε1000 hmax5 j
      have hsnd := exSnd orb hK0 hN1 hno hε_pos hε1000 hspec.1 hspec.2.1
        hspec.2.2 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2
      have hpr := hstep_lyap r (by omega)
      have hw_eq : wProd (r + 1) = wProd r * wStep r := by
        dsimp [wProd]; rw [Finset.prod_range_succ]; ring
      have hnt := ep_next_terms orb hK0 hN1 hno j
      have hY_rec : (Y (j + 1) : ℝ) = wStep r * (Y j : ℝ) +
          (R j).1.yb.evalR (R j).2.1 (R j).2.2 * (Z j : ℝ) := by
        dsimp only [Y]; rw [hnt.1]; exact hsnd.y_eq
      have hsub : (Y (j + 1) : ℝ) - wProd (r + 1) * ((2 ^ m₀ : ℕ) : ℝ) =
          wStep r * ((Y j : ℝ) - wProd r * ((2 ^ m₀ : ℕ) : ℝ)) +
          (R j).1.yb.evalR (R j).2.1 (R j).2.2 * (Z j : ℝ) := by
        rw [hY_rec, hw_eq]; ring
      have hwStep_nn : 0 ≤ wStep r := (R j).1.ya.evalR_nonneg hsnd.u0_nonneg hsnd.u1_nonneg
      have hyb_nn := (R j).1.yb.evalR_nonneg hsnd.u0_nonneg hsnd.u1_nonneg
      have htri : |(Y (j + 1) : ℝ) - wProd (r + 1) * ((2 ^ m₀ : ℕ) : ℝ)| ≤
          wStep r * |(Y j : ℝ) - wProd r * ((2 ^ m₀ : ℕ) : ℝ)| +
          (R j).1.yb.evalR (R j).2.1 (R j).2.2 * (Z j : ℝ) := by
        rw [hsub]
        have h1 := abs_add_le (wStep r * ((Y j : ℝ) - wProd r * ((2 ^ m₀ : ℕ) : ℝ)))
          ((R j).1.yb.evalR (R j).2.1 (R j).2.2 * (Z j : ℝ))
        rw [abs_mul, abs_of_nonneg hwStep_nn,
            abs_of_nonneg (mul_nonneg hyb_nn (Nat.cast_nonneg _))] at h1
        exact h1
      have hV1 : (lyapV (nd (j + 1)) : ℝ) ≤ 70 := by exact_mod_cast (lyapV_bounds _).2
      have hZj : (Z j : ℝ) ≤ 21 * ε * ((2 ^ m₀ : ℕ) : ℝ) := by
        have h1 := hmid_norm j (by omega) (by omega)
        have h2 := mul_le_mul_of_nonneg_left (hY_mid_bd j (by omega) (by omega)) hε_pos.le
        linarith only [h1, h2]
      have hterm2 : (lyapV (nd (j + 1)) : ℝ) * ((R j).1.yb.evalR (R j).2.1 (R j).2.2 * (Z j : ℝ)) ≤
          8820 * ε * ((2 ^ m₀ : ℕ) : ℝ) := by
        have h1 : (R j).1.yb.evalR (R j).2.1 (R j).2.2 * (Z j : ℝ) ≤ (27 / 5 : ℝ) * (21 * ε * ((2 ^ m₀ : ℕ) : ℝ)) :=
          mul_le_mul hpr.2 hZj (Nat.cast_nonneg _) (by norm_num)
        have h2 : (lyapV (nd (j + 1)) : ℝ) * ((R j).1.yb.evalR (R j).2.1 (R j).2.2 * (Z j : ℝ)) ≤
            70 * ((27 / 5 : ℝ) * (21 * ε * ((2 ^ m₀ : ℕ) : ℝ))) :=
          mul_le_mul hV1 h1 (mul_nonneg hyb_nn (Nat.cast_nonneg _)) (by norm_num)
        linarith only [h2, hε_m0_nn]
      have hterm1 : (lyapV (nd (j + 1)) : ℝ) * (wStep r * |(Y j : ℝ) - wProd r * ((2 ^ m₀ : ℕ) : ℝ)|) ≤
          (lyapV (nd j) : ℝ) * |(Y j : ℝ) - wProd r * ((2 ^ m₀ : ℕ) : ℝ)| := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hpr.1 (abs_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg (α := ℝ) (lyapV (nd (j + 1))))
      rw [mul_add] at hmul
      rw [show j0 + 1 + (r + 1) = j + 1 by omega, Nat.cast_add, Nat.cast_one]
      have hrhs : (210000000 + ((r : ℝ) + 1) * 8820) * ε * ((2 ^ m₀ : ℕ) : ℝ) =
          (210000000 + (r : ℝ) * 8820) * ε * ((2 ^ m₀ : ℕ) : ℝ) + 8820 * ε * ((2 ^ m₀ : ℕ) : ℝ) := by ring
      linarith only [hmul, hterm1, hterm2, hih, hrhs]
  have hEt := hE_bd t (le_refl t)
  rw [show j0 + 1 + t = j1 by omega] at hEt
  have hV10 : (10 : ℝ) ≤ (lyapV (nd j1) : ℝ) := by exact_mod_cast (lyapV_bounds _).1
  have ht_r : (t : ℝ) ≤ 800 := by exact_mod_cast (le_of_lt ht_lt)
  have hYt_diff : |(Y j1 : ℝ) - wProd t * ((2 ^ m₀ : ℕ) : ℝ)| ≤ 22000000 * ε * ((2 ^ m₀ : ℕ) : ℝ) := by
    have h1 : 10 * |(Y j1 : ℝ) - wProd t * ((2 ^ m₀ : ℕ) : ℝ)| ≤
        (lyapV (nd j1) : ℝ) * |(Y j1 : ℝ) - wProd t * ((2 ^ m₀ : ℕ) : ℝ)| :=
      mul_le_mul_of_nonneg_right hV10 (abs_nonneg _)
    have h2 : (210000000 + (t : ℝ) * 8820) * (ε * ((2 ^ m₀ : ℕ) : ℝ)) ≤ 220000000 * (ε * ((2 ^ m₀ : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith only [ht_r]) hε_m0_nn
    linarith only [h1, hEt, h2]
  have hspec1 := epNdSp orb hK0 hN1 hno hε_pos hε1000 hmax5 j1
  have hsp1 := epSp orb hK0 hN1 hno j1
  have hsnd1 := exSnd orb hK0 hN1 hno hε_pos hε1000 hspec1.1 hspec1.2.1
    hspec1.2.2 hsp1.2.2.2.2.1 hsp1.2.2.2.2.2.2
  have hdiff_m1 : ((2 ^ m₁ : ℕ) : ℝ) - (wProd t * sa1.evalR (R j1).2.1 (R j1).2.2) * ((2 ^ m₀ : ℕ) : ℝ) =
      sa1.evalR (R j1).2.1 (R j1).2.2 * ((Y j1 : ℝ) - wProd t * ((2 ^ m₀ : ℕ) : ℝ)) +
      sb1.evalR (R j1).2.1 (R j1).2.2 * (Z j1 : ℝ) := by
    rw [hm1_eq]; ring
  dsimp only
  rw [hdiff_m1]
  have hsa1_nn := sa1.evalR_nonneg hsnd1.u0_nonneg hsnd1.u1_nonneg
  have hsb1_nn := sb1.evalR_nonneg hsnd1.u0_nonneg hsnd1.u1_nonneg
  have htri := abs_add_le (sa1.evalR (R j1).2.1 (R j1).2.2 * ((Y j1 : ℝ) - wProd t * ((2 ^ m₀ : ℕ) : ℝ)))
    (sb1.evalR (R j1).2.1 (R j1).2.2 * (Z j1 : ℝ))
  rw [abs_mul, abs_of_nonneg hsa1_nn, abs_mul, abs_of_nonneg hsb1_nn, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Z j1))] at htri
  have hZ1_bd : (Z j1 : ℝ) ≤ 21 * ε * ((2 ^ m₀ : ℕ) : ℝ) := by
    have h2 := mul_le_mul_of_nonneg_left (hY_mid_bd j1 (by omega) (le_refl j1)) hε_pos.le
    linarith only [hreg1_norm, h2]
  have hm1 := mul_le_mul hsa1_le4 hYt_diff (abs_nonneg _) (by norm_num)
  have hm2 := mul_le_mul hsb1_le7 hZ1_bd (Nat.cast_nonneg _) (by norm_num)
  linarith only [htri, hm1, hm2, hε_m0_nn]
private lemma regP2BrA {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (hK0 : 5 ≤ K0) (hN1 : orb.N₀ ≤ N₁)
    (hno : NoU0Sm a b K0 N₁)
    {Δ₁ ε : ℝ} (hΔ1_pos : 0 < Δ₁)
    (hΔ1 : ∀ (pOut : Poly2 × Poly2) (_ : pOut ∈ p2Outs)
        (t : ℕ) (_ : t ≤ 800)
        (seq : Fin t → Poly2) (_ : ∀ i, seq i ∈ np2Yas)
        (pIn : Poly2) (_ : pIn ∈ p2Ins)
        (u0 : ℝ) (_ : u0 ∈ D_nat)
        (us : Fin t → ℝ × ℝ) (_ : ∀ i, (us i).1 ∈ D_nat ∧ (us i).2 ∈ D_nat)
        (u_end : ℝ) (_ : u_end ∈ D_nat)
        (ti : Fin 7),
        let M := p2Alpha pOut.1 pOut.2 u0 * (∏ i : Fin t, (seq i).evalR (us i).1 (us i).2) * pIn.evalR u_end 0
        M < dyadicTarget ti → M + Δ₁ ≤ dyadicTarget ti)
    (hε_pos : 0 < ε) (hε1000 : ε ≤ 1 / 1000)
    (hε_Δ : 10 ^ 8 * ε ≤ min Δ₁ (1 / 100) / 2)
    (hmax5 : ∀ n ≥ N₁, 5 < max (term a b n) (term a b (n + 1)))
    {j0 j1 m₀ m₁ : ℕ} {sa0 sb0 sa1 sb1 : Poly2} (hj_lt : j0 < j1)
    (ht_lt : j1 - (j0 + 1) < 800)
    (hp2_0 : (epR orb hK0 hN1 hno ε j0).1.p2Data = some (sa0, sb0))
    (hp2_1 : (epR orb hK0 hN1 hno ε j1).1.p2Data = some (sa1, sb1))
    (hm1_eq : ((2 ^ m₁ : ℕ) : ℝ) =
      sa1.evalR (epR orb hK0 hN1 hno ε j1).2.1
        (epR orb hK0 hN1 hno ε j1).2.2 *
        (term a b (N₁ + epIdx orb hK0 hN1 hno j1) : ℝ) +
      sb1.evalR (epR orb hK0 hN1 hno ε j1).2.1
        (epR orb hK0 hN1 hno ε j1).2.2 *
        (term a b (N₁ + epIdx orb hK0 hN1 hno j1 + 1) : ℝ))
    (hsb1_ge1 : 1 ≤ sb1.evalR (epR orb hK0 hN1 hno ε j1).2.1
      (epR orb hK0 hN1 hno ε j1).2.2)
    (hdec0_eq : (term a b (N₁ + epIdx orb hK0 hN1 hno (j0 + 1)) : ℝ) =
      p2Alpha sa0 (epR orb hK0 hN1 hno ε j0).1.ya
        (epR orb hK0 hN1 hno ε j0).2.1 * ((2 ^ m₀ : ℕ) : ℝ) +
      p2Beta sa0 sb0 (epR orb hK0 hN1 hno ε j0).1.ya
        (epR orb hK0 hN1 hno ε j0).1.yb
        (epR orb hK0 hN1 hno ε j0).2.1 *
        (term a b (N₁ + epIdx orb hK0 hN1 hno j0 + 1) : ℝ))
    (hpos_beta : 0 ≤ p2Beta sa0 sb0
      (epR orb hK0 hN1 hno ε j0).1.ya
      (epR orb hK0 hN1 hno ε j0).1.yb
      (epR orb hK0 hN1 hno ε j0).2.1)
    (hM_le8 : (p2Alpha sa0 (epR orb hK0 hN1 hno ε j0).1.ya
        (epR orb hK0 hN1 hno ε j0).2.1 *
      (∏ i ∈ Finset.range (j1 - (j0 + 1)),
        (epR orb hK0 hN1 hno ε (j0 + 1 + i)).1.ya.evalR
          (epR orb hK0 hN1 hno ε (j0 + 1 + i)).2.1
          (epR orb hK0 hN1 hno ε (j0 + 1 + i)).2.2) *
      sa1.evalR (epR orb hK0 hN1 hno ε j1).2.1
        (epR orb hK0 hN1 hno ε j1).2.2) ≤ 8)
    (hpert : |((2 ^ m₁ : ℕ) : ℝ) -
      (p2Alpha sa0 (epR orb hK0 hN1 hno ε j0).1.ya
        (epR orb hK0 hN1 hno ε j0).2.1 *
      (∏ i ∈ Finset.range (j1 - (j0 + 1)),
        (epR orb hK0 hN1 hno ε (j0 + 1 + i)).1.ya.evalR
          (epR orb hK0 hN1 hno ε (j0 + 1 + i)).2.1
          (epR orb hK0 hN1 hno ε (j0 + 1 + i)).2.2) *
      sa1.evalR (epR orb hK0 hN1 hno ε j1).2.1
        (epR orb hK0 hN1 hno ε j1).2.2) * ((2 ^ m₀ : ℕ) : ℝ)| ≤
      10 ^ 8 * ε * ((2 ^ m₀ : ℕ) : ℝ)) :
    ((2 ^ m₁ : ℕ) : ℝ) ≤ (1 / 16 : ℝ) * ((2 ^ m₀ : ℕ) : ℝ) := by
  set ep := epIdx orb hK0 hN1 hno
  set nd := epNd orb hK0 hN1 hno ε
  set Y : ℕ → ℕ := fun j => term a b (N₁ + ep j)
  set Z : ℕ → ℕ := fun j => term a b (N₁ + ep j + 1)
  set D : ℕ → ℕ := fun j => nxtIb orb hK0 hN1 hno (ep j)
  set R : ℕ → SymSt × ℝ × ℝ := fun j => exSym a b K0 N₁ (nd j) (ep j) (D j)
  set t := j1 - (j0 + 1)
  let wStep : ℕ → ℝ := fun r => (R (j0 + 1 + r)).1.ya.evalR (R (j0 + 1 + r)).2.1 (R (j0 + 1 + r)).2.2
  let wProd : ℕ → ℝ := fun r => p2Alpha sa0 (R j0).1.ya (R j0).2.1 * (∏ i ∈ Finset.range r, wStep i)
  let Mg : ℝ := wProd t * sa1.evalR (R j1).2.1 (R j1).2.2
  have h2m0_pos : (0 : ℝ) < ((2 ^ m₀ : ℕ) : ℝ) := by positivity
  have hspec0 := epNdSp orb hK0 hN1 hno hε_pos hε1000 hmax5 j0
  have hsp0 := epSp orb hK0 hN1 hno j0
  have hspec1 := epNdSp orb hK0 hN1 hno hε_pos hε1000 hmax5 j1
  have hsp1 := epSp orb hK0 hN1 hno j1
  have hsnd1 := exSnd orb hK0 hN1 hno hε_pos hε1000 hspec1.1 hspec1.2.1
    hspec1.2.2 hsp1.2.2.2.2.1 hsp1.2.2.2.2.2.2
  have hp2s1 := (chkNdSp (chkTrNd hsnd1.tree_ok)).p2 sa1 sb1 hp2_1
  have hY_ge : ∀ r ≤ t, wProd r * ((2 ^ m₀ : ℕ) : ℝ) ≤ (Y (j0 + 1 + r) : ℝ) := by
    intro r hr
    induction r with
    | zero =>
      simp only [Nat.add_zero, wProd, Finset.range_zero, Finset.prod_empty, mul_one]
      have hnn := mul_nonneg hpos_beta (Nat.cast_nonneg (α := ℝ) (Z j0))
      linarith only [hdec0_eq, hnn]
    | succ r ih =>
      have hih := ih (by omega)
      set j := j0 + 1 + r
      have hsp := epSp orb hK0 hN1 hno j
      have hspec := epNdSp orb hK0 hN1 hno hε_pos hε1000 hmax5 j
      have hsnd := exSnd orb hK0 hN1 hno hε_pos hε1000 hspec.1 hspec.2.1
        hspec.2.2 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2
      have hnt := ep_next_terms orb hK0 hN1 hno j
      have hY_rec : (Y (j + 1) : ℝ) = wStep r * (Y j : ℝ) +
          (R j).1.yb.evalR (R j).2.1 (R j).2.2 * (Z j : ℝ) := by
        dsimp only [Y]; rw [hnt.1]; exact hsnd.y_eq
      have hw_eq : wProd (r + 1) = wProd r * wStep r := by
        dsimp [wProd]; rw [Finset.prod_range_succ]; ring
      have hwnn : 0 ≤ wStep r := (R j).1.ya.evalR_nonneg hsnd.u0_nonneg hsnd.u1_nonneg
      have hyb_nn := (R j).1.yb.evalR_nonneg hsnd.u0_nonneg hsnd.u1_nonneg
      rw [show j0 + 1 + (r + 1) = j + 1 by omega, hw_eq, hY_rec]
      have hm1 := mul_le_mul_of_nonneg_left hih hwnn
      have hm2 := mul_nonneg hyb_nn (Nat.cast_nonneg (α := ℝ) (Z j))
      linarith only [hm1, hm2]
  have hstrict : Mg * ((2 ^ m₀ : ℕ) : ℝ) < ((2 ^ m₁ : ℕ) : ℝ) := by
    have hYt := hY_ge t (le_refl t)
    rw [show j0 + 1 + t = j1 by omega] at hYt
    have hsa1_nn := sa1.evalR_nonneg hsnd1.u0_nonneg hsnd1.u1_nonneg
    have hZ1_pos : (0 : ℝ) < (Z j1 : ℝ) := by exact_mod_cast term_pos a b orb.ha orb.hb _
    dsimp only [Mg]; rw [hm1_eq]
    have h1 := mul_le_mul_of_nonneg_left hYt hsa1_nn
    have h2 : (Z j1 : ℝ) ≤ sb1.evalR (R j1).2.1 (R j1).2.2 * (Z j1 : ℝ) := by
      have := mul_le_mul_of_nonneg_right hsb1_ge1 hZ1_pos.le; linarith only [this]
    linarith only [h1, h2, hZ1_pos]
  by_contra hgt16
  push Not at hgt16
  have hrat_lo : (1 / 16 : ℝ) < ((2 ^ m₁ : ℕ) : ℝ) / ((2 ^ m₀ : ℕ) : ℝ) := by
    rw [lt_div_iff₀ h2m0_pos]; linarith only [hgt16]
  have hrat_hi : ((2 ^ m₁ : ℕ) : ℝ) / ((2 ^ m₀ : ℕ) : ℝ) < 16 := by
    rw [div_lt_iff₀ h2m0_pos]
    have hup := (abs_le.1 hpert).2
    have hε_small : 10 ^ 8 * ε ≤ 1 / 200 := le_trans hε_Δ (by linarith only [min_le_right Δ₁ (1 / 100 : ℝ)])
    have h1 := mul_le_mul_of_nonneg_right hM_le8 h2m0_pos.le
    have h2 := mul_le_mul_of_nonneg_right hε_small h2m0_pos.le
    linarith only [hup, h1, h2, h2m0_pos]
  obtain ⟨ti, hti⟩ := exists_dyadicTarget_of_pow_two_ratio hrat_lo hrat_hi
  have hu_in_D : ∀ j, (R j).2.1 ∈ D_nat ∧ (R j).2.2 ∈ D_nat := fun j => by
    have hspec := epNdSp orb hK0 hN1 hno hε_pos hε1000 hmax5 j
    have hsp := epSp orb hK0 hN1 hno j
    have hsnd := exSnd orb hK0 hN1 hno hε_pos hε1000 hspec.1 hspec.2.1
      hspec.2.2 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2
    have hnv_le2 : (R j).1.nv ≤ 2 := (chkNdSp (chkTrNd hsnd.tree_ok)).nv_le2
    have hcases : (R j).1.nv = 0 ∨ (R j).1.nv = 1 ∨ (R j).1.nv = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · obtain ⟨hu0, hu1, _⟩ := hsnd.nv0 h0
      exact ⟨hu0 ▸ zero_mem_D_nat, hu1 ▸ zero_mem_D_nat⟩
    · obtain ⟨hu1, _, _, _, _, q, _, hq5, _, hu0⟩ := hsnd.nv1 h1
      exact ⟨hu0 ▸ inv_nat_mem_D_nat hq5, hu1 ▸ zero_mem_D_nat⟩
    · obtain ⟨q₀, q₁, _, _, hq0_5, hq1_5, _, _, hu0, hu1⟩ := hsnd.nv2 h2
      exact ⟨hu0 ▸ inv_nat_mem_D_nat hq0_5, hu1 ▸ inv_nat_mem_D_nat hq1_5⟩
  have hpOut_mem : (sa0, (R j0).1.ya) ∈ p2Outs := by
    unfold p2Outs; rw [Finset.mem_biUnion]
    refine ⟨(nd j0, (R j0).1), (memReach _ _).2
      ⟨(memTNs _).2 hspec0.1,
       exMemCol orb hK0 hN1 hno hspec0.2.1 hsp0.2.2.2.2.1 hsp0.2.2.2.2.2.2⟩, ?_⟩
    rw [hp2_0]; simp
  have hseq_mem : ∀ i : Fin t, (R (j0 + 1 + i.val)).1.ya ∈ np2Yas := fun i => by
    unfold np2Yas; rw [Finset.mem_image]
    have hspec := epNdSp orb hK0 hN1 hno hε_pos hε1000 hmax5 (j0 + 1 + i.val)
    have hsp := epSp orb hK0 hN1 hno (j0 + 1 + i.val)
    refine ⟨(nd (j0 + 1 + i.val), (R (j0 + 1 + i.val)).1), (memReach _ _).2
      ⟨(memTNs _).2 hspec.1,
       exMemCol orb hK0 hN1 hno hspec.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2⟩, rfl⟩
  have hpIn_mem : sa1 ∈ p2Ins := by
    unfold p2Ins; rw [Finset.mem_biUnion]
    refine ⟨(nd j1, (R j1).1), (memReach _ _).2
      ⟨(memTNs _).2 hspec1.1,
       exMemCol orb hK0 hN1 hno hspec1.2.1 hsp1.2.2.2.2.1 hsp1.2.2.2.2.2.2⟩, ?_⟩
    rw [hp2_1]; simp
  have hM_eq_fin : Mg = p2Alpha sa0 (R j0).1.ya (R j0).2.1 *
      (∏ i : Fin t, (R (j0 + 1 + i.val)).1.ya.evalR (R (j0 + 1 + i.val)).2.1 (R (j0 + 1 + i.val)).2.2) *
      sa1.evalR (R j1).2.1 0 := by
    dsimp only [Mg, wProd]
    rw [Fin.prod_univ_eq_prod_range (fun k => (R (j0 + 1 + k)).1.ya.evalR (R (j0 + 1 + k)).2.1 (R (j0 + 1 + k)).2.2) t,
        Poly2.evalR_eq_of_noU1 hp2s1.sa_noU1 _ _ 0]
  have hM_lt_ti : Mg < dyadicTarget ti := by
    rw [← hti, lt_div_iff₀ h2m0_pos]; exact hstrict
  have hgap := hΔ1 (sa0, (R j0).1.ya) hpOut_mem t (le_of_lt ht_lt)
    (fun i => (R (j0 + 1 + i.val)).1.ya) hseq_mem sa1 hpIn_mem
    (R j0).2.1 (hu_in_D j0).1
    (fun i => ((R (j0 + 1 + i.val)).2.1, (R (j0 + 1 + i.val)).2.2)) (fun i => hu_in_D (j0 + 1 + i.val))
    (R j1).2.1 (hu_in_D j1).1 ti (hM_eq_fin ▸ hM_lt_ti)
  rw [← hM_eq_fin, ← hti] at hgap
  have hup := (abs_le.1 hpert).2
  have hε_Δ1 : 10 ^ 8 * ε ≤ Δ₁ / 2 := le_trans hε_Δ (by linarith only [min_le_left Δ₁ (1 / 100 : ℝ)])
  have hdiv_le : ((2 ^ m₁ : ℕ) : ℝ) / ((2 ^ m₀ : ℕ) : ℝ) ≤ Mg + 10 ^ 8 * ε := by
    rw [div_le_iff₀ h2m0_pos]; linarith only [hup]
  linarith only [hgap, hdiv_le, hε_Δ1, hΔ1_pos]
private lemma regP2M2O {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (hK0 : 5 ≤ K0) (hN1 : orb.N₀ ≤ N₁)
    (hno : NoU0Sm a b K0 N₁)
    {ε : ℝ} (hε_pos : 0 < ε) (hε1000 : ε ≤ 1 / 1000)
    (hmax5 : ∀ n ≥ N₁, 5 < max (term a b n) (term a b (n + 1)))
    {j0 j1 r : ℕ} {sa0 sa1 sb1 : Poly2} (hr1_lt : r + 1 < j1 - (j0 + 1))
    (hp2_1 : (epR orb hK0 hN1 hno ε j1).1.p2Data = some (sa1, sb1))
    (hmid_norm : ∀ j, j0 + 1 ≤ j → j < j1 →
      (term a b (N₁ + epIdx orb hK0 hN1 hno j + 1) : ℝ) ≤ ε * (term a b (N₁ + epIdx orb hK0 hN1 hno j) : ℝ))
    (hmid_dpos : ∀ j, j0 + 1 ≤ j → j < j1 → 1 ≤ nxtIb orb hK0 hN1 hno (epIdx orb hK0 hN1 hno j))
    (hmid_np2 : ∀ j, j0 + 1 ≤ j → j < j1 →
      (epR orb hK0 hN1 hno ε j).1.p2Data = none)
    (hstep_props : ∀ r' < j1 - (j0 + 1),
      let j := j0 + 1 + r'
      let R := epR orb hK0 hN1 hno ε j
      epNd orb hK0 hN1 hno ε (j + 1) =
        nxtT R.1 (orbA a b K0 N₁ (epIdx orb hK0 hN1 hno j + nxtIb orb hK0 hN1 hno (epIdx orb hK0 hN1 hno j) + 1)) ∧
      orbA a b K0 N₁ (epIdx orb hK0 hN1 hno j + nxtIb orb hK0 hN1 hno (epIdx orb hK0 hN1 hno j) + 1) ∈ ibEdges R.1.cur)
    (hM_from : ∀ r' ≤ j1 - (j0 + 1),
      let R := fun j => epR orb hK0 hN1 hno ε j
      let wP := fun k => p2Alpha sa0 (R j0).1.ya (R j0).2.1 *
        (∏ i ∈ Finset.range k, (R (j0 + 1 + i)).1.ya.evalR (R (j0 + 1 + i)).2.1 (R (j0 + 1 + i)).2.2)
      wP (j1 - (j0 + 1)) * sa1.evalR (R j1).2.1 (R j1).2.2 ≤ wP r' * mAnyR (epNd orb hK0 hN1 hno ε (j0 + 1 + r')))
    (hwProd_nn : 0 ≤ p2Alpha sa0 (epR orb hK0 hN1 hno ε j0).1.ya
      (epR orb hK0 hN1 hno ε j0).2.1 *
      (∏ i ∈ Finset.range r,
        (epR orb hK0 hN1 hno ε (j0 + 1 + i)).1.ya.evalR
          (epR orb hK0 hN1 hno ε (j0 + 1 + i)).2.1
          (epR orb hK0 hN1 hno ε (j0 + 1 + i)).2.2))
    (hwle : p2Alpha sa0 (epR orb hK0 hN1 hno ε j0).1.ya
      (epR orb hK0 hN1 hno ε j0).2.1 *
      (∏ i ∈ Finset.range r,
        (epR orb hK0 hN1 hno ε (j0 + 1 + i)).1.ya.evalR
          (epR orb hK0 hN1 hno ε (j0 + 1 + i)).2.1
          (epR orb hK0 hN1 hno ε (j0 + 1 + i)).2.2) ≤ 2 / 3)
    (hwc :
      let R := fun j => epR orb hK0 hN1 hno ε j;
      let wP := p2Alpha sa0 (R j0).1.ya (R j0).2.1 *
        (∏ i ∈ Finset.range r, (R (j0 + 1 + i)).1.ya.evalR (R (j0 + 1 + i)).2.1 (R (j0 + 1 + i)).2.2);
      wP = 2 / 3 ∨ wP = 238 / 375 ∨ wP = 28322 / 46875)
    (hwStepA : (epR orb hK0 hN1 hno ε (j0 + 1 + r)).1.ya.evalR
      (epR orb hK0 hN1 hno ε (j0 + 1 + r)).2.1
      (epR orb hK0 hN1 hno ε (j0 + 1 + r)).2.2 = 7 / 3)
    (hm2p3o : isLM2O (epNd orb hK0 hN1 hno ε (j0 + 1 + (r + 1) + 1)) = true)
    (hyaB : (epR orb hK0 hN1 hno ε (j0 + 1 + (r + 1))).1.ya = ⟨6, 48, 0, 0⟩)
    (heq0_7 : (effCaps (epNd orb hK0 hN1 hno ε (j0 + 1 + (r + 1)))
      (epR orb hK0 hN1 hno ε (j0 + 1 + (r + 1))).1).1 = 7) :
    let R := fun j => epR orb hK0 hN1 hno ε j
    let Mg := (p2Alpha sa0 (R j0).1.ya (R j0).2.1 *
      (∏ i ∈ Finset.range (j1 - (j0 + 1)), (R (j0 + 1 + i)).1.ya.evalR (R (j0 + 1 + i)).2.1 (R (j0 + 1 + i)).2.2)) *
      sa1.evalR (R j1).2.1 (R j1).2.2
    Mg < 198 / 100 ∨ (201 / 100 ≤ Mg ∧ Mg ≤ 399 / 100) := by
  set ep := epIdx orb hK0 hN1 hno
  set nd := epNd orb hK0 hN1 hno ε
  set D : ℕ → ℕ := fun j => nxtIb orb hK0 hN1 hno (ep j)
  set R : ℕ → SymSt × ℝ × ℝ := fun j => exSym a b K0 N₁ (nd j) (ep j) (D j)
  set t := j1 - (j0 + 1)
  let wStep : ℕ → ℝ := fun k => (R (j0 + 1 + k)).1.ya.evalR (R (j0 + 1 + k)).2.1 (R (j0 + 1 + k)).2.2
  let wProd : ℕ → ℝ := fun k => p2Alpha sa0 (R j0).1.ya (R j0).2.1 * (∏ i ∈ Finset.range k, wStep i)
  let Mg : ℝ := wProd t * sa1.evalR (R j1).2.1 (R j1).2.2
  change Mg < 198 / 100 ∨ (201 / 100 ≤ Mg ∧ Mg ≤ 399 / 100)
  change wProd r = 2 / 3 ∨ wProd r = 238 / 375 ∨ wProd r = 28322 / 46875 at hwc
  change wStep r = 7 / 3 at hwStepA
  change wProd r ≤ 2 / 3 at hwle
  change 0 ≤ wProd r at hwProd_nn
  set jB := j0 + 1 + (r + 1)
  have hspecB := epNdSp orb hK0 hN1 hno hε_pos hε1000 hmax5 jB
  have hspB := epSp orb hK0 hN1 hno jB
  have hsndB := exSnd orb hK0 hN1 hno hε_pos hε1000 hspecB.1 hspecB.2.1
    hspecB.2.2 hspB.2.2.2.2.1 hspB.2.2.2.2.2.2
  have heffB := efCpSnd orb hK0 hN1 hno hε_pos hε1000 hspecB.1 hspecB.2.1
    (hmid_norm jB (by omega) (by omega)) hspecB.2.2 hspB.2.2.2.2.1 hspB.2.2.2.2.2.2
  have hnsB := chkNdSp (chkTrNd hsndB.tree_ok)
  have hspec1 := epNdSp orb hK0 hN1 hno hε_pos hε1000 hmax5 j1
  have hsp1 := epSp orb hK0 hN1 hno j1
  have hsnd1 := exSnd orb hK0 hN1 hno hε_pos hε1000 hspec1.1 hspec1.2.1
    hspec1.2.2 hsp1.2.2.2.2.1 hsp1.2.2.2.2.2.2
  have hns1 := chkNdSp (chkTrNd hsnd1.tree_ok)
  have hp2s1 := hns1.p2 sa1 sb1 hp2_1
  have hw1_eq : wProd (r + 1) = (7 / 3 : ℝ) * wProd r := by
    dsimp [wProd]; rw [Finset.prod_range_succ, hwStepA]; ring
  have hwStepB_nn : 0 ≤ wStep (r + 1) := (R jB).1.ya.evalR_nonneg hsndB.u0_nonneg hsndB.u1_nonneg
  have hu0B_le7 : (R jB).2.1 ≤ 1 / (7 : ℝ) := by
    have hu0 : (R jB).2.1 ≤ 1 / ((effCaps (nd jB) (R jB).1).1 : ℝ) := heffB.2.2.1
    rw [heq0_7] at hu0; push_cast at hu0; exact hu0
  have hwStepB_le : wStep (r + 1) ≤ 5 / 7 := by
    dsimp only [wStep]; rw [hyaB]; unfold Poly2.evalR
    norm_num; linarith only [hu0B_le7]
  have hw2_le : wProd (r + 2) ≤ 10 / 9 := by
    have hw_eq : wProd (r + 2) = wProd (r + 1) * wStep (r + 1) := by
      dsimp [wProd]; rw [Finset.prod_range_succ]; ring
    rw [hw_eq, hw1_eq]
    have h1 := mul_le_mul (by linarith only [hwle] : (7 / 3 : ℝ) * wProd r ≤ 14 / 9) hwStepB_le hwStepB_nn (by norm_num)
    linarith only [h1]
  by_cases hr2t : r + 2 = t
  · have hm2_j1 : isLM2O (nd j1) = true := by rwa [show j1 = jB + 1 by omega]
    rcases hp2s1.b4_m2p3o hm2_j1 with hltC | hsa36
    · left
      have hcap := sa1.evalR_le_cap hns1.q0_pos (by decide : 0 < 1) hsnd1.u0_nonneg hsnd1.u0_le (le_refl 0) (by norm_num)
      simp only [Nat.cast_one] at hcap
      rw [← Poly2.evalR_eq_of_noU1 hp2s1.sa_noU1 (R j1).2.1 (R j1).2.2 0] at hcap
      have hb4r : 10 * (sa1.evalCapNum (R j1).1.q0 1 : ℝ) * 100 < 198 * 9 * (18 * ((R j1).1.q0 : ℝ) * 1) := by
        have : ((10 * sa1.evalCapNum (R j1).1.q0 1 * 100 : ℕ) : ℝ) < ((198 * 9 * 18 * (R j1).1.q0 : ℕ) : ℝ) := by
          exact_mod_cast hltC
        push_cast at this; linarith only [this]
      have hsa_lt : (10 / 9 : ℝ) * sa1.evalR (R j1).2.1 (R j1).2.2 < 198 / 100 := by
        have hq0p : (0 : ℝ) < ((R j1).1.q0 : ℝ) := Nat.cast_pos.2 hns1.q0_pos
        have hden : (0 : ℝ) < 9 * (18 * ((R j1).1.q0 : ℝ) * 1) := by linarith only [hq0p]
        have h1 : (10 / 9 : ℝ) * ((sa1.evalCapNum (R j1).1.q0 1 : ℝ) / (18 * ((R j1).1.q0 : ℝ) * 1)) < 198 / 100 := by
          rw [div_mul_div_comm, div_lt_iff₀ hden]; linarith only [hb4r]
        have h2 := mul_le_mul_of_nonneg_left hcap (by norm_num : (0 : ℝ) ≤ 10 / 9)
        linarith only [h1, h2]
      dsimp only [Mg]; rw [← hr2t]
      have hm := mul_le_mul_of_nonneg_right hw2_le (sa1.evalR_nonneg hsnd1.u0_nonneg hsnd1.u1_nonneg)
      linarith only [hm, hsa_lt]
    · have hq_ex : ∃ q : ℕ, q.Prime ∧ 7 ≤ q ∧ (R jB).2.1 = 1 / (q : ℝ) := by
        have hle2 : (R jB).1.nv ≤ 2 := hnsB.nv_le2
        have hne0 : (R jB).1.nv ≠ 0 := fun h0 => by
          have hc := (hsndB.nv0 h0).2.2.2.2.1; rw [hyaB] at hc; cases hc
        have h12 : (R jB).1.nv = 1 ∨ (R jB).1.nv = 2 := by omega
        have hq7 : ∀ q : ℕ, (1 : ℝ) / (q : ℝ) ≤ 1 / (7 : ℝ) → 0 < q → 7 ≤ q := fun q hle hqp => by
          have h1 : (7 : ℝ) ≤ (q : ℝ) := by
            rw [div_le_div_iff₀ (by exact_mod_cast hqp) (by norm_num)] at hle; linarith only [hle]
          exact_mod_cast h1
        rcases h12 with h1 | h2
        · obtain ⟨_, _, _, _, _, q, hqp, _, _, hu0⟩ := hsndB.nv1 h1
          have hu := hu0B_le7; rw [hu0] at hu
          exact ⟨q, hqp, hq7 q hu hqp.pos, hu0⟩
        · obtain ⟨q, _, hqp, _, _, _, _, _, hu0, _⟩ := hsndB.nv2 h2
          have hu := hu0B_le7; rw [hu0] at hu
          exact ⟨q, hqp, hq7 q hu hqp.pos, hu0⟩
      obtain ⟨q, hqp, hq7, hu0q⟩ := hq_ex
      have hMeq : Mg = (14 / 9 : ℝ) * (1 + 8 / (q : ℝ)) * wProd r := by
        dsimp only [Mg]; rw [← hr2t]
        have hw_eq : wProd (r + 2) = wProd (r + 1) * wStep (r + 1) := by
          dsimp [wProd]; rw [Finset.prod_range_succ]; ring
        rw [hw_eq, hw1_eq, hsa36]; dsimp only [wStep]; rw [hyaB, hu0q]
        unfold Poly2.evalR; norm_num; ring
      by_cases hq7_eq : q = 7
      · rw [hMeq, hq7_eq]; right
        rcases hwc with heq | heq | heq <;> rw [heq] <;> norm_num
      · left
        have hq11 : 11 ≤ q := by
          by_contra hlt; push Not at hlt
          have hq8 : 8 ≤ q := by omega
          interval_cases q <;> exact absurd hqp (by decide)
        have h8q : 8 / (q : ℝ) ≤ 8 / 11 := by
          have : (11 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq11
          gcongr
        rw [hMeq]
        have hm := mul_le_mul (by linarith only [h8q] : (14 / 9 : ℝ) * (1 + 8 / (q : ℝ)) ≤ (14 / 9 : ℝ) * (19 / 11))
          hwle hwProd_nn (by norm_num)
        linarith only [hm]
  · left
    have hr2_lt : r + 2 < t := by omega
    set jC := j0 + 1 + (r + 2)
    have hprC := hstep_props (r + 2) hr2_lt
    have hspecC := epNdSp orb hK0 hN1 hno hε_pos hε1000 hmax5 jC
    have hspC := epSp orb hK0 hN1 hno jC
    have hsndC := exSnd orb hK0 hN1 hno hε_pos hε1000 hspecC.1 hspecC.2.1
      hspecC.2.2 hspC.2.2.2.2.1 hspC.2.2.2.2.2.2
    have heffC := efCpSnd orb hK0 hN1 hno hε_pos hε1000 hspecC.1 hspecC.2.1
      (hmid_norm jC (by omega) (by omega)) hspecC.2.2 hspC.2.2.2.2.1 hspC.2.2.2.2.2.2
    have hnsC := chkNdSp (chkTrNd hsndC.tree_ok)
    have hpneC : (R jC).1.path.isEmpty = false :=
      neNilLen hsndC.path_len (hmid_dpos jC (by omega) (by omega))
    have hchkC := hnsC.nonP2 (hmid_np2 jC (by omega) (by omega)) hpneC
    have hspC_chk := hchkC.edge _ hprC.2
    rw [← hprC.1] at hspC_chk
    have hm2p3o' : isLM2O (nd jC) = true := by rwa [show jC = jB + 1 by omega]
    have hb4C3 := hspC_chk.2.2.2.2.2.1 hm2p3o'
    set eq0 := (effCaps (nd jC) (R jC).1).1
    set eq1 := (effCaps (nd jC) (R jC).1).2
    have hya_c : wStep (r + 2) ≤ ((R jC).1.ya.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) :=
      (R jC).1.ya.evalR_le_cap heffC.1 heffC.2.1 hsndC.u0_nonneg heffC.2.2.1 hsndC.u1_nonneg heffC.2.2.2
    have hden : (0 : ℝ) < 18 * (eq0 : ℝ) * (eq1 : ℝ) :=
      mul_pos (mul_pos (by norm_num) (Nat.cast_pos.2 heffC.1)) (Nat.cast_pos.2 heffC.2.1)
    have hrC : 10 * ((R jC).1.ya.evalCapNum eq0 eq1 : ℝ) * (mAnyNum (nd (jC + 1)) : ℝ) * 100 <
        198 * 9 * 315 * (18 * (eq0 : ℝ) * (eq1 : ℝ)) := by
      have : ((10 * (R jC).1.ya.evalCapNum eq0 eq1 * mAnyNum (nd (jC + 1)) * 100 : ℕ) : ℝ) <
          ((198 * 9 * 315 * 18 * eq0 * eq1 : ℕ) : ℝ) := by exact_mod_cast hb4C3
      push_cast at this; linarith only [this]
    have hw3 : wProd (r + 3) * mAnyR (nd (jC + 1)) < 198 / 100 := by
      have hw_eq : wProd (r + 3) = wProd (r + 2) * wStep (r + 2) := by
        dsimp [wProd]; rw [Finset.prod_range_succ]; ring
      rw [hw_eq]
      have h1 : (10 / 9 : ℝ) * (wStep (r + 2) * mAnyR (nd (jC + 1))) < 198 / 100 := by
        have h2 : wStep (r + 2) * mAnyR (nd (jC + 1)) ≤
            ((R jC).1.ya.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) * ((mAnyNum (nd (jC + 1)) : ℝ) / 315) :=
          mul_le_mul_of_nonneg_right hya_c (mAnyR_nonneg _)
        have hden3 : (0 : ℝ) < 9 * (18 * (eq0 : ℝ) * (eq1 : ℝ) * 315) :=
          mul_pos (by norm_num) (mul_pos hden (by norm_num))
        have h3 : (10 / 9 : ℝ) * (((R jC).1.ya.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) *
            ((mAnyNum (nd (jC + 1)) : ℝ) / 315)) < 198 / 100 := by
          rw [div_mul_div_comm, div_mul_div_comm, div_lt_iff₀ hden3]; linarith only [hrC]
        have h4 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 10 / 9)
        linarith only [h3, h4]
      have hnn : 0 ≤ wStep (r + 2) * mAnyR (nd (jC + 1)) :=
        mul_nonneg ((R jC).1.ya.evalR_nonneg hsndC.u0_nonneg hsndC.u1_nonneg) (mAnyR_nonneg _)
      have h5 := mul_le_mul_of_nonneg_right hw2_le hnn
      linarith only [h1, h5]
    have hM3 : Mg ≤ wProd (r + 3) * mAnyR (nd (jC + 1)) := by
      rw [show jC + 1 = j0 + 1 + (r + 3) by omega]; exact hM_from (r + 3) (by omega)
    exact lt_of_le_of_lt hM3 hw3
private lemma regP2M2R {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (hK0 : 5 ≤ K0) (hN1 : orb.N₀ ≤ N₁)
    (hno : NoU0Sm a b K0 N₁)
    {ε : ℝ} (hε_pos : 0 < ε) (hε1000 : ε ≤ 1 / 1000)
    (hmax5 : ∀ n ≥ N₁, 5 < max (term a b n) (term a b (n + 1)))
    {j0 j1 r : ℕ} {sa0 sa1 sb1 : Poly2} (hr1_lt : r + 1 < j1 - (j0 + 1))
    (hp2_1 : (epR orb hK0 hN1 hno ε j1).1.p2Data = some (sa1, sb1))
    (hmid_norm : ∀ j, j0 + 1 ≤ j → j < j1 →
      (term a b (N₁ + epIdx orb hK0 hN1 hno j + 1) : ℝ) ≤ ε * (term a b (N₁ + epIdx orb hK0 hN1 hno j) : ℝ))
    (hmid_dpos : ∀ j, j0 + 1 ≤ j → j < j1 → 1 ≤ nxtIb orb hK0 hN1 hno (epIdx orb hK0 hN1 hno j))
    (hmid_np2 : ∀ j, j0 + 1 ≤ j → j < j1 →
      (epR orb hK0 hN1 hno ε j).1.p2Data = none)
    (hstep_props : ∀ r' < j1 - (j0 + 1),
      let j := j0 + 1 + r'
      let R := epR orb hK0 hN1 hno ε j
      epNd orb hK0 hN1 hno ε (j + 1) =
        nxtT R.1 (orbA a b K0 N₁ (epIdx orb hK0 hN1 hno j + nxtIb orb hK0 hN1 hno (epIdx orb hK0 hN1 hno j) + 1)) ∧
      orbA a b K0 N₁ (epIdx orb hK0 hN1 hno j + nxtIb orb hK0 hN1 hno (epIdx orb hK0 hN1 hno j) + 1) ∈ ibEdges R.1.cur)
    (hM_from : ∀ r' ≤ j1 - (j0 + 1),
      let R := fun j => epR orb hK0 hN1 hno ε j
      let wP := fun k => p2Alpha sa0 (R j0).1.ya (R j0).2.1 *
        (∏ i ∈ Finset.range k, (R (j0 + 1 + i)).1.ya.evalR (R (j0 + 1 + i)).2.1 (R (j0 + 1 + i)).2.2)
      wP (j1 - (j0 + 1)) * sa1.evalR (R j1).2.1 (R j1).2.2 ≤ wP r' * mAnyR (epNd orb hK0 hN1 hno ε (j0 + 1 + r')))
    (hwProd_nn : 0 ≤ p2Alpha sa0 (epR orb hK0 hN1 hno ε j0).1.ya
      (epR orb hK0 hN1 hno ε j0).2.1 *
      (∏ i ∈ Finset.range r,
        (epR orb hK0 hN1 hno ε (j0 + 1 + i)).1.ya.evalR
          (epR orb hK0 hN1 hno ε (j0 + 1 + i)).2.1
          (epR orb hK0 hN1 hno ε (j0 + 1 + i)).2.2))
    (hwle : p2Alpha sa0 (epR orb hK0 hN1 hno ε j0).1.ya
      (epR orb hK0 hN1 hno ε j0).2.1 *
      (∏ i ∈ Finset.range r,
        (epR orb hK0 hN1 hno ε (j0 + 1 + i)).1.ya.evalR
          (epR orb hK0 hN1 hno ε (j0 + 1 + i)).2.1
          (epR orb hK0 hN1 hno ε (j0 + 1 + i)).2.2) ≤ 2 / 3)
    (hwc :
      let R := fun j => epR orb hK0 hN1 hno ε j;
      let wP := p2Alpha sa0 (R j0).1.ya (R j0).2.1 *
        (∏ i ∈ Finset.range r, (R (j0 + 1 + i)).1.ya.evalR (R (j0 + 1 + i)).2.1 (R (j0 + 1 + i)).2.2);
      wP = 2 / 3 ∨ wP = 238 / 375 ∨ wP = 28322 / 46875)
    (hwStepA : (epR orb hK0 hN1 hno ε (j0 + 1 + r)).1.ya.evalR
      (epR orb hK0 hN1 hno ε (j0 + 1 + r)).2.1
      (epR orb hK0 hN1 hno ε (j0 + 1 + r)).2.2 = 7 / 3)
    (hm2pr : isLM2R (epNd orb hK0 hN1 hno ε (j0 + 1 + (r + 1) + 1)) = true)
    (hyaB : (epR orb hK0 hN1 hno ε (j0 + 1 + (r + 1))).1.ya = ⟨0, 18, 36, 36⟩) :
    let R := fun j => epR orb hK0 hN1 hno ε j
    let wP := fun k => p2Alpha sa0 (R j0).1.ya (R j0).2.1 *
      (∏ i ∈ Finset.range k, (R (j0 + 1 + i)).1.ya.evalR (R (j0 + 1 + i)).2.1 (R (j0 + 1 + i)).2.2)
    let Mg := wP (j1 - (j0 + 1)) * sa1.evalR (R j1).2.1 (R j1).2.2
    (Mg < 198 / 100 ∨ (201 / 100 ≤ Mg ∧ Mg ≤ 399 / 100)) ∨
    (r + 3 ≤ j1 - (j0 + 1) ∧ isLS (epNd orb hK0 hN1 hno ε (j0 + 1 + (r + 3))) = true ∧
      wP (r + 3) ≤ 2 / 3 ∧
      (wP (r + 3) < 297 / 500 ∨ wP (r + 3) = 2 / 3 ∨ wP (r + 3) = 238 / 375 ∨ wP (r + 3) = 28322 / 46875)) := by
  set ep := epIdx orb hK0 hN1 hno
  set nd := epNd orb hK0 hN1 hno ε
  set D : ℕ → ℕ := fun j => nxtIb orb hK0 hN1 hno (ep j)
  set R : ℕ → SymSt × ℝ × ℝ := fun j => exSym a b K0 N₁ (nd j) (ep j) (D j)
  set t := j1 - (j0 + 1)
  let wStep : ℕ → ℝ := fun k => (R (j0 + 1 + k)).1.ya.evalR (R (j0 + 1 + k)).2.1 (R (j0 + 1 + k)).2.2
  let wProd : ℕ → ℝ := fun k => p2Alpha sa0 (R j0).1.ya (R j0).2.1 * (∏ i ∈ Finset.range k, wStep i)
  let Mg : ℝ := wProd t * sa1.evalR (R j1).2.1 (R j1).2.2
  change (Mg < 198 / 100 ∨ (201 / 100 ≤ Mg ∧ Mg ≤ 399 / 100)) ∨
    (r + 3 ≤ t ∧ isLS (nd (j0 + 1 + (r + 3))) = true ∧
      wProd (r + 3) ≤ 2 / 3 ∧
      (wProd (r + 3) < 297 / 500 ∨ wProd (r + 3) = 2 / 3 ∨ wProd (r + 3) = 238 / 375 ∨ wProd (r + 3) = 28322 / 46875))
  change wProd r = 2 / 3 ∨ wProd r = 238 / 375 ∨ wProd r = 28322 / 46875 at hwc
  change wStep r = 7 / 3 at hwStepA
  change wProd r ≤ 2 / 3 at hwle
  change 0 ≤ wProd r at hwProd_nn
  set jB := j0 + 1 + (r + 1)
  have hspecB := epNdSp orb hK0 hN1 hno hε_pos hε1000 hmax5 jB
  have hspB := epSp orb hK0 hN1 hno jB
  have hsndB := exSnd orb hK0 hN1 hno hε_pos hε1000 hspecB.1 hspecB.2.1
    hspecB.2.2 hspB.2.2.2.2.1 hspB.2.2.2.2.2.2
  have hnsB := chkNdSp (chkTrNd hsndB.tree_ok)
  have hspec1 := epNdSp orb hK0 hN1 hno hε_pos hε1000 hmax5 j1
  have hsp1 := epSp orb hK0 hN1 hno j1
  have hsnd1 := exSnd orb hK0 hN1 hno hε_pos hε1000 hspec1.1 hspec1.2.1
    hspec1.2.2 hsp1.2.2.2.2.1 hsp1.2.2.2.2.2.2
  have hns1 := chkNdSp (chkTrNd hsnd1.tree_ok)
  have hp2s1 := hns1.p2 sa1 sb1 hp2_1
  have hw1_eq : wProd (r + 1) = (7 / 3 : ℝ) * wProd r := by
    dsimp [wProd]; rw [Finset.prod_range_succ, hwStepA]; ring
  have hwStepB_nn : 0 ≤ wStep (r + 1) := (R jB).1.ya.evalR_nonneg hsndB.u0_nonneg hsndB.u1_nonneg
  have hnv2B : (R jB).1.nv = 2 := by
    have hle2 : (R jB).1.nv ≤ 2 := hnsB.nv_le2
    have hne0 : (R jB).1.nv ≠ 0 := fun h0 => by
      have hc := (hsndB.nv0 h0).2.2.2.2.1; rw [hyaB] at hc; cases hc
    have hne1 : (R jB).1.nv ≠ 1 := fun h1 => by
      have hc := (hsndB.nv1 h1).2.2.2.1; rw [hyaB] at hc; cases hc
    omega
  obtain ⟨q₁, q2, hq1p, hq2p, hq1_5, hq2_5, _, _, hu0B, hu1B⟩ := hsndB.nv2 hnv2B
  have hwStepB_eq : wStep (r + 1) = 1 / (q₁ : ℝ) + 2 / (q2 : ℝ) + 2 / ((q₁ : ℝ) * (q2 : ℝ)) := by
    dsimp only [wStep]; rw [hyaB, hu0B, hu1B]; unfold Poly2.evalR; norm_num; ring
  have hmAny_m2 : mAnyR (nd (jB + 1)) = 2 := by
    unfold isLM2R at hm2pr; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hm2pr
    rcases hm2pr with ⟨⟨hsb, htg⟩, ⟨hi, hj⟩ | ⟨hi, hj⟩⟩ <;>
      (unfold mAnyR mAnyNum mAnyRow; rw [hi, hj, hsb, htg]; norm_num)
  by_cases hq55 : q₁ = 5 ∧ q2 = 5
  · have hw2_eq : wProd (r + 2) = (119 / 75 : ℝ) * wProd r := by
      have hw_eq : wProd (r + 2) = wProd (r + 1) * wStep (r + 1) := by
        dsimp [wProd]; rw [Finset.prod_range_succ]; ring
      rw [hw_eq, hw1_eq, hwStepB_eq, hq55.1, hq55.2]; norm_num; ring
    by_cases hr2t : r + 2 = t
    · left
      have hm2_j1 : isLM2R (nd j1) = true := by rwa [show j1 = jB + 1 by omega]
      rcases hp2s1.b4_m2pr hm2_j1 with hltC | hsa36
      · left
        have hcap := sa1.evalR_le_cap hns1.q0_pos (by decide : 0 < 1) hsnd1.u0_nonneg hsnd1.u0_le (le_refl 0) (by norm_num)
        simp only [Nat.cast_one] at hcap
        rw [← Poly2.evalR_eq_of_noU1 hp2s1.sa_noU1 (R j1).2.1 (R j1).2.2 0] at hcap
        have hb4r : 238 * (sa1.evalCapNum (R j1).1.q0 1 : ℝ) * 100 < 198 * 225 * (18 * ((R j1).1.q0 : ℝ) * 1) := by
          have : ((238 * sa1.evalCapNum (R j1).1.q0 1 * 100 : ℕ) : ℝ) < ((198 * 225 * 18 * (R j1).1.q0 : ℕ) : ℝ) := by
            exact_mod_cast hltC
          push_cast at this; linarith only [this]
        have hsa_lt : (238 / 225 : ℝ) * sa1.evalR (R j1).2.1 (R j1).2.2 < 198 / 100 := by
          have hq0p := hns1.q0_pos
          have h1 : (238 / 225 : ℝ) * ((sa1.evalCapNum (R j1).1.q0 1 : ℝ) / (18 * ((R j1).1.q0 : ℝ) * 1)) < 198 / 100 := by
            rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]; linarith only [hb4r]
          have h2 := mul_le_mul_of_nonneg_left hcap (by norm_num : (0 : ℝ) ≤ 238 / 225)
          linarith only [h1, h2]
        dsimp only [Mg]; rw [← hr2t, hw2_eq]
        have hm := mul_le_mul_of_nonneg_right (by linarith only [hwle] : (119 / 75 : ℝ) * wProd r ≤ 238 / 225)
          (sa1.evalR_nonneg hsnd1.u0_nonneg hsnd1.u1_nonneg)
        linarith only [hm, hsa_lt]
      · have hMeq : Mg = (238 / 75 : ℝ) * wProd r := by
          dsimp only [Mg]; rw [← hr2t, hw2_eq, hsa36]; unfold Poly2.evalR; norm_num; ring
        rw [hMeq]
        rcases hwc with heq | heq | heq <;> rw [heq]
        · right; norm_num
        · right; norm_num
        · left; norm_num
    · have hr2_lt : r + 2 < t := by omega
      set jC := j0 + 1 + (r + 2)
      have hprC := hstep_props (r + 2) hr2_lt
      have hspecC := epNdSp orb hK0 hN1 hno hε_pos hε1000 hmax5 jC
      have hspC := epSp orb hK0 hN1 hno jC
      have hsndC := exSnd orb hK0 hN1 hno hε_pos hε1000 hspecC.1 hspecC.2.1
        hspecC.2.2 hspC.2.2.2.2.1 hspC.2.2.2.2.2.2
      have heffC := efCpSnd orb hK0 hN1 hno hε_pos hε1000 hspecC.1 hspecC.2.1
        (hmid_norm jC (by omega) (by omega)) hspecC.2.2 hspC.2.2.2.2.1 hspC.2.2.2.2.2.2
      have hnsC := chkNdSp (chkTrNd hsndC.tree_ok)
      have hpneC : (R jC).1.path.isEmpty = false :=
        neNilLen hsndC.path_len (hmid_dpos jC (by omega) (by omega))
      have hchkC := hnsC.nonP2 (hmid_np2 jC (by omega) (by omega)) hpneC
      have hspC_chk := hchkC.edge _ hprC.2
      rw [← hprC.1] at hspC_chk
      have hm2pr' : isLM2R (nd jC) = true := by rwa [show jC = jB + 1 by omega]
      rcases hspC_chk.2.2.2.2.2.2 hm2pr' with hltC | ⟨hls_next, hyaC, _heq0_5C⟩
      · left; left
        set eq0 := (effCaps (nd jC) (R jC).1).1
        set eq1 := (effCaps (nd jC) (R jC).1).2
        have hya_c : wStep (r + 2) ≤ ((R jC).1.ya.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) :=
          (R jC).1.ya.evalR_le_cap heffC.1 heffC.2.1 hsndC.u0_nonneg heffC.2.2.1 hsndC.u1_nonneg heffC.2.2.2
        have hden : (0 : ℝ) < 18 * (eq0 : ℝ) * (eq1 : ℝ) := by have := heffC.1; have := heffC.2.1; positivity
        have hrC : 238 * ((R jC).1.ya.evalCapNum eq0 eq1 : ℝ) * (mAnyNum (nd (jC + 1)) : ℝ) * 100 <
            198 * 225 * 315 * (18 * (eq0 : ℝ) * (eq1 : ℝ)) := by
          have : ((238 * (R jC).1.ya.evalCapNum eq0 eq1 * mAnyNum (nd (jC + 1)) * 100 : ℕ) : ℝ) <
              ((198 * 225 * 315 * 18 * eq0 * eq1 : ℕ) : ℝ) := by exact_mod_cast hltC
          push_cast at this; linarith only [this]
        have hw3 : wProd (r + 3) * mAnyR (nd (jC + 1)) < 198 / 100 := by
          have hw_eq : wProd (r + 3) = wProd (r + 2) * wStep (r + 2) := by
            dsimp [wProd]; rw [Finset.prod_range_succ]; ring
          rw [hw_eq, hw2_eq]
          have h1 : (238 / 225 : ℝ) * (wStep (r + 2) * mAnyR (nd (jC + 1))) < 198 / 100 := by
            have h2 : wStep (r + 2) * mAnyR (nd (jC + 1)) ≤
                ((R jC).1.ya.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) * ((mAnyNum (nd (jC + 1)) : ℝ) / 315) :=
              mul_le_mul_of_nonneg_right hya_c (by unfold mAnyR; positivity)
            have h3 : (238 / 225 : ℝ) * (((R jC).1.ya.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) *
                ((mAnyNum (nd (jC + 1)) : ℝ) / 315)) < 198 / 100 := by
              rw [div_mul_div_comm, div_mul_div_comm, div_lt_iff₀ (by positivity)]; linarith only [hrC]
            have h4 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 238 / 225)
            linarith only [h3, h4]
          have hnn : 0 ≤ wStep (r + 2) * mAnyR (nd (jC + 1)) :=
            mul_nonneg ((R jC).1.ya.evalR_nonneg hsndC.u0_nonneg hsndC.u1_nonneg) (by unfold mAnyR; positivity)
          have h5 := mul_le_mul_of_nonneg_right (by linarith only [hwle] : (119 / 75 : ℝ) * wProd r ≤ 238 / 225) hnn
          linarith only [h1, h5]
        have hM3 : Mg ≤ wProd (r + 3) * mAnyR (nd (jC + 1)) := by
          rw [show jC + 1 = j0 + 1 + (r + 3) by omega]; exact hM_from (r + 3) (by omega)
        exact lt_of_le_of_lt hM3 hw3
      · right
        have hq3_ex : ∃ q3 : ℕ, q3.Prime ∧ 5 ≤ q3 ∧ (R jC).2.1 = 1 / (q3 : ℝ) := by
          have hle2 : (R jC).1.nv ≤ 2 := hnsC.nv_le2
          have hne0 : (R jC).1.nv ≠ 0 := fun h0 => by
            have hc := (hsndC.nv0 h0).2.2.2.2.1; rw [hyaC] at hc; cases hc
          have h12 : (R jC).1.nv = 1 ∨ (R jC).1.nv = 2 := by omega
          rcases h12 with h1 | h2
          · obtain ⟨_, _, _, _, _, q, hqp, hq5, _, hu0⟩ := hsndC.nv1 h1
            exact ⟨q, hqp, hq5, hu0⟩
          · obtain ⟨q, _, hqp, _, hq5, _, _, _, hu0, _⟩ := hsndC.nv2 h2
            exact ⟨q, hqp, hq5, hu0⟩
        obtain ⟨q3, hq3p, hq3_5, hu0C⟩ := hq3_ex
        have hwStepC_eq : wStep (r + 2) = (1 / 3 : ℝ) * (1 + 4 / (q3 : ℝ)) := by
          dsimp only [wStep]; rw [hyaC, hu0C]; unfold Poly2.evalR; norm_num; ring
        have hw3_eq : wProd (r + 3) = (119 / 225 : ℝ) * (1 + 4 / (q3 : ℝ)) * wProd r := by
          have hw_eq : wProd (r + 3) = wProd (r + 2) * wStep (r + 2) := by
            dsimp [wProd]; rw [Finset.prod_range_succ]; ring
          rw [hw_eq, hw2_eq, hwStepC_eq]; ring
        have hls_next' : isLS (nd (j0 + 1 + (r + 3))) = true := by
          rwa [show j0 + 1 + (r + 3) = jC + 1 by omega]
        by_cases hq3_eq : q3 = 5
        · have hw3_exact : wProd (r + 3) = (119 / 125 : ℝ) * wProd r := by
            rw [hw3_eq, hq3_eq]; norm_num
          refine ⟨by omega, hls_next', by rw [hw3_exact]; linarith only [hwle], ?_⟩
          rw [hw3_exact]
          rcases hwc with heq | heq | heq <;> rw [heq]
          · right; right; left; norm_num
          · right; right; right; norm_num
          · left; norm_num
        · have hq3_7 : 7 ≤ q3 := by
            by_contra hlt; push Not at hlt
            have : q3 = 6 := by omega
            subst this; exact absurd hq3p (by decide)
          have h4q3 : 4 / (q3 : ℝ) ≤ 4 / 7 := by
            have : (7 : ℝ) ≤ (q3 : ℝ) := by exact_mod_cast hq3_7
            gcongr
          have hw3_lt : wProd (r + 3) < 297 / 500 := by
            rw [hw3_eq]
            have hm := mul_le_mul
              (by linarith only [h4q3] : (119 / 225 : ℝ) * (1 + 4 / (q3 : ℝ)) ≤ (119 / 225 : ℝ) * (11 / 7))
              hwle hwProd_nn (by norm_num)
            linarith only [hm]
          exact ⟨by omega, hls_next', by linarith only [hw3_lt], Or.inl hw3_lt⟩
  · left; left
    have h7 : 7 ≤ q₁ ∨ 7 ≤ q2 := by
      by_contra h; push Not at h
      have h1 : q₁ = 5 ∨ q₁ = 6 := by omega
      have h2 : q2 = 5 ∨ q2 = 6 := by omega
      rcases h1 with rfl | rfl
      · rcases h2 with rfl | rfl
        · exact hq55 ⟨rfl, rfl⟩
        · exact absurd hq2p (by decide)
      · exact absurd hq1p (by decide)
    have hwStep_le35 : wStep (r + 1) ≤ 3 / 5 := by
      rw [hwStepB_eq]
      have hq1r : (5 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq1_5
      have hq2r : (5 : ℝ) ≤ (q2 : ℝ) := by exact_mod_cast hq2_5
      rcases h7 with h71 | h72
      · have hq1_7 : (7 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast h71
        have a1 : 1 / (q₁ : ℝ) ≤ 1 / 7 := by gcongr
        have a2 : 2 / (q2 : ℝ) ≤ 2 / 5 := by gcongr
        have a3 : 2 / ((q₁ : ℝ) * (q2 : ℝ)) ≤ 2 / 35 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have := mul_le_mul hq1_7 hq2r (by norm_num) (by linarith only [hq1_7])
          linarith only [this]
        linarith only [a1, a2, a3]
      · have hq2_7 : (7 : ℝ) ≤ (q2 : ℝ) := by exact_mod_cast h72
        have a1 : 1 / (q₁ : ℝ) ≤ 1 / 5 := by gcongr
        have a2 : 2 / (q2 : ℝ) ≤ 2 / 7 := by gcongr
        have a3 : 2 / ((q₁ : ℝ) * (q2 : ℝ)) ≤ 2 / 35 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have := mul_le_mul hq1r hq2_7 (by norm_num) (by linarith only [hq1r])
          linarith only [this]
        linarith only [a1, a2, a3]
    have hw2_lt : wProd (r + 2) * mAnyR (nd (jB + 1)) < 198 / 100 := by
      have hw_eq : wProd (r + 2) = wProd (r + 1) * wStep (r + 1) := by
        dsimp [wProd]; rw [Finset.prod_range_succ]; ring
      rw [hw_eq, hw1_eq, hmAny_m2]
      have hm := mul_le_mul (by linarith only [hwle] : (7 / 3 : ℝ) * wProd r ≤ 14 / 9)
        hwStep_le35 hwStepB_nn (by norm_num)
      linarith only [hm]
    have hM2 : Mg ≤ wProd (r + 2) * mAnyR (nd (jB + 1)) := by
      rw [show jB + 1 = j0 + 1 + (r + 2) by omega]; exact hM_from (r + 2) (by omega)
    exact lt_of_le_of_lt hM2 hw2_lt
private lemma regP2Lp {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (hK0 : 5 ≤ K0) (hN1 : orb.N₀ ≤ N₁)
    (hno : NoU0Sm a b K0 N₁)
    {ε : ℝ} (hε_pos : 0 < ε) (hε1000 : ε ≤ 1 / 1000)
    (hmax5 : ∀ n ≥ N₁, 5 < max (term a b n) (term a b (n + 1)))
    {j0 j1 : ℕ} {sa0 sa1 sb1 : Poly2} (hj_lt : j0 < j1)
    (hp2_1 : (epR orb hK0 hN1 hno ε j1).1.p2Data = some (sa1, sb1))
    (hmid_norm : ∀ j, j0 + 1 ≤ j → j < j1 →
      (term a b (N₁ + epIdx orb hK0 hN1 hno j + 1) : ℝ) ≤ ε * (term a b (N₁ + epIdx orb hK0 hN1 hno j) : ℝ))
    (hmid_dpos : ∀ j, j0 + 1 ≤ j → j < j1 → 1 ≤ nxtIb orb hK0 hN1 hno (epIdx orb hK0 hN1 hno j))
    (hmid_np2 : ∀ j, j0 + 1 ≤ j → j < j1 →
      (epR orb hK0 hN1 hno ε j).1.p2Data = none)
    (hstep_props : ∀ r < j1 - (j0 + 1),
      let j := j0 + 1 + r
      let R := epR orb hK0 hN1 hno ε j
      epNd orb hK0 hN1 hno ε (j + 1) =
        nxtT R.1 (orbA a b K0 N₁ (epIdx orb hK0 hN1 hno j + nxtIb orb hK0 hN1 hno (epIdx orb hK0 hN1 hno j) + 1)) ∧
      orbA a b K0 N₁ (epIdx orb hK0 hN1 hno j + nxtIb orb hK0 hN1 hno (epIdx orb hK0 hN1 hno j) + 1) ∈ ibEdges R.1.cur ∧
      R.1.ya.evalR R.2.1 R.2.2 * mAnyR (epNd orb hK0 hN1 hno ε (j + 1)) ≤ mAnyR (epNd orb hK0 hN1 hno ε j))
    (hM_le_prod :
      let R := fun j => epR orb hK0 hN1 hno ε j;
      let wP := p2Alpha sa0 (R j0).1.ya (R j0).2.1 *
        (∏ i ∈ Finset.range (j1 - (j0 + 1)), (R (j0 + 1 + i)).1.ya.evalR (R (j0 + 1 + i)).2.1 (R (j0 + 1 + i)).2.2);
      wP * sa1.evalR (R j1).2.1 (R j1).2.2 ≤ wP * mAnyR (epNd orb hK0 hN1 hno ε j1))
    (hloop0 : isLS (epNd orb hK0 hN1 hno ε (j0 + 1)) = true)
    (halph23 : p2Alpha sa0 (epR orb hK0 hN1 hno ε j0).1.ya
      (epR orb hK0 hN1 hno ε j0).2.1 = 2 / 3) :
    let R := fun j => epR orb hK0 hN1 hno ε j
    let Mg := (p2Alpha sa0 (R j0).1.ya (R j0).2.1 *
      (∏ i ∈ Finset.range (j1 - (j0 + 1)), (R (j0 + 1 + i)).1.ya.evalR (R (j0 + 1 + i)).2.1 (R (j0 + 1 + i)).2.2)) *
      sa1.evalR (R j1).2.1 (R j1).2.2
    Mg < 198 / 100 ∨ (201 / 100 ≤ Mg ∧ Mg ≤ 399 / 100) := by
  set ep := epIdx orb hK0 hN1 hno
  set nd := epNd orb hK0 hN1 hno ε
  set D : ℕ → ℕ := fun j => nxtIb orb hK0 hN1 hno (ep j)
  set R : ℕ → SymSt × ℝ × ℝ := fun j => exSym a b K0 N₁ (nd j) (ep j) (D j)
  set t := j1 - (j0 + 1)
  let wStep : ℕ → ℝ := fun k => (R (j0 + 1 + k)).1.ya.evalR (R (j0 + 1 + k)).2.1 (R (j0 + 1 + k)).2.2
  let wProd : ℕ → ℝ := fun k => p2Alpha sa0 (R j0).1.ya (R j0).2.1 * (∏ i ∈ Finset.range k, wStep i)
  let Mg : ℝ := wProd t * sa1.evalR (R j1).2.1 (R j1).2.2
  change Mg < 198 / 100 ∨ (201 / 100 ≤ Mg ∧ Mg ≤ 399 / 100)
  have hw0 : wProd 0 = 2 / 3 := by
    dsimp [wProd, R, nd, ep, D]; rw [mul_one]; exact halph23
  have hwStep_nn : ∀ k < t, 0 ≤ wStep k := fun k hk => by
    have hspec := epNdSp orb hK0 hN1 hno hε_pos hε1000 hmax5 (j0 + 1 + k)
    have hsp := epSp orb hK0 hN1 hno (j0 + 1 + k)
    have hsnd := exSnd orb hK0 hN1 hno hε_pos hε1000 hspec.1 hspec.2.1
      hspec.2.2 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2
    exact (R (j0 + 1 + k)).1.ya.evalR_nonneg hsnd.u0_nonneg hsnd.u1_nonneg
  have hwProd_nn : ∀ k ≤ t, 0 ≤ wProd k := fun k hk =>
    mul_nonneg (by rw [halph23]; norm_num)
      (Finset.prod_nonneg fun i hi => hwStep_nn i (by rw [Finset.mem_range] at hi; omega))
  have hM_from : ∀ r' ≤ t, Mg ≤ wProd r' * mAnyR (nd (j0 + 1 + r')) := by
    intro r' hr'
    have hle_ind : ∀ k, r' + k ≤ t → wProd (r' + k) * mAnyR (nd (j0 + 1 + (r' + k))) ≤
        wProd r' * mAnyR (nd (j0 + 1 + r')) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ihk =>
        have hprev := ihk (by omega)
        have hst := (hstep_props (r' + k) (by omega)).2.2
        have hw_eq : wProd (r' + (k + 1)) = wProd (r' + k) * wStep (r' + k) := by
          dsimp [wProd]; rw [show r' + (k + 1) = (r' + k) + 1 by omega, Finset.prod_range_succ]; ring
        rw [hw_eq, show j0 + 1 + (r' + (k + 1)) = j0 + 1 + (r' + k) + 1 by omega, mul_assoc]
        exact le_trans (mul_le_mul_of_nonneg_left hst (hwProd_nn (r' + k) (by omega))) hprev
    have htot := hle_ind (t - r') (by omega)
    rw [Nat.add_sub_cancel' hr', show j0 + 1 + t = j1 by omega] at htot
    exact le_trans hM_le_prod htot
  have hspec1 := epNdSp orb hK0 hN1 hno hε_pos hε1000 hmax5 j1
  have hsp1 := epSp orb hK0 hN1 hno j1
  have hsnd1 := exSnd orb hK0 hN1 hno hε_pos hε1000 hspec1.1 hspec1.2.1
    hspec1.2.2 hsp1.2.2.2.2.1 hsp1.2.2.2.2.2.2
  have hns1 := chkNdSp (chkTrNd hsnd1.tree_ok)
  have hp2s1 := hns1.p2 sa1 sb1 hp2_1
  suffices hloop_step : ∀ rem r, t - r = rem → r ≤ t →
      isLS (nd (j0 + 1 + r)) = true →
      wProd r ≤ 2 / 3 →
      (wProd r < 297 / 500 ∨ wProd r = 2 / 3 ∨ wProd r = 238 / 375 ∨ wProd r = 28322 / 46875) →
      Mg < 198 / 100 ∨ (201 / 100 ≤ Mg ∧ Mg ≤ 399 / 100) from
    hloop_step t 0 (Nat.sub_zero t) (Nat.zero_le t) (by simpa using hloop0)
      (by rw [hw0]) (Or.inr (Or.inl hw0))
  intro rem
  induction rem using Nat.strong_induction_on with
  | h rem ih =>
    intro r hrem hr hls hwle hwcases
    have hmAny_ls : mAnyR (nd (j0 + 1 + r)) = 10 / 3 := by
      unfold isLS at hls; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hls
      rcases hls with ⟨⟨hsb, htg⟩, ⟨hi, hj⟩ | ⟨hi, hj⟩⟩ <;>
        (unfold mAnyR mAnyNum mAnyRow; rw [hi, hj, hsb]; norm_num)
    rcases hwcases with hwlt | hwc
    · left; have h1 := hM_from r hr; rw [hmAny_ls] at h1; linarith only [h1, hwlt]
    by_cases hrt : r = t
    · left
      have hls1 : isLS (nd j1) = true := by rwa [show j1 = j0 + 1 + r by omega]
      have hb4 := hp2s1.b4_ls hls1
      have hcap := sa1.evalR_le_cap hns1.q0_pos (by decide : 0 < 1) hsnd1.u0_nonneg hsnd1.u0_le (le_refl 0) (by norm_num)
      simp only [Nat.cast_one] at hcap
      rw [← Poly2.evalR_eq_of_noU1 hp2s1.sa_noU1 (R j1).2.1 (R j1).2.2 0] at hcap
      have hb4r : 2 * (sa1.evalCapNum (R j1).1.q0 1 : ℝ) * 100 < 198 * 3 * (18 * ((R j1).1.q0 : ℝ) * 1) := by
        have : ((2 * sa1.evalCapNum (R j1).1.q0 1 * 100 : ℕ) : ℝ) < ((198 * 3 * 18 * (R j1).1.q0 : ℕ) : ℝ) := by
          exact_mod_cast hb4
        push_cast at this; linarith only [this]
      have hsa_lt : (2 / 3 : ℝ) * sa1.evalR (R j1).2.1 (R j1).2.2 < 198 / 100 := by
        have hq0p := hns1.q0_pos
        have h1 : (2 / 3 : ℝ) * ((sa1.evalCapNum (R j1).1.q0 1 : ℝ) / (18 * ((R j1).1.q0 : ℝ) * 1)) < 198 / 100 := by
          rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]; linarith only [hb4r]
        have h2 := mul_le_mul_of_nonneg_left hcap (by norm_num : (0 : ℝ) ≤ 2 / 3)
        linarith only [h1, h2]
      dsimp only [Mg]; rw [← hrt]
      have hm := mul_le_mul_of_nonneg_right hwle (sa1.evalR_nonneg hsnd1.u0_nonneg hsnd1.u1_nonneg)
      linarith only [hm, hsa_lt]
    · have hr_lt : r < t := by omega
      set jA := j0 + 1 + r
      have hprA := hstep_props r hr_lt
      have hspecA := epNdSp orb hK0 hN1 hno hε_pos hε1000 hmax5 jA
      have hspA := epSp orb hK0 hN1 hno jA
      have hsndA := exSnd orb hK0 hN1 hno hε_pos hε1000 hspecA.1 hspecA.2.1
        hspecA.2.2 hspA.2.2.2.2.1 hspA.2.2.2.2.2.2
      have heffA := efCpSnd orb hK0 hN1 hno hε_pos hε1000 hspecA.1 hspecA.2.1
        (hmid_norm jA (by omega) (by omega)) hspecA.2.2 hspA.2.2.2.2.1 hspA.2.2.2.2.2.2
      have hnsA := chkNdSp (chkTrNd hsndA.tree_ok)
      have hpneA : (R jA).1.path.isEmpty = false :=
        neNilLen hsndA.path_len (hmid_dpos jA (by omega) (by omega))
      have hchkA := hnsA.nonP2 (hmid_np2 jA (by omega) (by omega)) hpneA
      have hspA_chk := hchkA.edge _ hprA.2.1
      rw [← hprA.1] at hspA_chk
      rcases hspA_chk.2.2.2.1 hls with hltA | ⟨hmid1, hyaA⟩
      · left
        set eq0 := (effCaps (nd jA) (R jA).1).1
        set eq1 := (effCaps (nd jA) (R jA).1).2
        have hya_c : wStep r ≤ ((R jA).1.ya.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) :=
          (R jA).1.ya.evalR_le_cap heffA.1 heffA.2.1 hsndA.u0_nonneg heffA.2.2.1 hsndA.u1_nonneg heffA.2.2.2
        have hden : (0 : ℝ) < 18 * (eq0 : ℝ) * (eq1 : ℝ) := by have := heffA.1; have := heffA.2.1; positivity
        have hrA : 2 * ((R jA).1.ya.evalCapNum eq0 eq1 : ℝ) * (mAnyNum (nd (jA + 1)) : ℝ) * 100 <
            198 * 3 * 315 * (18 * (eq0 : ℝ) * (eq1 : ℝ)) := by
          have : ((2 * (R jA).1.ya.evalCapNum eq0 eq1 * mAnyNum (nd (jA + 1)) * 100 : ℕ) : ℝ) <
              ((198 * 3 * 315 * 18 * eq0 * eq1 : ℕ) : ℝ) := by exact_mod_cast hltA
          push_cast at this; linarith only [this]
        have hw1 : wProd (r + 1) * mAnyR (nd (jA + 1)) < 198 / 100 := by
          have hw_eq : wProd (r + 1) = wProd r * wStep r := by
            dsimp [wProd]; rw [Finset.prod_range_succ]; ring
          rw [hw_eq]
          have h1 : (2 / 3 : ℝ) * (wStep r * mAnyR (nd (jA + 1))) < 198 / 100 := by
            have h2 : wStep r * mAnyR (nd (jA + 1)) ≤
                ((R jA).1.ya.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) * ((mAnyNum (nd (jA + 1)) : ℝ) / 315) :=
              mul_le_mul_of_nonneg_right hya_c (by unfold mAnyR; positivity)
            have h3 : (2 / 3 : ℝ) * (((R jA).1.ya.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) *
                ((mAnyNum (nd (jA + 1)) : ℝ) / 315)) < 198 / 100 := by
              rw [div_mul_div_comm, div_mul_div_comm, div_lt_iff₀ (by positivity)]; linarith only [hrA]
            have h4 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2 / 3)
            linarith only [h3, h4]
          have hnn : 0 ≤ wStep r * mAnyR (nd (jA + 1)) := mul_nonneg (hwStep_nn r hr_lt) (by unfold mAnyR; positivity)
          have h5 := mul_le_mul_of_nonneg_right hwle hnn
          linarith only [h1, h5]
        have hM1 : Mg ≤ wProd (r + 1) * mAnyR (nd (jA + 1)) := by
          rw [show jA + 1 = j0 + 1 + (r + 1) by omega]; exact hM_from (r + 1) (by omega)
        exact lt_of_le_of_lt hM1 hw1
      · have hwStepA : wStep r = 7 / 3 := by
          dsimp only [wStep]; rw [hyaA]; unfold Poly2.evalR; norm_num
        have hw1_eq : wProd (r + 1) = (7 / 3 : ℝ) * wProd r := by
          dsimp [wProd]; rw [Finset.prod_range_succ, hwStepA]; ring
        by_cases hr1t : r + 1 = t
        · have hm1_j1 : isLM1 (nd j1) = true := by rwa [show j1 = jA + 1 by omega]
          rcases hp2s1.b4_m1 hm1_j1 with hltB | hsa24
          · left
            have hcap := sa1.evalR_le_cap hns1.q0_pos (by decide : 0 < 1) hsnd1.u0_nonneg hsnd1.u0_le (le_refl 0) (by norm_num)
            simp only [Nat.cast_one] at hcap
            rw [← Poly2.evalR_eq_of_noU1 hp2s1.sa_noU1 (R j1).2.1 (R j1).2.2 0] at hcap
            have hb4r : 14 * (sa1.evalCapNum (R j1).1.q0 1 : ℝ) * 100 < 198 * 9 * (18 * ((R j1).1.q0 : ℝ) * 1) := by
              have : ((14 * sa1.evalCapNum (R j1).1.q0 1 * 100 : ℕ) : ℝ) < ((198 * 9 * 18 * (R j1).1.q0 : ℕ) : ℝ) := by
                exact_mod_cast hltB
              push_cast at this; linarith only [this]
            have hsa_lt : (14 / 9 : ℝ) * sa1.evalR (R j1).2.1 (R j1).2.2 < 198 / 100 := by
              have hq0p := hns1.q0_pos
              have h1 : (14 / 9 : ℝ) * ((sa1.evalCapNum (R j1).1.q0 1 : ℝ) / (18 * ((R j1).1.q0 : ℝ) * 1)) < 198 / 100 := by
                rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]; linarith only [hb4r]
              have h2 := mul_le_mul_of_nonneg_left hcap (by norm_num : (0 : ℝ) ≤ 14 / 9)
              linarith only [h1, h2]
            dsimp only [Mg]; rw [← hr1t, hw1_eq]
            have hm := mul_le_mul_of_nonneg_right (by linarith only [hwle] : (7 / 3 : ℝ) * wProd r ≤ 14 / 9)
              (sa1.evalR_nonneg hsnd1.u0_nonneg hsnd1.u1_nonneg)
            linarith only [hm, hsa_lt]
          · have hMeq : Mg = (28 / 9 : ℝ) * wProd r := by
              dsimp only [Mg]; rw [← hr1t, hw1_eq, hsa24]; unfold Poly2.evalR; norm_num; ring
            rw [hMeq]
            rcases hwc with heq | heq | heq <;> rw [heq]
            · right; norm_num
            · left; norm_num
            · left; norm_num
        · have hr1_lt : r + 1 < t := by omega
          set jB := j0 + 1 + (r + 1)
          have hprB := hstep_props (r + 1) hr1_lt
          have hspecB := epNdSp orb hK0 hN1 hno hε_pos hε1000 hmax5 jB
          have hspB := epSp orb hK0 hN1 hno jB
          have hsndB := exSnd orb hK0 hN1 hno hε_pos hε1000 hspecB.1 hspecB.2.1
            hspecB.2.2 hspB.2.2.2.2.1 hspB.2.2.2.2.2.2
          have heffB := efCpSnd orb hK0 hN1 hno hε_pos hε1000 hspecB.1 hspecB.2.1
            (hmid_norm jB (by omega) (by omega)) hspecB.2.2 hspB.2.2.2.2.1 hspB.2.2.2.2.2.2
          have hnsB := chkNdSp (chkTrNd hsndB.tree_ok)
          have hpneB : (R jB).1.path.isEmpty = false :=
            neNilLen hsndB.path_len (hmid_dpos jB (by omega) (by omega))
          have hchkB := hnsB.nonP2 (hmid_np2 jB (by omega) (by omega)) hpneB
          have hspB_chk := hchkB.edge _ hprB.2.1
          rw [← hprB.1] at hspB_chk
          have hmid1' : isLM1 (nd jB) = true := by rwa [show jB = jA + 1 by omega]
          rcases hspB_chk.2.2.2.2.1 hmid1' with hltB | ⟨hm2p3o, hyaB, heq0_7⟩ | ⟨hm2pr, hyaB, _heq0_5, _heq1_5⟩
          · left
            set eq0 := (effCaps (nd jB) (R jB).1).1
            set eq1 := (effCaps (nd jB) (R jB).1).2
            have hya_c : wStep (r + 1) ≤ ((R jB).1.ya.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) :=
              (R jB).1.ya.evalR_le_cap heffB.1 heffB.2.1 hsndB.u0_nonneg heffB.2.2.1 hsndB.u1_nonneg heffB.2.2.2
            have hden : (0 : ℝ) < 18 * (eq0 : ℝ) * (eq1 : ℝ) := by have := heffB.1; have := heffB.2.1; positivity
            have hrB : 14 * ((R jB).1.ya.evalCapNum eq0 eq1 : ℝ) * (mAnyNum (nd (jB + 1)) : ℝ) * 100 <
                198 * 9 * 315 * (18 * (eq0 : ℝ) * (eq1 : ℝ)) := by
              have : ((14 * (R jB).1.ya.evalCapNum eq0 eq1 * mAnyNum (nd (jB + 1)) * 100 : ℕ) : ℝ) <
                  ((198 * 9 * 315 * 18 * eq0 * eq1 : ℕ) : ℝ) := by exact_mod_cast hltB
              push_cast at this; linarith only [this]
            have hw2 : wProd (r + 2) * mAnyR (nd (jB + 1)) < 198 / 100 := by
              have hw_eq : wProd (r + 2) = wProd (r + 1) * wStep (r + 1) := by
                dsimp [wProd]; rw [Finset.prod_range_succ]; ring
              rw [hw_eq, hw1_eq]
              have h1 : (14 / 9 : ℝ) * (wStep (r + 1) * mAnyR (nd (jB + 1))) < 198 / 100 := by
                have h2 : wStep (r + 1) * mAnyR (nd (jB + 1)) ≤
                    ((R jB).1.ya.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) * ((mAnyNum (nd (jB + 1)) : ℝ) / 315) :=
                  mul_le_mul_of_nonneg_right hya_c (by unfold mAnyR; positivity)
                have h3 : (14 / 9 : ℝ) * (((R jB).1.ya.evalCapNum eq0 eq1 : ℝ) / (18 * (eq0 : ℝ) * (eq1 : ℝ)) *
                    ((mAnyNum (nd (jB + 1)) : ℝ) / 315)) < 198 / 100 := by
                  rw [div_mul_div_comm, div_mul_div_comm, div_lt_iff₀ (by positivity)]; linarith only [hrB]
                have h4 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 14 / 9)
                linarith only [h3, h4]
              have hnn : 0 ≤ wStep (r + 1) * mAnyR (nd (jB + 1)) := mul_nonneg (hwStep_nn (r + 1) hr1_lt) (by unfold mAnyR; positivity)
              have h5 := mul_le_mul_of_nonneg_right (by linarith only [hwle] : (7 / 3 : ℝ) * wProd r ≤ 14 / 9) hnn
              linarith only [h1, h5]
            have hM2 : Mg ≤ wProd (r + 2) * mAnyR (nd (jB + 1)) := by
              rw [show jB + 1 = j0 + 1 + (r + 2) by omega]; exact hM_from (r + 2) (by omega)
            exact lt_of_le_of_lt hM2 hw2
          · exact regP2M2O orb hK0 hN1 hno hε_pos hε1000 hmax5 hr1_lt hp2_1
              hmid_norm hmid_dpos hmid_np2 (fun r' hr' => ⟨(hstep_props r' hr').1, (hstep_props r' hr').2.1⟩)
              hM_from (hwProd_nn r hr) hwle hwc hwStepA hm2p3o hyaB heq0_7
          · have hpr_res := regP2M2R orb hK0 hN1 hno hε_pos hε1000 hmax5 hr1_lt hp2_1
              hmid_norm hmid_dpos hmid_np2 (fun r' hr' => ⟨(hstep_props r' hr').1, (hstep_props r' hr').2.1⟩)
              hM_from (hwProd_nn r hr) hwle hwc hwStepA hm2pr hyaB
            rcases hpr_res with hdone | ⟨hr3_le, hls3, hw3_le, hw3_cases⟩
            · exact hdone
            · exact ih (t - (r + 3)) (by omega) (r + 3) rfl hr3_le hls3 hw3_le hw3_cases
theorem regP2Step {a b : ℕ} (orb : EscOrb a b) {K0 N₁ : ℕ}
    (hK0 : 5 ≤ K0) (hN1 : orb.N₀ ≤ N₁)
    (hno : NoU0Sm a b K0 N₁)
    {Δ₁ ε : ℝ}
    (hΔ1_pos : 0 < Δ₁)
    (hΔ1 : ∀ (pOut : Poly2 × Poly2) (_ : pOut ∈ p2Outs)
        (t : ℕ) (_ : t ≤ 800)
        (seq : Fin t → Poly2) (_ : ∀ i, seq i ∈ np2Yas)
        (pIn : Poly2) (_ : pIn ∈ p2Ins)
        (u0 : ℝ) (_ : u0 ∈ D_nat)
        (us : Fin t → ℝ × ℝ) (_ : ∀ i, (us i).1 ∈ D_nat ∧ (us i).2 ∈ D_nat)
        (u_end : ℝ) (_ : u_end ∈ D_nat)
        (ti : Fin 7),
        let M := p2Alpha pOut.1 pOut.2 u0 * (∏ i : Fin t, (seq i).evalR (us i).1 (us i).2) * pIn.evalR u_end 0
        M < dyadicTarget ti → M + Δ₁ ≤ dyadicTarget ti)
    (hε_pos : 0 < ε)
    (hε_1e6 : ε ≤ 1 / 1000000)
    (hε_Δ : 10 ^ 8 * ε ≤ min Δ₁ (1 / 100) / 2)
    (hK0_eps : (10 ^ 8 : ℝ) / ε ≤ (K0 : ℝ))
    (hmax5 : ∀ n ≥ N₁, 5 < max (term a b n) (term a b (n + 1)))
    {j0 j1 : ℕ} (hj_lt : j0 < j1)
    (hreg0 : isRegP2 orb hK0 hN1 hno ε j0)
    (hreg1 : isRegP2 orb hK0 hN1 hno ε j1)
    (hnreg_mid : ∀ j, j0 < j → j < j1 → ¬ isRegP2 orb hK0 hN1 hno ε j)
    {m₀ m₁ : ℕ} {sa0 sb0 sa1 sb1 : Poly2}
    (hp2_0 : (epR orb hK0 hN1 hno ε j0).1.p2Data = some (sa0, sb0))
    (hm0_eq : ((2 ^ m₀ : ℕ) : ℝ) =
      sa0.evalR (epR orb hK0 hN1 hno ε j0).2.1
        (epR orb hK0 hN1 hno ε j0).2.2 *
        (term a b (N₁ + epIdx orb hK0 hN1 hno j0) : ℝ) +
      sb0.evalR (epR orb hK0 hN1 hno ε j0).2.1
        (epR orb hK0 hN1 hno ε j0).2.2 *
        (term a b (N₁ + epIdx orb hK0 hN1 hno j0 + 1) : ℝ))
    (hp2_1 : (epR orb hK0 hN1 hno ε j1).1.p2Data = some (sa1, sb1))
    (hm1_eq : ((2 ^ m₁ : ℕ) : ℝ) =
      sa1.evalR (epR orb hK0 hN1 hno ε j1).2.1
        (epR orb hK0 hN1 hno ε j1).2.2 *
        (term a b (N₁ + epIdx orb hK0 hN1 hno j1) : ℝ) +
      sb1.evalR (epR orb hK0 hN1 hno ε j1).2.1
        (epR orb hK0 hN1 hno ε j1).2.2 *
        (term a b (N₁ + epIdx orb hK0 hN1 hno j1 + 1) : ℝ)) :
    (if isS12 (epNd orb hK0 hN1 hno ε j1) then (4 : ℝ) else 1) * ((2 ^ m₁ : ℕ) : ℝ) ≤
      (if isS12 (epNd orb hK0 hN1 hno ε j0) then (4 : ℝ) else 1) * ((2 ^ m₀ : ℕ) : ℝ) := by
  have hε1000 : ε ≤ 1 / 1000 := le_trans hε_1e6 (by norm_num)
  have hε_1_200 : 10 ^ 8 * ε ≤ 1 / 200 := le_trans hε_Δ (by linarith only [min_le_right Δ₁ (1 / 100 : ℝ)])
  have htr := orbit_track orb hK0 hN1 hno
  set ep := epIdx orb hK0 hN1 hno
  set nd := epNd orb hK0 hN1 hno ε
  set Y : ℕ → ℕ := fun j => term a b (N₁ + ep j)
  set Z : ℕ → ℕ := fun j => term a b (N₁ + ep j + 1)
  set L : ℕ → ℝ := fun j => lyapFun ε (nd j) (Y j) (Z j)
  set D : ℕ → ℕ := fun j => nxtIb orb hK0 hN1 hno (ep j)
  set R : ℕ → SymSt × ℝ × ℝ := fun j => exSym a b K0 N₁ (nd j) (ep j) (D j)
  have h2m0_pos : (0 : ℝ) < ((2 ^ m₀ : ℕ) : ℝ) := by positivity
  have hL_pow : ∀ a_idx b_idx, j0 < a_idx → a_idx ≤ b_idx → b_idx ≤ j1 →
      L b_idx ≤ (99 / 100 : ℝ) ^ (b_idx - a_idx) * L a_idx := by
    intro a_idx b_idx ha hab hb
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    rw [Nat.add_sub_cancel_left]
    induction k with
    | zero => simp
    | succ k ih =>
      have hih := ih (by omega)
      have hc := lyapCtr orb hK0 hN1 hno hε_pos hε1000 hK0_eps hmax5 (a_idx + k)
        (hnreg_mid (a_idx + k) (by omega) (by omega))
      have : a_idx + (k + 1) = (a_idx + k) + 1 := rfl
      rw [this, pow_succ']
      calc L ((a_idx + k) + 1) ≤ (99 / 100 : ℝ) * L (a_idx + k) := hc
        _ ≤ (99 / 100 : ℝ) * ((99 / 100 : ℝ) ^ k * L a_idx) := mul_le_mul_of_nonneg_left hih (by positivity)
        _ = (99 / 100 : ℝ) * (99 / 100 : ℝ) ^ k * L a_idx := by ring
  have hL_mono : ∀ a_idx b_idx, j0 < a_idx → a_idx ≤ b_idx → b_idx ≤ j1 → L b_idx ≤ L a_idx := fun a_idx b_idx ha hab hb => by
    have h := hL_pow a_idx b_idx ha hab hb
    have hpow : (99 / 100 : ℝ) ^ (b_idx - a_idx) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hL_nn : 0 ≤ L a_idx := le_trans (by positivity) (tenMaxLy (by linarith only [hε1000]) _ _ _)
    have hm := mul_le_mul_of_nonneg_right hpow hL_nn
    linarith only [h, hm]
  have hspec0 := epNdSp orb hK0 hN1 hno hε_pos hε1000 hmax5 j0
  have hsp0 := epSp orb hK0 hN1 hno j0
  have hsnd0 := exSnd orb hK0 hN1 hno hε_pos hε1000 hspec0.1 hspec0.2.1
    hspec0.2.2 hsp0.2.2.2.2.1 hsp0.2.2.2.2.2.2
  have hnode0 := chkTrNd hsnd0.tree_ok
  have hns0 := chkNdSp hnode0
  have hnt0 := ep_next_terms orb hK0 hN1 hno j0
  have hY0_next_eq : (Y (j0 + 1) : ℝ) = (R j0).1.ya.evalR (R j0).2.1 (R j0).2.2 * (Y j0 : ℝ) +
      (R j0).1.yb.evalR (R j0).2.1 (R j0).2.2 * (Z j0 : ℝ) := by
    dsimp only [Y]; rw [hnt0.1]; exact hsnd0.y_eq
  have hdec0 := p2_node_decomp hnode0 hp2_0 hsnd0.u0_nonneg hsnd0.u0_le hY0_next_eq hm0_eq
  have hY0_bd : (Y j0 : ℝ) ≤ 1000000 * ((2 ^ m₀ : ℕ) : ℝ) := by
    obtain ⟨_, _, sa', sb', hp2', hle'⟩ := hreg0
    have heq : sa' = sa0 ∧ sb' = sb0 := Prod.mk.inj (Option.some.inj (hp2'.symm.trans hp2_0))
    rw [heq.1, heq.2] at hle'
    linarith only [hle', hm0_eq]
  have hZ0_bd : (Z j0 : ℝ) ≤ 1000000 * ε * ((2 ^ m₀ : ℕ) : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hY0_bd hε_pos.le
    linarith only [hreg0.1, h1]
  have hY_j0_1_bd : (Y (j0 + 1) : ℝ) ≤ 3 * ((2 ^ m₀ : ℕ) : ℝ) := by
    have hb := (abs_le.1 hdec0.2.2.2.1).2
    have hZ0_le : (Z j0 : ℝ) ≤ (1 / 3 : ℝ) * ((2 ^ m₀ : ℕ) : ℝ) := by
      have h1 : 1000000 * ε ≤ 1 / 3 := by linarith only [hε_1_200]
      have h2 := mul_le_mul_of_nonneg_right h1 h2m0_pos.le
      linarith only [hZ0_bd, h2]
    have h1 := mul_le_mul_of_nonneg_right hdec0.2.2.1 h2m0_pos.le
    have h2 : p2Beta sa0 sb0 (R j0).1.ya (R j0).1.yb (R j0).2.1 * (Z j0 : ℝ) ≤ 3 * ((1 / 3 : ℝ) * ((2 ^ m₀ : ℕ) : ℝ)) := by
      have h2a := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) (Z j0))
      linarith only [h2a, hZ0_le]
    linarith only [hdec0.1, h1, h2]
  have hL_j0_1_bd : L (j0 + 1) ≤ 210 * ((2 ^ m₀ : ℕ) : ℝ) := by
    have hn1 : (Z (j0 + 1) : ℝ) ≤ ε * (Y (j0 + 1) : ℝ) := by
      dsimp only [Y, Z]; rw [hnt0.1, hnt0.2]; exact hreg0.2.1
    dsimp only [L]; unfold lyapFun; rw [if_pos hn1]
    have hV : (lyapV (nd (j0 + 1)) : ℝ) ≤ 70 := by exact_mod_cast (lyapV_bounds _).2
    have hm := mul_le_mul hV hY_j0_1_bd (Nat.cast_nonneg _) (by norm_num)
    linarith only [hm]
  have hspec1 := epNdSp orb hK0 hN1 hno hε_pos hε1000 hmax5 j1
  have hsp1 := epSp orb hK0 hN1 hno j1
  have hsnd1 := exSnd orb hK0 hN1 hno hε_pos hε1000 hspec1.1 hspec1.2.1
    hspec1.2.2 hsp1.2.2.2.2.1 hsp1.2.2.2.2.2.2
  have hnode1 := chkTrNd hsnd1.tree_ok
  have hns1 := chkNdSp hnode1
  have hp2s1 := hns1.p2 sa1 sb1 hp2_1
  have hsa1_le4 : sa1.evalR (R j1).2.1 (R j1).2.2 ≤ 4 := by
    rw [Poly2.evalR_eq_of_noU1 hp2s1.sa_noU1 _ _ 0]
    have hc := sa1.evalR_le_cap hns1.q0_pos (by decide : 0 < 1) hsnd1.u0_nonneg hsnd1.u0_le (le_refl 0) (by norm_num)
    simp only [Nat.cast_one] at hc
    have hr : (sa1.evalCapNum (R j1).1.q0 1 : ℝ) ≤ 4 * (18 * ((R j1).1.q0 : ℝ) * 1) := by
      have : ((sa1.evalCapNum (R j1).1.q0 1 : ℕ) : ℝ) ≤ ((4 * 18 * (R j1).1.q0 : ℕ) : ℝ) := by exact_mod_cast hp2s1.sa_le4
      push_cast at this; linarith only [this]
    have hden : (0 : ℝ) < 18 * ((R j1).1.q0 : ℝ) * 1 := by have := hns1.q0_pos; positivity
    exact le_trans hc (by rw [div_le_iff₀ hden]; linarith only [hr])
  have hsb1_ge1 : 1 ≤ sb1.evalR (R j1).2.1 (R j1).2.2 := by
    have h18 : (18 : ℝ) ≤ (sb1.c0 : ℝ) := by exact_mod_cast hp2s1.sb_ge1
    unfold Poly2.evalR
    have hnn1 : 0 ≤ (sb1.c1 : ℝ) * (R j1).2.1 := mul_nonneg (Nat.cast_nonneg _) hsnd1.u0_nonneg
    have hnn2 : 0 ≤ (sb1.c2 : ℝ) * (R j1).2.2 := mul_nonneg (Nat.cast_nonneg _) hsnd1.u1_nonneg
    have hnn3 : 0 ≤ (sb1.c12 : ℝ) * (R j1).2.1 * (R j1).2.2 := by
      have := hsnd1.u0_nonneg; have := hsnd1.u1_nonneg; positivity
    linarith only [h18, hnn1, hnn2, hnn3]
  have hsb1_le7 : sb1.evalR (R j1).2.1 (R j1).2.2 ≤ 7 := by
    rw [Poly2.evalR_eq_of_noU1 hp2s1.sb_noU1 _ _ 0]
    have hc := sb1.evalR_le_cap hns1.q0_pos (by decide : 0 < 1) hsnd1.u0_nonneg hsnd1.u0_le (le_refl 0) (by norm_num)
    simp only [Nat.cast_one] at hc
    have hr : (sb1.evalCapNum (R j1).1.q0 1 : ℝ) ≤ 7 * (18 * ((R j1).1.q0 : ℝ) * 1) := by
      have : ((sb1.evalCapNum (R j1).1.q0 1 : ℕ) : ℝ) ≤ ((7 * 18 * (R j1).1.q0 : ℕ) : ℝ) := by exact_mod_cast hp2s1.sb_le7
      push_cast at this; linarith only [this]
    have hden : (0 : ℝ) < 18 * ((R j1).1.q0 : ℝ) * 1 := by have := hns1.q0_pos; positivity
    exact le_trans hc (by rw [div_le_iff₀ hden]; linarith only [hr])
  have h2m1_le_halfL : ((2 ^ m₁ : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * L j1 := by
    have hZ1 : (Z j1 : ℝ) ≤ ε * (Y j1 : ℝ) := hreg1.1
    have hZ1_le : (Z j1 : ℝ) ≤ (1 / 1000 : ℝ) * (Y j1 : ℝ) :=
      le_trans hZ1 (mul_le_mul_of_nonneg_right hε1000 (Nat.cast_nonneg _))
    have h2le : ((2 ^ m₁ : ℕ) : ℝ) ≤ 5 * (Y j1 : ℝ) := by
      rw [hm1_eq]
      have h1 := mul_le_mul_of_nonneg_right hsa1_le4 (Nat.cast_nonneg (α := ℝ) (Y j1))
      have h2 := mul_le_mul_of_nonneg_right hsb1_le7 (Nat.cast_nonneg (α := ℝ) (Z j1))
      linarith only [h1, h2, hZ1_le]
    have h10 := tenMaxLy (by linarith only [hε1000] : ε ≤ 1) (nd j1) (Y j1) (Z j1)
    have hY_le : (Y j1 : ℝ) ≤ max (Y j1 : ℝ) (Z j1 : ℝ) := le_max_left _ _
    dsimp only [L]; linarith only [h2le, h10, hY_le]
  have hfinish_collapse : ((2 ^ m₁ : ℕ) : ℝ) ≤ (1 / 16 : ℝ) * ((2 ^ m₀ : ℕ) : ℝ) →
      (if isS12 (nd j1) then (4 : ℝ) else 1) * ((2 ^ m₁ : ℕ) : ℝ) ≤
      (if isS12 (nd j0) then (4 : ℝ) else 1) * ((2 ^ m₀ : ℕ) : ℝ) := fun h16 => by
    split_ifs <;> linarith only [h16, h2m0_pos]
  have hY_mid_bd : ∀ j, j0 < j → j ≤ j1 → (Y j : ℝ) ≤ 21 * ((2 ^ m₀ : ℕ) : ℝ) := fun j hj1 hj2 => by
    have h10 := tenMaxLy (by linarith only [hε1000] : ε ≤ 1) (nd j) (Y j) (Z j)
    have hm := hL_mono (j0 + 1) j (by omega) (by omega) hj2
    have hYl : (Y j : ℝ) ≤ max (Y j : ℝ) (Z j : ℝ) := le_max_left _ _
    dsimp only [L] at hm; linarith only [h10, hm, hYl, hL_j0_1_bd]
  set t := j1 - (j0 + 1)
  by_cases hcase0 : 800 ≤ t ∨
      (∃ j, j0 + 1 ≤ j ∧ j < j1 ∧
        (ε * (Y j : ℝ) < (Z j : ℝ) ∨ D j = 0 ∨ (R j).1.p2Data.isSome = true))
  · exact hfinish_collapse (regP2C0 orb hK0 hN1 hno hε_pos hε_1e6 hK0_eps hmax5
      hj_lt hreg0 hreg1 hnreg_mid hL_pow hL_mono hL_j0_1_bd h2m1_le_halfL hY_mid_bd hcase0)
  push Not at hcase0
  rcases hcase0 with ⟨ht_lt, hmid_ok⟩
  have hmid_norm : ∀ j, j0 + 1 ≤ j → j < j1 → (Z j : ℝ) ≤ ε * (Y j : ℝ) := fun j h1 h2 => (hmid_ok j h1 h2).1
  have hmid_dpos : ∀ j, j0 + 1 ≤ j → j < j1 → 1 ≤ D j := fun j h1 h2 => by have := (hmid_ok j h1 h2).2.1; omega
  have hmid_np2 : ∀ j, j0 + 1 ≤ j → j < j1 → (R j).1.p2Data = none := fun j h1 h2 => by
    have := (hmid_ok j h1 h2).2.2; cases h : (R j).1.p2Data <;> simp_all
  have hstep_props : ∀ r < t,
      let j := j0 + 1 + r
      nd (j + 1) = nxtT (R j).1 (orbA a b K0 N₁ (ep j + D j + 1)) ∧
      orbA a b K0 N₁ (ep j + D j + 1) ∈ ibEdges (R j).1.cur ∧
      (lyapV (nd (j + 1)) : ℝ) * (R j).1.ya.evalR (R j).2.1 (R j).2.2 ≤ (lyapV (nd j) : ℝ) ∧
      (R j).1.yb.evalR (R j).2.1 (R j).2.2 ≤ 27 / 5 ∧
      (R j).1.ya.evalR (R j).2.1 (R j).2.2 * mAnyR (nd (j + 1)) ≤ mAnyR (nd j) ∧
      isS12 (nd (j + 1)) = false := fun r hr => by
    set j := j0 + 1 + r
    have hnormj1 : (Z (j + 1) : ℝ) ≤ ε * (Y (j + 1) : ℝ) := by
      by_cases heq : j + 1 = j1
      · rw [heq]; exact hreg1.1
      · exact hmid_norm (j + 1) (by omega) (by omega)
    exact regP2ChS orb hK0 hN1 hno hε_pos hε1000 hmax5 j
      (hmid_norm j (by omega) (by omega)) hnormj1 (hmid_dpos j (by omega) (by omega)) (hmid_np2 j (by omega) (by omega))
  have hnd1_notS12 : isS12 (nd j1) = false := by
    by_cases ht0 : t = 0
    · have hj1_eq : j1 = j0 + 1 := by omega
      rw [hj1_eq]
      have hsp_mem : orbA a b K0 N₁ (ep j0 + D j0 + 1) ∈ ibEdges (R j0).1.cur := by
        rw [hsnd0.cur_eq]; exact (htr (ep j0 + D j0)).2.2.1 hsp0.2.2.2.2.2.1
      have hnd1 : nd (j0 + 1) = nxtT (R j0).1 (orbA a b K0 N₁ (ep j0 + D j0 + 1)) := by
        dsimp [nd, epNd, nxtT]; rw [if_pos hreg0.2.1, if_pos hreg0.1]
      rw [hnd1]; exact (hns0.p2 sa0 sb0 hp2_0).no_s12 _ hsp_mem
    · have hprev := (hstep_props (t - 1) (by omega)).2.2.2.2.2
      rwa [show j0 + 1 + (t - 1) + 1 = j1 by omega] at hprev
  let wStep : ℕ → ℝ := fun r => (R (j0 + 1 + r)).1.ya.evalR (R (j0 + 1 + r)).2.1 (R (j0 + 1 + r)).2.2
  let wProd : ℕ → ℝ := fun r => p2Alpha sa0 (R j0).1.ya (R j0).2.1 * (∏ i ∈ Finset.range r, wStep i)
  have hwProd_nn : ∀ r ≤ t, 0 ≤ wProd r := fun r hr =>
    mul_nonneg hdec0.2.1 (Finset.prod_nonneg fun i hi => by
      have hi' : i < t := by rw [Finset.mem_range] at hi; omega
      have hspec := epNdSp orb hK0 hN1 hno hε_pos hε1000 hmax5 (j0 + 1 + i)
      have hsp := epSp orb hK0 hN1 hno (j0 + 1 + i)
      have hsnd := exSnd orb hK0 hN1 hno hε_pos hε1000 hspec.1 hspec.2.1
        hspec.2.2 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2
      exact (R (j0 + 1 + i)).1.ya.evalR_nonneg hsnd.u0_nonneg hsnd.u1_nonneg)
  have hmAny_le : ∀ r ≤ t, wProd r * mAnyR (nd (j0 + 1 + r)) ≤
      p2Alpha sa0 (R j0).1.ya (R j0).2.1 * mAnyR (nd (j0 + 1)) := by
    intro r hr
    induction r with
    | zero => simp [wProd]
    | succ r ih =>
      have hih := ih (by omega)
      have hstep := (hstep_props r (by omega)).2.2.2.2.1
      have hw_eq : wProd (r + 1) = wProd r * wStep r := by
        dsimp [wProd]; rw [Finset.prod_range_succ]; ring
      rw [hw_eq, mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_left hstep (hwProd_nn r (by omega))) hih
  let Mg : ℝ := wProd t * sa1.evalR (R j1).2.1 (R j1).2.2
  have hM_le_prod : Mg ≤ wProd t * mAnyR (nd j1) := by
    have hsa1_mAny : sa1.evalR (R j1).2.1 (R j1).2.2 ≤ mAnyR (nd j1) := by
      rw [Poly2.evalR_eq_of_noU1 hp2s1.sa_noU1 _ _ 0]
      have hc := sa1.evalR_le_cap hns1.q0_pos (by decide : 0 < 1) hsnd1.u0_nonneg hsnd1.u0_le (le_refl 0) (by norm_num)
      simp only [Nat.cast_one] at hc
      have hmr : ((sa1.evalCapNum (R j1).1.q0 1 * 315 : ℕ) : ℝ) ≤ ((mAnyNum (nd j1) * 18 * (R j1).1.q0 : ℕ) : ℝ) := by
        exact_mod_cast hp2s1.sa_le_mAny
      push_cast at hmr
      have hq0p := hns1.q0_pos
      exact le_trans hc (by unfold mAnyR; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hmr])
    exact mul_le_mul_of_nonneg_left hsa1_mAny (hwProd_nn t (le_refl t))
  have hM_le_init : Mg ≤ p2Alpha sa0 (R j0).1.ya (R j0).2.1 * mAnyR (nd (j0 + 1)) := by
    have h1 := hmAny_le t (le_refl t)
    rw [show j0 + 1 + t = j1 by omega] at h1
    exact le_trans hM_le_prod h1
  have hpert : |((2 ^ m₁ : ℕ) : ℝ) - Mg * ((2 ^ m₀ : ℕ) : ℝ)| ≤ 10 ^ 8 * ε * ((2 ^ m₀ : ℕ) : ℝ) :=
    regP2ChP orb hK0 hN1 hno hε_pos hε1000 hmax5 hj_lt ht_lt hreg1.1 hmid_norm hY_mid_bd
      hZ0_bd hdec0.1 hdec0.2.2.2.1 hm1_eq hsa1_le4 hsb1_le7
      (fun r hr => ⟨(hstep_props r hr).2.2.1, (hstep_props r hr).2.2.2.1⟩)
  rcases hdec0.2.2.2.2 with hpos_beta | ⟨_hneg_beta, hneg_flt⟩
  · have hM_le8 : Mg ≤ 8 := by
      have hm4 : mAnyR (nd (j0 + 1)) ≤ 4 := by
        unfold mAnyR; have : (mAnyNum (nd (j0 + 1)) : ℝ) ≤ 1260 := by exact_mod_cast mAnyNum_le _
        linarith only [this]
      have hm := mul_le_mul hdec0.2.2.1 hm4 (by unfold mAnyR; positivity) (by norm_num)
      linarith only [hM_le_init, hm]
    exact hfinish_collapse (regP2BrA orb hK0 hN1 hno hΔ1_pos hΔ1 hε_pos hε1000 hε_Δ hmax5
      hj_lt ht_lt hp2_0 hp2_1 hm1_eq hsb1_ge1 hdec0.1 hpos_beta hM_le8 hpert)
  · have hpert_1_200 : |((2 ^ m₁ : ℕ) : ℝ) - Mg * ((2 ^ m₀ : ℕ) : ℝ)| ≤ (1 / 200 : ℝ) * ((2 ^ m₀ : ℕ) : ℝ) :=
      le_trans hpert (mul_le_mul_of_nonneg_right hε_1_200 h2m0_pos.le)
    have hsp0_mem : orbA a b K0 N₁ (ep j0 + D j0 + 1) ∈ ibEdges (R j0).1.cur := by
      rw [hsnd0.cur_eq]; exact (htr (ep j0 + D j0)).2.2.1 hsp0.2.2.2.2.2.1
    have hnd0_1 : nd (j0 + 1) = nxtT (R j0).1 (orbA a b K0 N₁ (ep j0 + D j0 + 1)) := by
      dsimp [nd, epNd, nxtT]; rw [if_pos hreg0.2.1, if_pos hreg0.1]
    have hflt0 := hneg_flt (orbA a b K0 N₁ (ep j0 + D j0 + 1)) hsp0_mem
    rw [← hnd0_1] at hflt0
    rw [hnd1_notS12]; simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    have hfinish_lt198 : Mg < 198 / 100 →
        ((2 ^ m₁ : ℕ) : ℝ) ≤ (if isS12 (nd j0) then (4 : ℝ) else 1) * ((2 ^ m₀ : ℕ) : ℝ) := fun hlt => by
      have hup := (abs_le.1 hpert_1_200).2
      have hlt2 : ((2 ^ m₁ : ℕ) : ℝ) < 2 * ((2 ^ m₀ : ℕ) : ℝ) := by
        have hm := mul_lt_mul_of_pos_right hlt h2m0_pos
        linarith only [hup, hm, h2m0_pos]
      have hle1 := pow_two_ratio_le_one_of_lt_two hlt2
      split_ifs <;> linarith only [hle1, h2m0_pos]
    rcases hflt0 with hlt198 | ⟨hs12, hle4⟩ | ⟨hloop0, halph23⟩
    · exact hfinish_lt198 (lt_of_le_of_lt hM_le_init hlt198)
    · rw [hs12]; simp only [↓reduceIte]
      have hup := (abs_le.1 hpert_1_200).2
      have hM4 : Mg ≤ 4 := le_trans hM_le_init hle4
      have h1 := mul_le_mul_of_nonneg_right hM4 h2m0_pos.le
      exact pow_two_ratio_le_four_of_lt_eight (by linarith only [hup, h1, h2m0_pos])
    · have hres := regP2Lp orb hK0 hN1 hno hε_pos hε1000 hmax5 hj_lt hp2_1
        hmid_norm hmid_dpos hmid_np2
        (fun r hr => ⟨(hstep_props r hr).1, (hstep_props r hr).2.1, (hstep_props r hr).2.2.2.2.1⟩)
        hM_le_prod hloop0 halph23
      rcases hres with hlt198 | ⟨hlo, hhi⟩
      · exact hfinish_lt198 hlt198
      · exfalso
        change 201 / 100 ≤ Mg at hlo
        change Mg ≤ 399 / 100 at hhi
        have h1 := (abs_le.1 hpert_1_200).1
        have h2 := (abs_le.1 hpert_1_200).2
        have hlo' := mul_le_mul_of_nonneg_right hlo h2m0_pos.le
        have hhi' := mul_le_mul_of_nonneg_right hhi h2m0_pos.le
        exact not_pow_two_between_two_and_four (m₀ := m₀) (m₁ := m₁) (by linarith only [h1, hlo', h2m0_pos])
          (by linarith only [h2, hhi', h2m0_pos])
theorem not_escapingOrbit {a b : ℕ} (orb : EscOrb a b) : False := by
  obtain ⟨Δ₁, hΔ1_pos, hΔ1⟩ := exists_delta1
  let Δ : ℝ := min Δ₁ (1 / 100)
  have hΔ_pos : 0 < Δ := lt_min hΔ1_pos (by norm_num)
  let ε : ℝ := min (1 / 1000000) (Δ / (2 * 10 ^ 8))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_1e6 : ε ≤ 1 / 1000000 := min_le_left _ _
  have hε_1000 : ε ≤ 1 / 1000 := le_trans hε_1e6 (by norm_num)
  have hε_Δ : 10 ^ 8 * ε ≤ min Δ₁ (1 / 100) / 2 := by
    have h1 : ε ≤ Δ / (2 * 10 ^ 8) := min_le_right _ _
    dsimp only [Δ] at h1 ⊢
    linarith
  let K0 : ℕ := max 5 (Nat.ceil ((10 ^ 8 : ℝ) / ε))
  have hK0 : 5 ≤ K0 := le_max_left _ _
  have hK0_eps : (10 ^ 8 : ℝ) / ε ≤ (K0 : ℝ) := by
    have h1 : (Nat.ceil ((10 ^ 8 : ℝ) / ε) : ℝ) ≤ (K0 : ℝ) := Nat.cast_le.2 (le_max_right 5 _)
    exact le_trans (Nat.le_ceil _) h1
  obtain ⟨N_u0, hN_u0, hno_u0⟩ := exists_N1_no_u0_sm orb K0
  obtain ⟨N_gt5, _, hgt5_raw⟩ := orb.unbounded 5
  let N₁ : ℕ := max N_u0 N_gt5
  have hN1 : orb.N₀ ≤ N₁ := le_trans hN_u0 (le_max_left _ _)
  have hno : ∀ n ≥ N₁, ¬ (IsSm K0 (sumAt a b n) ∧
      (StInv K0 (term a b n) (term a b (n + 1)) .U0_0 ∨
       StInv K0 (term a b n) (term a b (n + 1)) .U0_p1 ∨
       StInv K0 (term a b n) (term a b (n + 1)) .U0_p2)) :=
    fun n hn => hno_u0 n (le_trans (le_max_left _ _) hn)
  have hmax5 : ∀ n ≥ N₁, 5 < max (term a b n) (term a b (n + 1)) :=
    fun n hn => hgt5_raw n (le_trans (le_max_right _ _) hn)
  set e := regP2Seq orb hK0 hN1 hno hε_pos hε_1000 hK0_eps hmax5
  set ep := epIdx orb hK0 hN1 hno
  set nd := epNd orb hK0 hN1 hno ε
  set D : ℕ → ℕ := fun j => nxtIb orb hK0 hN1 hno (ep j)
  set R : ℕ → SymSt × ℝ × ℝ := fun j => exSym a b K0 N₁ (nd j) (ep j) (D j)
  have he_reg : ∀ k, isRegP2 orb hK0 hN1 hno ε (e k) := by
    intro k; cases k with
    | zero => exact (nxtRP2Sp orb hK0 hN1 hno hε_pos hε_1000 hK0_eps hmax5 0).2.1
    | succ k => exact (nxtRP2Sp orb hK0 hN1 hno hε_pos hε_1000 hK0_eps hmax5 (e k + 1)).2.1
  have he_lt : ∀ k, e k < e (k + 1) := fun k => by
    have h1 := (nxtRP2Sp orb hK0 hN1 hno hε_pos hε_1000 hK0_eps hmax5 (e k + 1)).1
    change e k < nxtRP2 orb hK0 hN1 hno hε_pos hε_1000 hK0_eps hmax5 (e k + 1)
    omega
  have he_mid : ∀ k j, e k < j → j < e (k + 1) → ¬ isRegP2 orb hK0 hN1 hno ε j := fun k j h1 h2 =>
    (nxtRP2Sp orb hK0 hN1 hno hε_pos hε_1000 hK0_eps hmax5 (e k + 1)).2.2 j (by omega) h2
  have hex_m : ∀ k, ∃ (m : ℕ) (sa sb : Poly2),
      (R (e k)).1.p2Data = some (sa, sb) ∧
      ((2 ^ m : ℕ) : ℝ) = sa.evalR (R (e k)).2.1 (R (e k)).2.2 * (term a b (N₁ + ep (e k)) : ℝ) +
        sb.evalR (R (e k)).2.1 (R (e k)).2.2 * (term a b (N₁ + ep (e k) + 1) : ℝ) := by
    intro k
    obtain ⟨_, _, sa, sb, hp2, _⟩ := he_reg k
    have hspec := epNdSp orb hK0 hN1 hno hε_pos hε_1000 hmax5 (e k)
    have hsp := epSp orb hK0 hN1 hno (e k)
    have hsnd := exSnd orb hK0 hN1 hno hε_pos hε_1000 hspec.1 hspec.2.1
      hspec.2.2 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2
    obtain ⟨m, _, hmeq⟩ := hsnd.p2_eq sa sb hp2
    exact ⟨m, sa, sb, hp2, hmeq⟩
  choose mk sak sbk hp2k hmk_eq using hex_m
  let Ψ : ℕ → ℝ := fun k =>
    (if isS12 (nd (e k)) then (4 : ℝ) else 1) * ((2 ^ mk k : ℕ) : ℝ)
  have hΨ_dec : ∀ k, Ψ (k + 1) ≤ Ψ k := fun k =>
    regP2Step orb hK0 hN1 hno hΔ1_pos hΔ1 hε_pos hε_1e6 hε_Δ hK0_eps hmax5
      (he_lt k) (he_reg k) (he_reg (k + 1)) (he_mid k) (hp2k k) (hmk_eq k) (hp2k (k + 1)) (hmk_eq (k + 1))
  have hΨ_le0 : ∀ k, Ψ k ≤ Ψ 0 := by
    intro k
    induction k with
    | zero => exact le_refl _
    | succ k ih => exact le_trans (hΨ_dec k) ih
  have h2m_le : ∀ k, ((2 ^ mk k : ℕ) : ℝ) ≤ Ψ 0 := fun k => by
    have h1 : ((2 ^ mk k : ℕ) : ℝ) ≤ Ψ k := by
      dsimp only [Ψ]
      split_ifs <;> linarith [show (0 : ℝ) < ((2 ^ mk k : ℕ) : ℝ) by positivity]
    exact le_trans h1 (hΨ_le0 k)
  have he_unbdd : ∀ j ≥ e 0, ∃ k, e k ≤ j ∧ j < e (k + 1) := by
    intro j hj
    have he_ge : ∀ k, e 0 + k ≤ e k := by
      intro k
      induction k with
      | zero => omega
      | succ k ih => have := he_lt k; omega
    let S_k : Set ℕ := { k | j < e (k + 1) }
    have hne : S_k.Nonempty := ⟨j, by show j < e (j + 1); have := he_ge (j + 1); omega⟩
    let k := WellFounded.min Nat.lt_wfRel.wf S_k hne
    have hk_lt : j < e (k + 1) := WellFounded.min_mem Nat.lt_wfRel.wf S_k hne
    have hk_le : e k ≤ j := by
      cases hk0 : k with
      | zero => exact hj
      | succ k' =>
        by_contra hlt; push Not at hlt
        have hlt_min : k' < k := by rw [hk0]; exact Nat.lt_succ_self k'
        exact WellFounded.not_lt_min Nat.lt_wfRel.wf S_k (by show j < e (k' + 1); exact hlt) hlt_min
    exact ⟨k, hk_le, hk_lt⟩
  have hmax_ep_bd : ∀ j ≥ e 0,
      max (term a b (N₁ + ep j) : ℝ) (term a b (N₁ + ep j + 1) : ℝ) ≤ 1000000 * Ψ 0 := by
    intro j hj
    obtain ⟨k, hle, hlt⟩ := he_unbdd j hj
    by_cases hje : j = e k
    · subst hje
      obtain ⟨hnorm, _, sa', sb', hp2', hYle⟩ := he_reg k
      have heq : sa' = sak k ∧ sb' = sbk k := by
        have : some (sa', sb') = some (sak k, sbk k) := hp2'.symm.trans (hp2k k)
        exact Prod.mk.inj (Option.some.inj this)
      rw [heq.1, heq.2, ← hmk_eq k] at hYle
      have hY_le : (term a b (N₁ + ep (e k)) : ℝ) ≤ 1000000 * Ψ 0 := by linarith [h2m_le k]
      have hZ_le : (term a b (N₁ + ep (e k) + 1) : ℝ) ≤ 1000000 * Ψ 0 := by nlinarith
      exact max_le hY_le hZ_le
    ·
      have h10 := tenMaxLy (by linarith : ε ≤ 1) (nd j)
        (term a b (N₁ + ep j)) (term a b (N₁ + ep j + 1))
      have hL_step : ∀ d_step, e k + 1 + d_step < e (k + 1) →
          lyapFun ε (nd (e k + 1 + d_step)) (term a b (N₁ + ep (e k + 1 + d_step))) (term a b (N₁ + ep (e k + 1 + d_step) + 1)) ≤
          lyapFun ε (nd (e k + 1)) (term a b (N₁ + ep (e k + 1))) (term a b (N₁ + ep (e k + 1) + 1)) := by
        intro d_step
        induction d_step with
        | zero => intro _; simp
        | succ d_step ih =>
          intro hlt'
          have hih := ih (by omega)
          have hc := lyapCtr orb hK0 hN1 hno hε_pos hε_1000 hK0_eps hmax5
            (e k + 1 + d_step) (he_mid k (e k + 1 + d_step) (by omega) (by omega))
          have hnn : 0 ≤ lyapFun ε (nd (e k + 1 + d_step)) (term a b (N₁ + ep (e k + 1 + d_step)))
              (term a b (N₁ + ep (e k + 1 + d_step) + 1)) :=
            le_trans (by positivity) (tenMaxLy (by linarith) _ _ _)
          change lyapFun ε (nd (e k + 1 + d_step + 1)) (term a b (N₁ + ep (e k + 1 + d_step + 1)))
              (term a b (N₁ + ep (e k + 1 + d_step + 1) + 1)) ≤ _
          linarith only [hc, hih, hnn]
      have hL_j : lyapFun ε (nd j) (term a b (N₁ + ep j)) (term a b (N₁ + ep j + 1)) ≤
          lyapFun ε (nd (e k + 1)) (term a b (N₁ + ep (e k + 1))) (term a b (N₁ + ep (e k + 1) + 1)) := by
        obtain ⟨d_step, hd_eq⟩ := Nat.exists_eq_add_of_le (show e k + 1 ≤ j by omega)
        rw [hd_eq]; exact hL_step d_step (by omega)
      have hspec := epNdSp orb hK0 hN1 hno hε_pos hε_1000 hmax5 (e k)
      have hsp := epSp orb hK0 hN1 hno (e k)
      have hsnd := exSnd orb hK0 hN1 hno hε_pos hε_1000 hspec.1 hspec.2.1
        hspec.2.2 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2
      have hy_eq : (term a b (N₁ + ep (e k + 1)) : ℝ) =
          (R (e k)).1.ya.evalR (R (e k)).2.1 (R (e k)).2.2 * (term a b (N₁ + ep (e k)) : ℝ) +
          (R (e k)).1.yb.evalR (R (e k)).2.1 (R (e k)).2.2 * (term a b (N₁ + ep (e k) + 1) : ℝ) := by
        rw [show N₁ + ep (e k + 1) = N₁ + ep (e k) + D (e k) + 1 by have := hsp.2.2.2.1; dsimp [ep, D]; omega]
        exact hsnd.y_eq
      have hdec := p2_node_decomp (chkTrNd hsnd.tree_ok) (hp2k k) hsnd.u0_nonneg hsnd.u0_le
        hy_eq (hmk_eq k)
      have hY0_bd : (term a b (N₁ + ep (e k)) : ℝ) ≤ 1000000 * ((2 ^ mk k : ℕ) : ℝ) := by
        obtain ⟨_, _, sa', sb', hp2', hle'⟩ := he_reg k
        have heq : sa' = sak k ∧ sb' = sbk k := Prod.mk.inj (Option.some.inj (hp2'.symm.trans (hp2k k)))
        rw [heq.1, heq.2, ← hmk_eq k] at hle'; exact hle'
      have hZ0_bd : (term a b (N₁ + ep (e k) + 1) : ℝ) ≤ 1000000 * ε * ((2 ^ mk k : ℕ) : ℝ) := by
        have := (he_reg k).1; nlinarith
      have hY1_le : (term a b (N₁ + ep (e k + 1)) : ℝ) ≤ 5 * ((2 ^ mk k : ℕ) : ℝ) := by
        have hb := (abs_le.1 hdec.2.2.2.1).2
        have h2p : (0 : ℝ) < ((2 ^ mk k : ℕ) : ℝ) := by positivity
        have hZnn : (0 : ℝ) ≤ (term a b (N₁ + ep (e k) + 1) : ℝ) := Nat.cast_nonneg _
        have h1 := mul_le_mul_of_nonneg_right hdec.2.2.1 h2p.le
        have hZ1 : (term a b (N₁ + ep (e k) + 1) : ℝ) ≤ ((2 ^ mk k : ℕ) : ℝ) := by
          have := mul_le_mul_of_nonneg_right hε_1e6 h2p.le
          linarith only [hZ0_bd, this]
        have h2 : p2Beta (sak k) (sbk k) (R (e k)).1.ya (R (e k)).1.yb (R (e k)).2.1 *
            (term a b (N₁ + ep (e k) + 1) : ℝ) ≤ 3 * ((2 ^ mk k : ℕ) : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_right hb hZnn) (by linarith only [hZ1])
        linarith only [hdec.1, h1, h2]
      have hL1_le : lyapFun ε (nd (e k + 1)) (term a b (N₁ + ep (e k + 1))) (term a b (N₁ + ep (e k + 1) + 1)) ≤
          350 * Ψ 0 := by
        have hn1 : (term a b (N₁ + ep (e k + 1) + 1) : ℝ) ≤ ε * (term a b (N₁ + ep (e k + 1)) : ℝ) := by
          have := (he_reg k).2.1
          have h1 : N₁ + ep (e k + 1) = N₁ + ep (e k) + D (e k) + 1 := by have := hsp.2.2.2.1; dsimp [ep, D]; omega
          have h2 : N₁ + ep (e k + 1) + 1 = N₁ + ep (e k) + D (e k) + 2 := by omega
          rw [h2, h1]; exact this
        unfold lyapFun; rw [if_pos hn1]
        have hV : (lyapV (nd (e k + 1)) : ℝ) ≤ 70 := by exact_mod_cast (lyapV_bounds _).2
        have hY1_Ψ : (term a b (N₁ + ep (e k + 1)) : ℝ) ≤ 5 * Ψ 0 := by linarith only [hY1_le, h2m_le k]
        have hmul := mul_le_mul hV hY1_Ψ (Nat.cast_nonneg (α := ℝ) (term a b (N₁ + ep (e k + 1)))) (by norm_num)
        linarith only [hmul]
      have hΨ0_nn : 0 ≤ Ψ 0 := le_trans (by positivity) (h2m_le 0)
      linarith only [h10, hL_j, hL1_le, hΨ0_nn]
  have hterm_bd : ∀ n ≥ N₁ + ep (e 0), (term a b n : ℝ) ≤ 12000000 * Ψ 0 := by
    intro n hn
    have hep_ge : ∀ d, ep (e 0) + d ≤ ep (e 0 + d) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have hsp := epSp orb hK0 hN1 hno (e 0 + d)
        have h1 : ep (e 0 + d + 1) = ep (e 0 + d) + D (e 0 + d) + 1 := hsp.2.2.2.1
        rw [show e 0 + (d + 1) = e 0 + d + 1 by omega, h1]
        omega
    let S_j : Set ℕ := { j | e 0 ≤ j ∧ n < N₁ + ep (j + 1) }
    have hne : S_j.Nonempty := ⟨e 0 + n, Nat.le_add_right (e 0) n, by
      show n < N₁ + ep (e 0 + n + 1)
      have := hep_ge (n + 1)
      rw [show e 0 + (n + 1) = e 0 + n + 1 by omega] at this
      omega⟩
    let j := WellFounded.min Nat.lt_wfRel.wf S_j hne
    have hj_mem : e 0 ≤ j ∧ n < N₁ + ep (j + 1) := WellFounded.min_mem Nat.lt_wfRel.wf S_j hne
    have hj_le : N₁ + ep j ≤ n := by
      by_cases hj0 : j = e 0
      · rw [hj0]; exact hn
      · by_contra hlt; push Not at hlt
        exact WellFounded.not_lt_min Nat.lt_wfRel.wf S_j
          (show j - 1 ∈ S_j from ⟨by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩) (show j - 1 < j by omega)
    have hsp := epSp orb hK0 hN1 hno j
    have hgb := epGlobBd orb hK0 hN1 hno hε_pos hε_1000 hmax5 j
    have hr_le : n - (N₁ + ep j) ≤ D j := by
      have : ep (j + 1) = ep j + D j + 1 := hsp.2.2.2.1
      have := hj_mem.2
      omega
    have htr_bd := hgb.2.2 (n - (N₁ + ep j)) hr_le
    rw [show N₁ + ep j + (n - (N₁ + ep j)) = n by omega] at htr_bd
    have hmb := hmax_ep_bd j hj_mem.1
    nlinarith
  obtain ⟨N_big, _, hbig⟩ := orb.unbounded (Nat.ceil (12000000 * Ψ 0) + 1)
  let n := max N_big (N₁ + ep (e 0))
  have hgt := hbig n (le_max_left _ _)
  have hbd1 := hterm_bd n (le_max_right _ _)
  have hbd2 := hterm_bd (n + 1) (le_trans (le_max_right _ _) (Nat.le_succ _))
  have hmax_r : (max (term a b n) (term a b (n + 1)) : ℝ) ≤ 12000000 * Ψ 0 := by
    push_cast; exact max_le hbd1 hbd2
  have hgt_r : ((Nat.ceil (12000000 * Ψ 0) + 1 : ℕ) : ℝ) < (max (term a b n) (term a b (n + 1)) : ℝ) := by
    exact_mod_cast hgt
  have hceil : 12000000 * Ψ 0 ≤ (Nat.ceil (12000000 * Ψ 0) : ℝ) := Nat.le_ceil _
  rw [Nat.cast_add, Nat.cast_one] at hgt_r
  linarith only [hgt_r, hmax_r, hceil]
theorem main_proof :
    ∀ first second : ℕ, 0 < first → 0 < second →
      ∃ start period : ℕ, 0 < period ∧
        ∀ n ≥ start, term first second (n + period) = term first second n := by
  intro first second h1 h2
  by_contra hnp
  obtain ⟨orb⟩ := escaping_of_not_periodic first second h1 h2 hnp
  exact not_escapingOrbit orb
end A117339Proof
theorem OMA.solution : type_of% @OMA.S_oeis_a117339.main :=
  A117339Proof.main_proof
