/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Marcus Buffett (upstream commit 69e7afd805e2b20ef5b4656bf1d5cba05936a1b9).
Proof from @marcusbuffett (PR #140237, commit 386abfc1878184b96964eac8b3392599f4460b98).
Source: https://github.com/lefttosolve2/open-math-agents/blob/386abfc1878184b96964eac8b3392599f4460b98/proofs/arxiv-1902.01849.lean
Changes: added source attribution, normalized line endings, and simplified a tactic sequence.
-/

import OMAStatements.S_arxiv_1902_01849

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
open OMA.S_arxiv_1902_01849

namespace FrogCoexistence

private theorem distance_triangle {d : ℕ} (x y z : Site d) :
    distance x z ≤ distance x y + distance y z := by
  unfold distance
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [show z i - x i = (y i - x i) + (z i - y i) by ring]
  exact Int.natAbs_add_le _ _

private theorem norm_delta {d : ℕ} (x : Site d) (s : Step d) :
    distance x (x + delta s) ≤ 1 := by
  classical
  cases s with
  | none => simp [distance, delta]
  | some a =>
    rcases a with ⟨b, j⟩
    cases b <;> simp [distance, delta, Pi.add_apply, apply_ite Int.natAbs, Finset.sum_ite_eq']

private theorem distance_position {d : ℕ} (W : Site d → WalkData d) (x : Site d)
    (i : Bool) (j n : ℕ) : distance x (position W x i j n) ≤ n := by
  induction n with
  | zero => simp [distance, position]
  | succ n ih =>
    have h := distance_triangle x (position W x i j n) (position W x i j (n + 1))
    have hstep : position W x i j (n + 1) = position W x i j n + delta (W x i j n) := by
      simp [position, Finset.sum_range_succ, add_assoc]
    rw [hstep] at h
    rw [hstep]
    have h' := norm_delta (position W x i j n) (W x i j n)
    omega

private theorem birth_distance {d : ℕ} {z : Site d} {N : Site d → ℕ}
    {W : Site d → WalkData d} {H : Site d → Option (ℕ × Bool)}
    (valid : ValidHistory z N W H) (x : Site d) (t : ℕ) (i : Bool)
    (h : H x = some (t, i)) : distance (seed z i) x ≤ t := by
  induction t using Nat.strong_induction_on generalizing x with
  | h t ih =>
    obtain ⟨rfl, rfl⟩ | ⟨y, u, j, hy, -, hut, rfl⟩ := valid.2.1 x t i h
    · simp [distance]
    · have h₁ := ih u hut y hy
      have h₂ := distance_position W y i j (t - u)
      have h₃ := distance_triangle (seed z i) y (position W y i j (t - u))
      omega

private theorem force_birth {d : ℕ} {z : Site d} {N : Site d → ℕ}
    {W : Site d → WalkData d} {H : Site d → Option (ℕ × Bool)}
    {i : Bool} {x y : Site d} {j n : ℕ}
    (valid : ValidHistory z N W H)
    (hx : H x = some (distance (seed z i) x, i))
    (hj : j < N x) (hp : position W x i j n = y)
    (hd : distance (seed z i) x + n = distance (seed z i) y)
    (hr : distance (seed z i) y < distance (seed z (!i)) y) :
    H y = some (distance (seed z i) y, i) := by
  obtain ⟨u, l, hu, hbound⟩ :=
    valid.2.2 x (distance (seed z i) x) i hx j hj n
  rw [hp] at hu
  rw [hd] at hbound
  have hmin := birth_distance valid y u l hu
  have htype : l = i := by
    by_contra hne
    have hl : l = !i := by cases l <;> cases i <;> simp_all
    rw [hl] at hmin
    omega
  subst l
  rw [show u = distance (seed z i) y by omega] at hu
  exact hu


private def positive {d : ℕ} (z : Site d) (i : Bool) (j : Fin d) : Bool :=
  if z j < 0 then !i else i

private def sign {d : ℕ} (z : Site d) (i : Bool) (j : Fin d) : ℤ :=
  if positive z i j then 1 else -1

private def orthant {d : ℕ} (z : Site d) (i : Bool) (x : Fin d → ℕ) : Site d :=
  fun j => seed z i j + sign z i j * x j

private theorem orthant_injective {d : ℕ} (z : Site d) (i : Bool) :
    Function.Injective (orthant z i) := by
  intro x y h
  ext j
  have hj := congrFun h j
  dsimp [orthant, sign] at hj
  split at hj <;> omega

private theorem orthant_dist {d : ℕ} (z : Site d) (i : Bool) (x : Fin d → ℕ) :
    distance (seed z i) (orthant z i x) = ∑ j, x j := by
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [orthant, sign, apply_ite Int.natAbs]

private theorem orthant_rival {d : ℕ} (z : Site d) (i : Bool) (x : Fin d → ℕ) :
    distance (seed z (!i)) (orthant z i x) = (∑ j, x j) + ∑ j, (z j).natAbs := by
  unfold distance
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : z j < 0 <;> cases i <;>
    simp [orthant, sign, positive, seed, h] <;> omega

private theorem orthant_advantage {d : ℕ} {z : Site d} (hz : z ≠ 0)
    (i : Bool) (x : Fin d → ℕ) :
    distance (seed z i) (orthant z i x) <
      distance (seed z (!i)) (orthant z i x) := by
  rw [orthant_dist, orthant_rival]
  apply Nat.lt_add_of_pos_right
  contrapose! hz
  ext j
  rw [Nat.le_zero] at hz
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (z j).natAbs)).mp hz
    j (Finset.mem_univ j)
  simpa using h

private theorem orthant_disjoint {d : ℕ} {z : Site d} (hz : z ≠ 0)
    (i : Bool) (x y : Fin d → ℕ) : orthant z i x ≠ orthant z (!i) y := by
  intro h
  have h₁ := orthant_advantage hz i x
  have h₂ := orthant_advantage hz (!i) y
  rw [Bool.not_not, ← h] at h₂
  omega

private theorem signed_word {d : ℕ} (z : Site d) (i : Bool)
    (x y : Fin d → ℕ) (hxy : x ≤ y) :
    ∃ word : Fin (∑ j, (y j - x j)) → Bool × Fin d,
      orthant z i x + ∑ k, delta (some (word k)) = orthant z i y := by
  classical
  let I := Σ j : Fin d, Fin (y j - x j)
  have hcard : Fintype.card I = ∑ j, (y j - x j) := by simp [I, Fintype.card_sigma]
  let e : I ≃ Fin (∑ j, (y j - x j)) := Fintype.equivFinOfCardEq hcard
  let s : I → Bool × Fin d := fun k => (positive z i k.1, k.1)
  refine ⟨s ∘ e.symm, ?_⟩
  have hre : (∑ k : Fin (∑ j, (y j - x j)), delta (some ((s ∘ e.symm) k))) =
      ∑ k : I, delta (some (s k)) := by
    symm
    apply Fintype.sum_equiv e
    intro k
    simp
  rw [hre, Fintype.sum_sigma]
  ext j
  simp only [Pi.add_apply, Finset.sum_apply, delta]
  simp only [s]
  rw [Finset.sum_eq_single j]
  · dsimp [orthant, sign]
    have hj := hxy j
    split <;> simp_all
    ring
  · intro b _ h
    simp [Ne.symm h]
  · simp


private abbrev Block (d k : ℕ) := Fin d → Fin (2 ^ k)

private def level {d k : ℕ} (a : Block d k) : Fin d → ℕ :=
  fun j => 2 ^ k + a j

private theorem level_lt {d k : ℕ} (a : Block d k) (j : Fin d) :
    level a j < 2 ^ (k + 1) := by
  simp only [level, pow_succ, Nat.mul_two]
  exact Nat.add_lt_add_left (a j).isLt (2 ^ k)

private theorem level_le {d k : ℕ} (a : Block d k) (b : Block d (k + 1)) :
    level a ≤ level b := by
  intro j
  have h := level_lt a j
  simp only [level] at *
  omega

private theorem level_injective {d k : ℕ} :
    Function.Injective (@level d k) := by
  intro a b h
  ext j
  simpa [level, Nat.add_left_cancel_iff] using congrFun h j

private theorem level_ne {d : ℕ} (hd : 0 < d) {k l : ℕ} (hkl : k < l)
    (a : Block d k) (b : Block d l) : level a ≠ level b := by
  intro he
  let j : Fin d := ⟨0, hd⟩
  have h := (level_lt a j).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hkl)
  rw [he] at h
  simp [level] at h

private theorem level_ne_zero {d k : ℕ} (hd : 0 < d) (a : Block d k) :
    level a ≠ 0 := by
  intro h
  have h' := congrFun h ⟨0, hd⟩
  have hpos : 0 < 2 ^ k := by positivity
  simp only [level, Pi.zero_apply] at h'
  omega

private theorem path_length_bound {d k : ℕ} (a : Block d k) (b : Block d (k + 1)) :
    (∑ j, (level b j - level a j)) ≤ d * 2 ^ (k + 2) := by
  calc
    (∑ j, (level b j - level a j)) ≤ ∑ _j : Fin d, 2 ^ (k + 2) := by
      exact Finset.sum_le_sum fun j _ => (Nat.sub_le ..).trans (level_lt b j).le
    _ = _ := by simp

private theorem reach_of_word {d m : ℕ} {W : Site d → WalkData d}
    {x : Site d} {i : Bool} {j : ℕ} {word : Fin m → Bool × Fin d}
    (h : ∀ k : Fin m, W x i j k = some (word k)) :
    position W x i j m = x + ∑ k, delta (some (word k)) := by
  simp only [position, ← Fin.sum_univ_eq_sum_range, h]

private theorem follow_word {d : ℕ} {z : Site d} {N : Site d → ℕ}
    {W : Site d → WalkData d} {H : Site d → Option (ℕ × Bool)}
    {i : Bool} {a b : Fin d → ℕ} {j : ℕ}
    (valid : ValidHistory z N W H) (hz : z ≠ 0) (hab : a ≤ b)
    (hx : H (orthant z i a) = some (∑ k, a k, i))
    (hj : j < N (orthant z i a))
    (hp : position W (orthant z i a) i j (∑ k, (b k - a k)) = orthant z i b) :
    H (orthant z i b) = some (∑ k, b k, i) := by
  rw [← orthant_dist z i a] at hx
  rw [← orthant_dist z i b]
  apply force_birth valid hx hj hp _ (orthant_advantage hz i b)
  simp only [orthant_dist, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => Nat.add_sub_of_le (hab k)


private theorem cylinders {Ω β ι : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {μ : Measure Ω} {F : ι → Ω → β} (h : iIndepFun F μ)
    (S : Finset ι) (A : ι → Set β) (hA : ∀ a, MeasurableSet (A a)) :
    μ (⋂ a ∈ S, F a ⁻¹' A a) = ∏ a ∈ S, μ (F a ⁻¹' A a) := by
  apply h.meas_biInter
  exact fun a _ => ⟨A a, hA a, rfl⟩

private theorem cylinders_univ {Ω β ι : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [Fintype ι] {μ : Measure Ω} {F : ι → Ω → β} (h : iIndepFun F μ)
    (A : ι → Set β) (hA : ∀ a, MeasurableSet (A a)) :
    μ (⋂ a, F a ⁻¹' A a) = ∏ a, μ (F a ⁻¹' A a) := by
  simpa using cylinders h Finset.univ A hA

private theorem binomial_failure {Ω β ι : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ] {F : ι → Ω → β}
    (hF : ∀ a, Measurable (F a)) (h : iIndepFun F μ)
    (A : ι → Set β) (hA : ∀ a, MeasurableSet (A a)) {q : ℝ}
    (hq : 0 ≤ q) (hprob : ∀ a, ENNReal.ofReal q ≤ μ (F a ⁻¹' A a)) :
    μ (⋂ a, (F a ⁻¹' A a)ᶜ) ≤ ENNReal.ofReal (Real.exp (-(Fintype.card ι : ℝ) * q)) := by
  have step (a : ι) : μ (F a ⁻¹' A a)ᶜ ≤ ENNReal.ofReal (Real.exp (-q)) := by
    rw [measure_compl (hF a (hA a)) (measure_ne_top μ _), measure_univ]
    calc
      1 - μ (F a ⁻¹' A a) ≤ 1 - ENNReal.ofReal q := tsub_le_tsub_left (hprob a) _
      _ = ENNReal.ofReal (1 - q) := by rw [ENNReal.ofReal_sub _ hq, ENNReal.ofReal_one]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-q)])
  have eq : μ (⋂ a, (F a ⁻¹' A a)ᶜ) = ∏ a, μ (F a ⁻¹' A a)ᶜ := by
    simpa using cylinders_univ h (fun a => (A a)ᶜ) (fun a => (hA a).compl)
  rw [eq]
  calc
    _ ≤ ∏ _a : ι, ENNReal.ofReal (Real.exp (-q)) :=
      Finset.prod_le_prod' fun a _ => step a
    _ = _ := by
      simp only [Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow (Real.exp_nonneg _)]
      rw [← Real.exp_nat_mul]
      ring_nf

private def wordEvent {Ω : Type*} [MeasurableSpace Ω] {d m : ℕ}
    (F : Ω → WalkData d) (i : Bool) (j : ℕ) (word : Fin m → Bool × Fin d) : Set Ω :=
  ⋂ k : Fin m, (fun ω => F ω i j k) ⁻¹' {some (word k)}

private theorem word_measure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d m : ℕ} {W : Site d → Ω → WalkData d} {p : Bool → ℝ} (hp : ∀ i, 0 < p i)
    (law : WalkLaw μ W p) (x : Site d) (i : Bool) (j : ℕ)
    (word : Fin m → Bool × Fin d) :
    μ (wordEvent (W x) i j word) = ENNReal.ofReal ((p i / (2 * d)) ^ m) := by
  unfold wordEvent
  have h := cylinders_univ (F := fun k : Fin m => fun ω => W x ω i j k)
    ((law.2.2.2.1 x i j).precomp Fin.val_injective)
    (fun k : Fin m => {some (word k)}) (fun _ => measurableSet_singleton _)
  rw [h]
  simp only [Set.preimage, Set.mem_singleton_iff, law.2.2.2.2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hi := hp i
  rw [ENNReal.ofReal_pow (by positivity)]

private theorem word_measurable {Ω : Type*} [MeasurableSpace Ω] {d m : ℕ}
    {F : Ω → WalkData d} (hF : Measurable F) (i : Bool) (j : ℕ)
    (word : Fin m → Bool × Fin d) : MeasurableSet (wordEvent F i j word) := by
  apply MeasurableSet.iInter
  intro k
  exact (((measurable_pi_apply (k : ℕ)).comp ((measurable_pi_apply j).comp
    ((measurable_pi_apply i).comp hF))) (measurableSet_singleton _))


private theorem no_matching_particle {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d m : ℕ} {W : Site d → Ω → WalkData d} {p : Bool → ℝ}
    (hp : ∀ i, 0 < p i ∧ p i ≤ 1) (law : WalkLaw μ W p)
    (x : Site d) (i : Bool) (N : ℕ) (word : Fin m → Bool × Fin d) :
    μ {ω | ∀ j : Fin N, ω ∉ wordEvent (W x) i j word} ≤
      ENNReal.ofReal (Real.exp (-(N : ℝ) * (p i / (2 * d)) ^ m)) := by
  let A : Set (ℕ → Step d) := ⋂ k : Fin m, (fun f => f k) ⁻¹' {some (word k)}
  have hA : MeasurableSet A := MeasurableSet.iInter fun k =>
    measurable_pi_apply (k : ℕ) (measurableSet_singleton _)
  let F : Fin N → Ω → ℕ → Step d := fun j ω => W x ω i j
  have hF (j) : Measurable (F j) :=
    (measurable_pi_apply (j : ℕ)).comp ((measurable_pi_apply i).comp (law.1 x))
  have hId (j : Fin N) : F j ⁻¹' A = wordEvent (W x) i j word := by
    ext ω
    simp [F, A, wordEvent]
  have hp₀ := (hp i).1
  have h := binomial_failure hF ((law.2.2.1 x i).precomp Fin.val_injective)
    (fun _ => A) (fun _ => hA)
    (by positivity : 0 ≤ (p i / (2 * d)) ^ m)
    (fun j => by rw [hId, word_measure (fun l => (hp l).1) law])
  have hs : {ω | ∀ j : Fin N, ω ∉ wordEvent (W x) i j word} =
      ⋂ j : Fin N, (wordEvent (W x) i j word)ᶜ := by ext ω; simp
  simpa only [Fintype.card_fin, hId, hs] using h

private theorem finite_union_bound {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype ι] (A : ι → Set Ω) (b : ℝ≥0∞)
    (h : ∀ i, μ (A i) ≤ b) :
    μ (⋃ i, A i) ≤ (Fintype.card ι : ℝ≥0∞) * b := by
  calc
    μ (⋃ i, A i) ≤ ∑' i, μ (A i) := measure_iUnion_le A
    _ = ∑ i, μ (A i) := tsum_fintype _
    _ ≤ ∑ _i : ι, b := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp [nsmul_eq_mul]

private theorem positive_avoid {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (S : Set Ω) (B : ℕ → Set Ω)
    (hS : 0 < μ S) (b : ℕ → ℝ≥0∞) (hb : ∑' n, b n < 1)
    (h : ∀ n, μ (S ∩ B n) ≤ μ S * b n) :
    0 < μ (S \ ⋃ n, B n) := by
  have hm : μ (S ∩ ⋃ n, B n) ≤ μ S * ∑' n, b n := by
    rw [Set.inter_iUnion]
    calc
      _ ≤ ∑' n, μ (S ∩ B n) := measure_iUnion_le _
      _ ≤ ∑' n, μ S * b n := ENNReal.tsum_le_tsum h
      _ = _ := ENNReal.tsum_mul_left
  have hs : μ S ≤ μ (S ∩ ⋃ n, B n) + μ (S \ ⋃ n, B n) := by
    calc
      μ S = μ ((S ∩ ⋃ n, B n) ∪ (S \ ⋃ n, B n)) := by rw [Set.inter_union_sdiff]
      _ ≤ _ := measure_union_le _ _
  contrapose! hs
  have heq : μ (S \ ⋃ n, B n) = 0 := le_antisymm hs bot_le
  rw [heq, add_zero]
  exact hm.trans_lt (by
    simpa [mul_comm] using ENNReal.mul_lt_mul_left (ne_of_gt hS) (measure_ne_top μ S) hb)


private def lengthBound (d k : ℕ) : ℕ := d * 2 ^ (k + 2)
private def budget (b d k : ℕ) : ℕ := b ^ lengthBound d k

private theorem eventual_count_exponent {b d : ℕ} (hb : 1 < b) (hd : 0 < d)
    {δ : ℝ} (hδ : δ < d) :
    ∀ᶠ k : ℕ in Filter.atTop, (k : ℝ) ≤
      ((Fintype.card (Block d k) : ℕ) : ℝ) * (Real.log (budget b d k)) ^ (-δ) := by
  open Filter in
  have hlb : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast hb)
  have hc : 0 < (4 * (d : ℝ) * Real.log b) ^ (-δ) := by positivity
  have hq : 1 < (2 : ℝ) ^ ((d : ℝ) - δ) :=
    Real.one_lt_rpow (by norm_num) (sub_pos.mpr hδ)
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt 1 hq).eventually
    (gt_mem_nhds hc)
  filter_upwards [hlim] with k hk
  have hformula :
      ((Fintype.card (Block d k) : ℕ) : ℝ) * (Real.log (budget b d k)) ^ (-δ) =
        (4 * (d : ℝ) * Real.log b) ^ (-δ) * ((2 : ℝ) ^ ((d : ℝ) - δ)) ^ k := by
    have hlog : Real.log (budget b d k) = (4 * (d : ℝ) * Real.log b) * (2 : ℝ)^k := by
      simp only [budget, lengthBound, Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
      rw [pow_add]
      ring
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, hlog]
    rw [Real.mul_rpow (by positivity) (by positivity), mul_left_comm]
    congr 1
    rw [← Real.rpow_natCast_mul (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_natCast_mul (by positivity), ← Real.rpow_add (by positivity),
      ← mul_add, ← Real.rpow_natCast ((2 : ℝ) ^ ((d : ℝ) - δ)) k,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  rw [hformula]
  have hden : 0 < ((2 : ℝ) ^ ((d : ℝ) - δ)) ^ k := by positivity
  exact ((div_lt_iff₀ hden).mp (by simpa using hk)).le

private theorem eventually_budget_ge {b d : ℕ} (hb : 1 < b) (hd : 0 < d) (m : ℕ) :
    ∀ᶠ k : ℕ in Filter.atTop, m ≤ budget b d k := by
  refine Filter.eventually_atTop.2 ⟨m, fun k hk => ?_⟩
  have h₁ : k + 1 ≤ 2 ^ (k + 2) := by
    have h : k < 2 ^ k := Nat.lt_pow_self (by decide)
    exact h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have h₂ : 2 ^ (k + 2) ≤ lengthBound d k := by
    simpa [lengthBound] using Nat.mul_le_mul_right (2 ^ (k + 2)) hd
  have h₃ : lengthBound d k < b ^ lengthBound d k := Nat.lt_pow_self hb
  unfold budget
  omega


private theorem exp_neg_le_half_pow (k : ℕ) :
    Real.exp (-(k : ℝ)) ≤ ((1 : ℝ) / 2) ^ k := by
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2), ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
  have hk : (0 : ℝ) ≤ k := by positivity
  nlinarith [Real.log_two_lt_d9]

private theorem pair_miss {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {W : Site d → Ω → WalkData d} {p : Bool → ℝ}
    (hp : ∀ i, 0 < p i ∧ p i ≤ 1) (law : WalkLaw μ W p)
    (z : Site d) (i : Bool) (a b : Fin d → ℕ) (hab : a ≤ b) (N : ℕ) :
    μ {ω | ¬ ∃ j < N, position (fun x => W x ω) (orthant z i a) i j
          (∑ k, (b k - a k)) = orthant z i b} ≤
      ENNReal.ofReal (Real.exp (-(N : ℝ) * (p i / (2 * d)) ^ (∑ k, (b k - a k)))) := by
  obtain ⟨word, hw⟩ := signed_word z i a b hab
  refine (measure_mono ?_).trans (no_matching_particle hp law (orthant z i a) i N word)
  intro ω h j hj
  change ¬ (∃ j < N, _) at h
  apply h
  refine ⟨j, j.isLt, ?_⟩
  have hh : ∀ s : Fin (∑ k, (b k - a k)), W (orthant z i a) ω i j s = some (word s) := by
    simpa [wordEvent] using hj
  exact (reach_of_word hh).trans hw

private theorem decreasing_pow {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    {m n : ℕ} (hm : m ≤ n) : q ^ n ≤ q ^ m := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add]
  exact mul_le_of_le_one_right (pow_nonneg hq _) (pow_le_one₀ hq hq₁)

private theorem budget_exponent {b d k m : ℕ} {q : ℝ}
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hbq : 2 ≤ (b : ℝ) * q)
    (hm : m ≤ lengthBound d k) :
    (lengthBound d k : ℝ) ≤ (budget b d k : ℝ) * q ^ m := by
  have hz : lengthBound d k < 2 ^ lengthBound d k := Nat.lt_pow_self (by decide)
  calc
    _ ≤ (2 : ℝ) ^ lengthBound d k := by exact_mod_cast hz.le
    _ ≤ ((b : ℝ) * q) ^ lengthBound d k :=
      pow_le_pow_left₀ (by norm_num) hbq _
    _ = (budget b d k : ℝ) * q ^ lengthBound d k := by simp [budget, mul_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left (decreasing_pow hq hq₁ hm) (by positivity)

private theorem block_walk_bound {d : ℕ} (hd : 0 < d) (k : ℕ) :
    (Fintype.card (Bool × Block d k × Block d (k + 1)) : ℝ) *
       Real.exp (-(lengthBound d k : ℝ)) ≤ ((1 : ℝ) / 2) ^ k := by
  have hc : (Fintype.card (Bool × Block d k × Block d (k + 1)) : ℝ) =
      (2 : ℝ) ^ (1 + k * d + (k + 1) * d) := by
    simp [Block, Fintype.card_prod, pow_add, pow_mul, mul_assoc]
  have he : Real.exp (Real.log 2 * (1 + k * d + (k + 1) * d : ℕ)) =
      (2 : ℝ) ^ (1 + k * d + (k + 1) * d) := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [hc, ← he, ← Real.exp_add]
  apply le_trans (Real.exp_le_exp.mpr ?_) (exp_neg_le_half_pow k)
  have hdk : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpow : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_pow_self (by decide : 1 < 2) (n := k))
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  simp only [lengthBound, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  rw [pow_add]
  norm_num
  have hmono : (1 + (k : ℝ) * d + ((k : ℝ) + 1) * d) * Real.log 2 ≤
      (1 + (k : ℝ) * d + ((k : ℝ) + 1) * d) * 1 :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  have hpow' := mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ d by positivity)
  nlinarith


private noncomputable def halfPow (k : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ k

private theorem halfPow_eq (k : ℕ) : halfPow k = ENNReal.ofReal (((1 : ℝ) / 2) ^ k) := by
  rw [ENNReal.ofReal_pow (by norm_num)]
  norm_num [halfPow, ENNReal.ofReal_div_of_pos]

private theorem halfPow_sum (K : ℕ) : ∑' n, halfPow (K + n) = 2 * halfPow K := by
  simp [halfPow, pow_add, ENNReal.tsum_mul_left, mul_comm]

private theorem halfPow_small {K : ℕ} (hK : 4 ≤ K) : 4 * halfPow K < 1 := by
  have h : ((1 : ℝ) / 2) ^ K ≤ ((1 : ℝ) / 2) ^ 4 :=
    decreasing_pow (by norm_num) (by norm_num) hK
  have h' : 4 * ((1 : ℝ) / 2) ^ K < 1 := by norm_num at h; linarith
  calc
    4 * halfPow K = ENNReal.ofReal (4 * ((1 : ℝ) / 2) ^ K) := by
      rw [halfPow_eq, ENNReal.ofReal_mul (by norm_num)]; norm_num
    _ < 1 := by simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).2 h'

private def atBlock {d k : ℕ} (z : Site d) (i : Bool) (a : Block d k) : Site d :=
  orthant z i (level a)

private theorem atBlock_ne_seed {d k : ℕ} (hd : 0 < d) {z : Site d} (hz : z ≠ 0)
    (i l : Bool) (a : Block d k) : atBlock z i a ≠ seed z l := by
  have hzero : orthant z l 0 = seed z l := by ext j; simp [orthant]
  rw [← hzero]
  by_cases h : l = i
  · subst l
    exact fun h' => level_ne_zero hd a (orthant_injective z i h')
  · have hl : l = !i := by cases i <;> cases l <;> simp_all
    subst l
    exact orthant_disjoint hz i _ _

private theorem seed_injective {d : ℕ} {z : Site d} (hz : z ≠ 0) :
    Function.Injective (seed z) := by
  intro i l h
  cases i <;> cases l <;> simp_all [seed, eq_comm]

private theorem no_block_count {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d k : ℕ} {N : Site d → Ω → ℕ}
    (hN : ∀ x, Measurable (N x)) (hI : iIndepFun N μ)
    (z : Site d) (i : Bool) (M : ℕ) (q : ℝ) (hq : 0 ≤ q)
    (prob : ∀ x, ENNReal.ofReal q ≤ μ {ω | M ≤ N x ω})
    (hexp : (k : ℝ) ≤ (Fintype.card (Block d k) : ℝ) * q) :
    μ {ω | ∀ a : Block d k, N (atBlock z i a) ω < M} ≤ halfPow k := by
  have hi : Function.Injective (atBlock (k := k) z i) :=
    (orthant_injective z i).comp level_injective
  have hf := binomial_failure (fun a => hN (atBlock z i a)) (hI.precomp hi)
    (fun _ => Set.Ici M) (fun _ => measurableSet_Ici) hq (fun a => prob (atBlock z i a))
  have hs : {ω | ∀ a : Block d k, N (atBlock z i a) ω < M} =
      ⋂ a : Block d k, ((N (atBlock z i a)) ⁻¹' Set.Ici M)ᶜ := by ext ω; simp
  rw [hs, halfPow_eq]
  refine hf.trans (ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.mpr ?_).trans (exp_neg_le_half_pow k)))
  linarith

private theorem seed_block_independent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d k : ℕ} {N : Site d → Ω → ℕ} (hN : ∀ x, Measurable (N x)) (hI : iIndepFun N μ)
    (hd : 0 < d) {z : Site d} (hz : z ≠ 0) (i : Bool) (M₀ M : ℕ) :
    μ ({ω | ∀ l, M₀ ≤ N (seed z l) ω} ∩ {ω | ∀ a : Block d k, N (atBlock z i a) ω < M}) =
      μ {ω | ∀ l, M₀ ≤ N (seed z l) ω} * μ {ω | ∀ a : Block d k, N (atBlock z i a) ω < M} := by
  classical
  let S := Finset.univ.image (seed z)
  let T := Finset.univ.image (atBlock (k := k) z i)
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hy
    exact atBlock_ne_seed hd hz i l a ha
  let A : Set (S → ℕ) := ⋂ l : S, (fun f => f l) ⁻¹' Set.Ici M₀
  let B : Set (T → ℕ) := ⋂ a : T, (fun f => f a) ⁻¹' Set.Iio M
  have hA : MeasurableSet A := MeasurableSet.iInter fun l =>
    measurable_pi_apply l measurableSet_Ici
  have hB : MeasurableSet B := MeasurableSet.iInter fun a =>
    measurable_pi_apply a measurableSet_Iio
  have h := (iIndepFun.indepFun_finset S T hST hI hN).measure_inter_preimage_eq_mul A B hA hB
  have heA : (fun ω (l : S) => N l ω) ⁻¹' A = {ω | ∀ l, M₀ ≤ N (seed z l) ω} := by
    ext ω
    simp [A, S, and_comm]
  have heB : (fun ω (a : T) => N a ω) ⁻¹' B =
      {ω | ∀ a : Block d k, N (atBlock z i a) ω < M} := by
    ext ω
    simp [B, T, Finset.mem_image, forall_exists_index]
  rwa [heA, heB] at h


private def Hits {Ω : Type*} {d : ℕ} (W : Site d → Ω → WalkData d)
    (z : Site d) (i : Bool) (a b : Fin d → ℕ) (M : ℕ) (ω : Ω) : Prop :=
  ∃ j < M, position (fun x => W x ω) (orthant z i a) i j
    (∑ k, (b k - a k)) = orthant z i b

private theorem walk_union_bound {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype ι] {d b k : ℕ} {W : Site d → Ω → WalkData d}
    {p : Bool → ℝ} (hd : 0 < d) (hp : ∀ i, 0 < p i ∧ p i ≤ 1)
    (law : WalkLaw μ W p)
    (hb : ∀ i, 2 ≤ b * (p i / (2 * d))) (z : Site d)
    (i : ι → Bool) (a c : ι → Fin d → ℕ)
    (hle : ∀ s, a s ≤ c s)
    (hlen : ∀ s, (∑ j, (c s j - a s j)) ≤ lengthBound d k)
    (hcard : Fintype.card ι ≤ Fintype.card (Bool × Block d k × Block d (k + 1))) :
    μ {ω | ¬ ∀ s, Hits W z (i s) (a s) (c s) (budget b d k) ω} ≤ halfPow k := by
  have eq : {ω | ¬ ∀ s, Hits W z (i s) (a s) (c s) (budget b d k) ω} =
      ⋃ s, {ω | ¬ Hits W z (i s) (a s) (c s) (budget b d k) ω} := by
    ext ω
    simp
  rw [eq]
  have hb' (s : ι) : μ {ω | ¬ Hits W z (i s) (a s) (c s) (budget b d k) ω}
      ≤ ENNReal.ofReal (Real.exp (-(lengthBound d k : ℝ))) := by
    refine (pair_miss hp law z (i s) (a s) (c s) (hle s) _).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hp₀ := (hp (i s)).1
    have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hq : p (i s) / (2 * d) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith [(hp (i s)).2])
    have h := budget_exponent (by positivity) hq (hb (i s)) (hlen s)
    linarith
  refine (finite_union_bound _ _ hb').trans ?_
  calc
    _ ≤ (Fintype.card (Bool × Block d k × Block d (k + 1)) : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp (-(lengthBound d k : ℝ))) := by
      gcongr

    _ ≤ halfPow k := by
      rw [halfPow_eq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (block_walk_bound hd k)

private theorem all_walks_positive {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d b K : ℕ} {W : Site d → Ω → WalkData d} {p : Bool → ℝ}
    (hd : 0 < d) (hp : ∀ i, 0 < p i ∧ p i ≤ 1) (law : WalkLaw μ W p)
    (hb : ∀ i, 2 ≤ b * (p i / (2 * d))) (z : Site d) (hK : 4 ≤ K) :
    0 < μ {ω | (∀ (i : Bool) (a : Block d K), Hits W z i 0 (level a) (budget b d K) ω) ∧
      ∀ (n : ℕ) (i : Bool) (a : Block d (K + n)) (c : Block d (K + n + 1)),
        Hits W z i (level a) (level c) (budget b d (K + n)) ω} := by
  let A : Set Ω := {ω | ¬ ∀ (i : Bool) (a : Block d K),
    Hits W z i 0 (level a) (budget b d K) ω}
  let B (n : ℕ) : Set Ω := {ω | ¬ ∀ (i : Bool) (a : Block d (K + n)) (c : Block d (K + n + 1)),
    Hits W z i (level a) (level c) (budget b d (K + n)) ω}
  have hA : μ A ≤ halfPow K := by
    have hi : Function.Injective (fun s : Bool × Block d K =>
      (s.1, s.2, (0 : Block d (K + 1)))) := by
      intro x y h
      exact Prod.ext (congrArg (fun p : Bool × Block d K × Block d (K + 1) => p.1) h)
        (congrArg (fun p : Bool × Block d K × Block d (K + 1) => p.2.1) h)
    have hlen (a : Block d K) :
        (∑ j, (level a j - (0 : Fin d → ℕ) j)) ≤ lengthBound d K := by
      unfold lengthBound
      calc
        _ ≤ ∑ _j : Fin d, 2 ^ (K + 2) := Finset.sum_le_sum fun j _ =>
          (Nat.sub_le ..).trans ((level_lt a j).le.trans
            (Nat.pow_le_pow_right (by decide) (by omega)))
        _ = _ := by simp
    simpa [A, Prod.forall] using
      (walk_union_bound hd hp law hb z (ι := Bool × Block d K) Prod.fst (fun _ => 0)
        (fun s => level s.2) (fun _ _ => Nat.zero_le _) (fun s => hlen s.2)
        (Fintype.card_le_of_injective _ hi))
  have hB (n : ℕ) : μ (B n) ≤ halfPow (K + n) := by
    simpa [B, Prod.forall] using
      (walk_union_bound hd hp law hb z (ι := Bool × Block d (K + n) × Block d (K + n + 1))
        Prod.fst (fun s => level s.2.1) (fun s => level s.2.2)
        (fun s => level_le s.2.1 s.2.2) (fun s => path_length_bound s.2.1 s.2.2) le_rfl)
  let D : ℕ → Set Ω
    | 0 => A
    | n + 1 => B n
  let f : ℕ → ℝ≥0∞
    | 0 => halfPow K
    | n + 1 => halfPow (K + n)
  have hsum : ∑' n, f n < 1 := by
    rw [tsum_eq_zero_add' ENNReal.summable, show f 0 = halfPow K by rfl]
    change halfPow K + (∑' n, halfPow (K + n)) < 1
    rw [halfPow_sum]
    have h := halfPow_small hK
    calc
      _ ≤ 4 * halfPow K := by
        rw [show halfPow K + 2 * halfPow K = 3 * halfPow K by ring]
        gcongr
        norm_num
      _ < _ := h
  have hgood := positive_avoid (μ := μ) Set.univ D (by simp) f hsum (by
    intro n
    cases n with
    | zero => simpa [D, f] using hA
    | succ n => simpa [D, f] using hB n)
  refine hgood.trans_le (measure_mono ?_)
  intro ω h
  have hz : ∀ n, ω ∉ D n := by simpa using h
  exact ⟨Classical.not_not.mp (hz 0), fun n => Classical.not_not.mp (hz (n+1))⟩


private theorem all_counts_positive {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d b K : ℕ} {N : Site d → Ω → ℕ}
    (hN : ∀ x, Measurable (N x)) (hI : iIndepFun N μ)
    (hd : 0 < d) (hb : 1 < b) {z : Site d} (hz : z ≠ 0) (hK : 4 ≤ K)
    (hseed : ∀ i : Bool, 0 < μ {ω | budget b d K ≤ N (seed z i) ω})
    (δ : ℝ)
    (ht : ∀ k ≥ K, ∀ x, ENNReal.ofReal ((Real.log (budget b d k)) ^ (-δ)) ≤
      μ {ω | budget b d k ≤ N x ω})
    (hexp : ∀ k ≥ K, (k : ℝ) ≤ (Fintype.card (Block d k) : ℝ) *
      (Real.log (budget b d k)) ^ (-δ)) :
    0 < μ {ω | (∀ i : Bool, budget b d K ≤ N (seed z i) ω) ∧
      ∀ (n : ℕ) (i : Bool), ∃ a : Block d (K + n),
        budget b d (K + n) ≤ N (atBlock z i a) ω} := by
  let S : Set Ω := {ω | ∀ i : Bool, budget b d K ≤ N (seed z i) ω}
  let A (n : ℕ) (i : Bool) : Set Ω :=
    {ω | ∀ a : Block d (K + n), N (atBlock z i a) ω < budget b d (K + n)}
  let B (n : ℕ) : Set Ω := ⋃ i : Bool, A n i
  have hS : 0 < μ S := by
    have he : S = ⋂ i : Bool, N (seed z i) ⁻¹' Set.Ici (budget b d K) := by
      ext ω
      simp [S, Bool.forall_bool]
    have hEq := cylinders_univ (F := fun i : Bool => N (seed z i))
      (hI.precomp (seed_injective hz)) (fun _ => Set.Ici (budget b d K))
      (fun _ => measurableSet_Ici)
    rw [he, hEq]
    simp only [Fintype.prod_bool]
    exact pos_iff_ne_zero.mpr (mul_ne_zero (ne_of_gt (hseed true)) (ne_of_gt (hseed false)))
  have hA (n : ℕ) (i : Bool) : μ (S ∩ A n i) ≤ μ S * halfPow (K + n) := by
    have hk : K ≤ K + n := by omega
    rw [show μ (S ∩ A n i) = μ S * μ (A n i) from
      seed_block_independent hN hI hd hz i _ _]
    apply mul_le_mul_right
    have hn : (1 : ℝ) ≤ budget b d (K + n) := by
      exact_mod_cast (one_le_pow₀ (show 1 ≤ b by omega) (n := lengthBound d (K + n)))
    exact no_block_count hN hI z i _ _ (Real.rpow_nonneg (Real.log_nonneg hn) _) (ht _ hk) (hexp _ hk)
  have hB (n : ℕ) : μ (S ∩ B n) ≤ μ S * (2 * halfPow (K + n)) := by
    change μ (S ∩ ⋃ i : Bool, A n i) ≤ _
    rw [Set.inter_iUnion]
    simpa [mul_left_comm] using (finite_union_bound (fun i : Bool => S ∩ A n i) _ (hA n))
  have hsum : (∑' n, 2 * halfPow (K + n)) < 1 := by
    rw [ENNReal.tsum_mul_left, halfPow_sum, ← mul_assoc]
    norm_num
    exact halfPow_small hK
  have hgood := positive_avoid S B hS (fun n => 2 * halfPow (K + n)) hsum hB
  refine hgood.trans_le (measure_mono ?_)
  intro ω h
  refine ⟨h.1, ?_⟩
  intro n i
  have h' : ω ∉ A n i := fun ha => h.2 (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨i,ha⟩⟩)
  simpa [A, not_forall, not_lt] using h'


private theorem successful_blocks_coexist {Ω : Type*} {d b K : ℕ} {z : Site d}
    (hd : 0 < d) (hb : 1 < b) (hz : z ≠ 0) {N : Site d → ℕ}
    {W : Site d → Ω → WalkData d} {ω : Ω} {H : Site d → Option (ℕ × Bool)}
    (valid : ValidHistory z N (fun x => W x ω) H)
    (hseed : ∀ i : Bool, budget b d K ≤ N (seed z i))
    (hcount : ∀ (n : ℕ) (i : Bool), ∃ a : Block d (K + n),
      budget b d (K + n) ≤ N (atBlock z i a))
    (hfirst : ∀ (i : Bool) (a : Block d K), Hits W z i 0 (level a) (budget b d K) ω)
    (hwalk : ∀ (n : ℕ) (i : Bool) (a : Block d (K + n)) (c : Block d (K + n + 1)),
      Hits W z i (level a) (level c) (budget b d (K + n)) ω) :
    Coexists N H := by
  classical
  intro i
  choose a ha using fun n => hcount n i
  have hzero : orthant z i 0 = seed z i := by ext j; simp [orthant]
  have hreached : ∀ (n : ℕ) (c : Block d (K + n)),
      H (atBlock z i c) = some (∑ j, level c j, i) := by
    intro n
    induction n with
    | zero =>
      intro c
      obtain ⟨j, hj, hpos⟩ := hfirst i c
      have hbirth : H (orthant z i 0) = some (∑ j : Fin d, (0 : Fin d → ℕ) j, i) := by
        rw [hzero]
        simpa using valid.1 i
      exact follow_word valid hz (fun j => Nat.zero_le _) hbirth
        (by
          change j < N (orthant z i (0 : Fin d → ℕ))
          rw [hzero]
          exact hj.trans_le (hseed i)) hpos
    | succ n ihn =>
      intro c
      obtain ⟨j, hj, hpos⟩ := hwalk n i (a n) c
      exact follow_word valid hz (level_le (a n) c) (ihn (a n))
        (hj.trans_le (ha n)) hpos
  have hi : Function.Injective (fun n => atBlock z i (a n)) := by
    intro n m h
    by_contra h'
    have hnm := orthant_injective z i h
    rcases lt_or_gt_of_ne h' with hlt | hlt
    · exact level_ne hd (Nat.add_lt_add_left hlt K) (a n) (a m) hnm
    · exact level_ne hd (Nat.add_lt_add_left hlt K) (a m) (a n) hnm.symm
  refine (Set.infinite_range_of_injective hi).mono ?_
  rintro x ⟨n, rfl⟩
  have hM : 0 < budget b d (K + n) := pow_pos (by omega) _
  exact ⟨hM.trans_le (ha n), _, hreached n (a n)⟩

theorem coexistence : Conjecture := by
  intro d hd z hz p hp ΩC ΩW _ _ μC μW _ _ N W hN hI hident htail law H hist
  obtain ⟨δ, hδ₀, hδ, n₀, htail⟩ := htail
  let q : Bool → ℝ := fun i => p i / (2 * d)
  have hq (i) : 0 < q i := div_pos (hp i).1 (by positivity)
  obtain ⟨b, hb⟩ := exists_nat_ge (max 2 (max (2 / q false) (2 / q true)))
  have hb₁ : 1 < b := by
    have h₂ : (2 : ℝ) ≤ b := (le_max_left ..).trans hb
    exact_mod_cast h₂
  have hbq (i : Bool) : 2 ≤ (b : ℝ) * q i := by
    apply (div_le_iff₀ (hq i)).mp
    apply le_trans _ ((le_max_right ..).trans hb)
    cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  obtain ⟨K₀, h₀⟩ := Filter.eventually_atTop.1
    (eventually_budget_ge hb₁ hd n₀)
  obtain ⟨K₁, h₁⟩ := Filter.eventually_atTop.1
    (eventual_count_exponent hb₁ hd hδ)
  let K := max 4 (max K₀ K₁)
  have hK : 4 ≤ K := le_max_left _ _
  have ht (k) (hk : K ≤ k) (x : Site d) :
      ENNReal.ofReal ((Real.log (budget b d k)) ^ (-δ)) ≤
        μC {ω | budget b d k ≤ N x ω} := by
    have he := (hident x).measure_mem_eq
      (s := Set.Ici (budget b d k)) measurableSet_Ici
    rw [show μC {ω | budget b d k ≤ N x ω} =
      μC {ω | budget b d k ≤ N 0 ω} from he]
    exact htail _ (h₀ _ ((le_max_left ..).trans ((le_max_right ..).trans hk)))
  have hc (i) : 0 < μC {ω | budget b d K ≤ N (seed z i) ω} := by
    have hm : 1 < (budget b d K : ℝ) := by
      exact_mod_cast (one_lt_pow₀ hb₁ (show lengthBound d K ≠ 0 by
        unfold lengthBound
        positivity))
    have hl := Real.log_pos hm
    exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hl _)).trans_le (ht _ le_rfl _)
  have hC := all_counts_positive hN hI hd hb₁ hz hK hc δ ht (fun k hk =>
    h₁ k ((le_max_right ..).trans ((le_max_right ..).trans hk)))
  have hW := all_walks_positive hd hp law hbq z hK
  let SC : Set ΩC := {ω | (∀ i : Bool, budget b d K ≤ N (seed z i) ω) ∧
      ∀ (n : ℕ) (i : Bool), ∃ a : Block d (K + n),
        budget b d (K + n) ≤ N (atBlock z i a) ω}
  let SW : Set ΩW := {ω | (∀ (i : Bool) (a : Block d K), Hits W z i 0 (level a) (budget b d K) ω) ∧
      ∀ (n : ℕ) (i : Bool) (a : Block d (K + n)) (c : Block d (K + n + 1)),
        Hits W z i (level a) (level c) (budget b d (K + n)) ω}
  have hprod : 0 < (μC.prod μW) (SC ×ˢ SW) := by
    rw [Measure.prod_prod]
    exact pos_iff_ne_zero.mpr (mul_ne_zero (ne_of_gt hC) (ne_of_gt hW))
  refine hprod.trans_le (measure_mono ?_)
  intro ω h
  exact successful_blocks_coexist hd hb₁ hz (hist ω) h.1.1 h.1.2 h.2.1 h.2.2

end FrogCoexistence

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_01849.main :=
  FrogCoexistence.coexistence
