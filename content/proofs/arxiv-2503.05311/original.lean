import OMAStatements.S_arxiv_2503_05311

/-!
# A strictly balanced K2,3 counterexample to the mean-field assertion

Take p(n)=n^(-1/2) eventually, epsilon=1/16 and delta=127. Along n=s^96,
the unordered product entropy cost is at least320s^64 log s, while an
explicit disjoint-block common-neighborhood event has logarithmic cost
at most280s^64 log s. The asserted lower comparison requires300<=280.
All finite graph, infimum-nonemptiness and limit bridges are proved here.

The argument and all proof code are independently written. No external
large-deviation theorem or complete proof of this target is used.

Source/idea credits:
Anirban Basak and Shaibal Karmakar, Upper tail bounds for irregular graphs,
arXiv2503.05311v4, Conjecture1.10 and Section1.5,
https://doi.org/10.48550/arXiv.2503.05311 (preprint; refereed publication
not independently verified), for the common-neighborhood heuristic.
Asaf Cohen Antonir, Matan Harel, Frank Mousset and Wojciech Samotij,
Upper tails for irregular graphs beyond the mean-field regime,
arXiv2606.14564v1, Section1.2,
https://doi.org/10.48550/arXiv.2606.14564 (unrefereed preprint; no journal
publication verified), for the entropy mechanism. Its displayed dramatic
example is not strictly balanced. No novelty claim is made for the
general failure mechanism; the sharp product-weight argument here is new
code and an independently written specialization.

Canonical statement/definitions: @leyanpan, PR #128858. Model definitions
below reproduce that statement's definitions for definitional transport;
no proof of the target is taken from that source.
-/



/-!
Own auxiliary bounds for the prospective arxiv-2503.05311 refutation.
These are ingredients, NOT an OMA.solution/disproof. Source/idea credits
and the unproved root gates are in PROOF_SKETCH.md. No external Lean copied.
-/
namespace UpperTailResearch
open scoped BigOperators
open Finset

lemma min_cube_bound (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * min x y ^ 3 ≤ x ^ 2 * y + x * y ^ 2 := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]
    have hsq : x ^ 2 ≤ y ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h),
      mul_nonneg hx (sub_nonneg.mpr hsq)]
  · rw [min_eq_right h]
    have hsq : y ^ 2 ≤ x ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr h),
      mul_nonneg hy (sub_nonneg.mpr hsq)]

lemma offdiag_min_cube {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ)
    (hd : ∀ i, 0 ≤ d i) :
    (∑ i, ∑ j, if i = j then 0 else min (d i) (d j) ^ 3) ≤
      (∑ i, d i) ^ 3 / 4 := by
  classical
  let S := ∑ i, d i
  have hs : 0 ≤ S := sum_nonneg fun i _ => hd i
  have hi (i : ι) : d i ≤ S := single_le_sum (fun j _ => hd j) (mem_univ i)
  have hb (i : ι) : d i * (S - d i) ≤ S ^ 2 / 4 := by
    nlinarith [sq_nonneg (S - 2 * d i)]
  have hsum : (∑ i, d i ^ 2 * (S - d i)) ≤ S ^ 3 / 4 := by
    calc
      _ ≤ ∑ i, d i * (S ^ 2 / 4) := by
        apply sum_le_sum
        intro i _
        nlinarith [mul_le_mul_of_nonneg_left (hb i) (hd i)]
      _ = S ^ 3 / 4 := by rw [← sum_mul]; dsimp [S]; ring
  have cross : (∑ i, ∑ j, if i = j then 0 else d i ^ 2 * d j) =
      ∑ i, d i ^ 2 * (S - d i) := by
    apply sum_congr rfl
    intro i _
    have hj : (∑ j, if i = j then d i ^ 2 * d j else 0) = d i ^ 3 := by
      simp <;> ring
    have ht : (∑ j, d i ^ 2 * d j) = d i ^ 2 * S := by rw [mul_sum]
    have hh := sum_add_distrib (s := (univ : Finset ι))
      (f := fun j => if i = j then 0 else d i ^ 2 * d j)
      (g := fun j => if i = j then d i ^ 2 * d j else 0)
    have he : (∑ j, ((if i = j then 0 else d i ^ 2 * d j) +
        (if i = j then d i ^ 2 * d j else 0))) = ∑ j, d i ^ 2 * d j := by
      apply sum_congr rfl; intro j _; split_ifs <;> ring
    rw [he, hj, ht] at hh
    linarith
  have symm : (∑ i, ∑ j, if i = j then 0 else d i * d j ^ 2) =
      ∑ i, ∑ j, if i = j then 0 else d i ^ 2 * d j := by
    rw [sum_comm]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    by_cases h : i = j <;> simp [h, eq_comm, mul_comm]
  have hpoint : 2 * (∑ i, ∑ j, if i = j then 0 else min (d i) (d j) ^ 3) ≤
      (∑ i, ∑ j, if i = j then 0 else d i ^ 2 * d j) +
      (∑ i, ∑ j, if i = j then 0 else d i * d j ^ 2) := by
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_le_sum; intro i _
    apply sum_le_sum; intro j _
    by_cases h : i = j
    · simp [h]
    · simpa [h] using min_cube_bound (d i) (d j) (hd i) (hd j)
  rw [symm, cross] at hpoint
  dsimp [S] at *
  linarith

lemma young_cube (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 3 ≤ (17 / 16 : ℝ) * a ^ 3 + 275000 * b ^ 3 := by
  by_cases h : b ≤ a / 64
  · have hp : (a + b) ^ 3 ≤ (65 / 64 * a) ^ 3 := by gcongr; linarith
    have : 0 ≤ b ^ 3 := by positivity
    nlinarith [pow_nonneg ha 3]
  · have hp : (a + b) ^ 3 ≤ (65 * b) ^ 3 := by gcongr; linarith
    nlinarith [pow_nonneg ha 3, pow_nonneg hb 3]

end UpperTailResearch

namespace UpperTailResearch
open scoped BigOperators
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def degree (q : ι → ι → ℝ) (i : ι) : ℝ := ∑ j, q i j
noncomputable def energy (q : ι → ι → ℝ) : ℝ := ∑ i, ∑ j, q i j ^ 2
noncomputable def codegree (a b : ι → ι → ℝ) (i j : ι) : ℝ :=
  ∑ k, a i k * b j k

lemma energy_nonneg (q : ι → ι → ℝ) : 0 ≤ energy q :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma codegree_nonneg (a b : ι → ι → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (hb : ∀ i j, 0 ≤ b i j) (i j : ι) :
    0 ≤ codegree a b i j :=
  sum_nonneg fun k _ => mul_nonneg (ha i k) (hb j k)

lemma codegree_square_sum (a b : ι → ι → ℝ) :
    (∑ i, ∑ j, codegree a b i j ^ 2) ≤ energy a * energy b := by
  calc
    _ ≤ ∑ i, ∑ j, (∑ k, a i k ^ 2) * (∑ k, b j k ^ 2) := by
      apply sum_le_sum; intro i _
      apply sum_le_sum; intro j _
      exact sum_mul_sq_le_sq_mul_sq univ (a i) (b j)
    _ = _ := by
      rw [← sum_mul_sum]
      rfl

lemma codegree_le_degree (q : ι → ι → ℝ)
    (hq : ∀ i j, q i j ∈ Set.Icc 0 1) (i j : ι) :
    codegree q q i j ≤ min (degree q i) (degree q j) := by
  apply le_min
  · apply sum_le_sum; intro k _
    exact mul_le_of_le_one_right (hq i k).1 (hq j k).2
  · apply sum_le_sum; intro k _
    exact mul_le_of_le_one_left (hq j k).1 (hq i k).2

lemma degree_nonneg (q : ι → ι → ℝ) (hq : ∀ i j, 0 ≤ q i j) (i : ι) :
    0 ≤ degree q i := sum_nonneg fun j _ => hq i j

lemma codegree_cubic_split (q : ι → ι → ℝ)
    (hq : ∀ i j, q i j ∈ Set.Icc 0 1) (t : ℝ) (ht : 0 ≤ t) :
    (∑ i, ∑ j, if i = j then 0 else codegree q q i j ^ 3) ≤
      (∑ i, if t < degree q i then degree q i else 0) ^ 3 / 4 +
        t * energy q ^ 2 := by
  classical
  let d : ι → ℝ := fun i => if t < degree q i then degree q i else 0
  have hd : ∀ i, 0 ≤ d i := by
    intro i; dsimp [d]; split_ifs; exact degree_nonneg q (fun i j => (hq i j).1) i; rfl
  have hc i j := codegree_nonneg q q (fun i j => (hq i j).1) (fun i j => (hq i j).1) i j
  have hpoint (i j : ι) :
      (if i = j then 0 else codegree q q i j ^ 3) ≤
      (if i = j then 0 else min (d i) (d j) ^ 3) + t * codegree q q i j ^ 2 := by
    by_cases hij : i = j
    · simp only [if_pos hij, zero_add]; positivity
    simp only [if_neg hij]
    by_cases hi : t < degree q i
    · by_cases hj : t < degree q j
      · have hm := codegree_le_degree q hq i j
        have hp : codegree q q i j ^ 3 ≤ min (degree q i) (degree q j) ^ 3 := by
          gcongr
          exact hc i j
        simpa [d, hi, hj] using hp.trans (le_add_of_nonneg_right (mul_nonneg ht (sq_nonneg _)))
      · have hm := (codegree_le_degree q hq i j).trans (min_le_right _ _)
        have hl : codegree q q i j ≤ t := le_trans hm (le_of_not_gt hj)
        have hp := mul_le_mul_of_nonneg_right hl (sq_nonneg (codegree q q i j))
        have hm0 : min (d i) (d j) = 0 := by simp [d, hi, hj, degree_nonneg q (fun i j => (hq i j).1) i]
        rw [hm0]; nlinarith
    · have hm := (codegree_le_degree q hq i j).trans (min_le_left _ _)
      have hl : codegree q q i j ≤ t := le_trans hm (le_of_not_gt hi)
      have hp := mul_le_mul_of_nonneg_right hl (sq_nonneg (codegree q q i j))
      have hm0 : min (d i) (d j) = 0 := by simp [d, hi, hd j]
      rw [hm0]; nlinarith
  calc
    _ ≤ ∑ i, ∑ j, ((if i = j then 0 else min (d i) (d j) ^ 3) +
        t * codegree q q i j ^ 2) := sum_le_sum fun i _ => sum_le_sum fun j _ => hpoint i j
    _ = (∑ i, ∑ j, if i = j then 0 else min (d i) (d j) ^ 3) +
        t * ∑ i, ∑ j, codegree q q i j ^ 2 := by simp only [sum_add_distrib, mul_sum]
    _ ≤ (∑ i, d i) ^ 3 / 4 + t * energy q ^ 2 := by
      apply add_le_add (offdiag_min_cube d hd)
      exact mul_le_mul_of_nonneg_left (by simpa [pow_two] using codegree_square_sum q q) ht
    _ = _ := rfl

end UpperTailResearch

namespace UpperTailResearch
open scoped BigOperators
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma hub_degree_budget (q : ι → ι → ℝ) (h : Finset ι)
    (hq : ∀ i j, q i j ∈ Set.Icc 0 1) (hs : ∀ i j, q i j = q j i) :
    (∑ i ∈ h, degree q i) ≤ (∑ i, degree q i) / 2 + (h.card : ℝ)^2 / 2 := by
  have hfirst : (∑ i, ∑ j, if i ∈ h then q i j else 0) = ∑ i ∈ h, degree q i := by
    calc
      _ = ∑ i, if i ∈ h then degree q i else 0 := by
        apply sum_congr rfl; intro i _
        by_cases hi : i ∈ h <;> simp [hi, degree]
      _ = _ := by simp [← sum_filter]
  have hsecond : (∑ i, ∑ j, if j ∈ h then q i j else 0) = ∑ i ∈ h, degree q i := by
    rw [sum_comm]
    convert hfirst using 1
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    by_cases hi : i ∈ h <;> simp [hi, hs i j]
  have hinternal : (∑ i, ∑ j, if i ∈ h ∧ j ∈ h then q i j else 0) ≤ (h.card : ℝ)^2 := by
    calc
      _ ≤ ∑ i, ∑ j, if i ∈ h ∧ j ∈ h then (1 : ℝ) else 0 := by
        apply sum_le_sum; intro i _
        apply sum_le_sum; intro j _
        split_ifs; exact (hq i j).2; rfl
      _ = _ := by
        have he (i : ι) : (∑ j, if i ∈ h ∧ j ∈ h then (1 : ℝ) else 0) =
            if i ∈ h then (h.card : ℝ) else 0 := by
          by_cases hi : i ∈ h <;> simp [hi]
        simp_rw [he]
        simp [← sum_filter, pow_two]
  have hp (i j : ι) : (if i ∈ h then q i j else 0) + (if j ∈ h then q i j else 0) ≤
      q i j + (if i ∈ h ∧ j ∈ h then q i j else 0) := by
    by_cases hi : i ∈ h <;> by_cases hj : j ∈ h <;> simp [hi, hj] <;> linarith [(hq i j).1]
  have hh := sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) =>
    sum_le_sum fun j (_ : j ∈ (univ : Finset ι)) => hp i j
  simp only [sum_add_distrib] at hh
  rw [hfirst, hsecond] at hh
  change (∑ i ∈ h, degree q i) + (∑ i ∈ h, degree q i) ≤
    (∑ i, degree q i) + _ at hh
  linarith

lemma high_degree_card (q : ι → ι → ℝ) (t : ℝ)
    (hq : ∀ i j, 0 ≤ q i j) :
    ((univ.filter (fun i => t < degree q i)).card : ℝ) * t ≤ ∑ i, degree q i := by
  let h := univ.filter (fun i => t < degree q i)
  calc
    _ = ∑ i ∈ h, t := by simp [h]
    _ ≤ ∑ i ∈ h, degree q i := by
      apply sum_le_sum; intro i hi
      exact (mem_filter.mp hi).2.le
    _ ≤ ∑ i, degree q i := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => degree_nonneg q hq i

end UpperTailResearch

namespace UpperTailResearch
open scoped BigOperators
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma degree_square_sum (q : ι → ι → ℝ) :
    (∑ i, degree q i ^ 2) ≤ (Fintype.card ι : ℝ) * energy q := by
  calc
    _ ≤ ∑ i, (Fintype.card ι : ℝ) * (∑ j, q i j ^ 2) := by
      apply sum_le_sum; intro i _
      simpa [degree] using sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1 : ℝ)) (q i)
    _ = _ := by rw [← mul_sum]; rfl

lemma sum_degree_bound (q : ι → ι → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (F : ℝ) (hF : 0 ≤ F) (he : energy q ≤ F ^ 2) :
    (∑ i, degree q i) ≤ (Fintype.card ι : ℝ) * F := by
  have hcs : (∑ i, degree q i)^2 ≤ (Fintype.card ι : ℝ) * ∑ i, degree q i ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1 : ℝ)) (degree q)
  have hd := degree_square_sum q
  have hn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hle := mul_le_mul_of_nonneg_left he hn
  have hle' := mul_le_mul_of_nonneg_left (le_trans hd hle) hn
  have hm : 0 ≤ (Fintype.card ι : ℝ) * F := mul_nonneg hn hF
  nlinarith

lemma bilinear_bound (q : ι → ι → ℝ) (x : ι → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (hx : ∀ i, 0 ≤ x i)
    (F : ℝ) (hF : 0 ≤ F) (he : energy q ≤ F ^ 2) :
    (∑ i, ∑ j, q i j * x i * x j) ≤ F * ∑ i, x i ^ 2 := by
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (ι × ι))
    (fun ij => q ij.1 ij.2) (fun ij => x ij.1 * x ij.2)
  simp only [Fintype.sum_prod_type] at hcs
  have hxsum : (∑ i, ∑ j, (x i * x j)^2) = (∑ i, x i ^ 2)^2 := by
    simp only [mul_pow]
    rw [← sum_mul_sum]
    ring
  rw [hxsum] at hcs
  have hle := mul_le_mul_of_nonneg_right he (sq_nonneg (∑ i, x i ^ 2))
  have hp : 0 ≤ F * ∑ i, x i ^ 2 := mul_nonneg hF (sum_nonneg fun i _ => sq_nonneg _)
  have hid : (∑ i, ∑ j, q i j * (x i * x j)) = ∑ i, ∑ j, q i j * x i * x j := by
    simp only [mul_assoc]
  rw [hid] at hcs
  dsimp [energy] at he
  nlinarith

lemma sum_codegree_row (q : ι → ι → ℝ) (hs : ∀ i j, q i j = q j i) (i : ι) :
    (∑ j, codegree q q i j) = ∑ k, q i k * degree q k := by
  simp only [codegree]
  rw [sum_comm]
  apply sum_congr rfl; intro k _
  rw [← mul_sum]
  congr 1
  apply sum_congr rfl; intro j _
  exact hs j k

lemma sum_codegree (q : ι → ι → ℝ) (hs : ∀ i j, q i j = q j i) :
    (∑ i, ∑ j, codegree q q i j) = ∑ i, degree q i ^ 2 := by
  simp_rw [sum_codegree_row q hs]
  rw [sum_comm]
  apply sum_congr rfl; intro j _
  rw [← sum_mul]
  have hh : (∑ i, q i j) = degree q j := by
    apply sum_congr rfl; intro i _; exact hs i j
  rw [hh]; ring

lemma mixed_degree_codegree (q : ι → ι → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (hs : ∀ i j, q i j = q j i)
    (F D : ℝ) (hF : 0 ≤ F) (hD : 0 ≤ D) (he : energy q ≤ F ^ 2)
    (hd : ∀ i, degree q i ≤ D) :
    (∑ i, ∑ j, degree q i ^ 2 * codegree q q i j) ≤
      D * F * ∑ i, degree q i ^ 2 := by
  have hdn := degree_nonneg q hq
  have hc := codegree_nonneg q q hq hq
  have hp (i j : ι) : degree q i ^ 2 * codegree q q i j ≤
      D * (degree q i * codegree q q i j) := by
    have hh := mul_le_mul_of_nonneg_right (hd i) (mul_nonneg (hdn i) (hc i j))
    nlinarith
  have hh := sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) =>
    sum_le_sum fun j (_ : j ∈ (univ : Finset ι)) => hp i j
  have hid : (∑ i, ∑ j, D * (degree q i * codegree q q i j)) =
      D * ∑ i, ∑ j, q i j * degree q i * degree q j := by
    rw [mul_sum]
    apply sum_congr rfl; intro i _
    rw [← mul_sum, ← mul_sum, sum_codegree_row q hs, mul_sum, mul_sum]
    rw [mul_sum]
    apply sum_congr rfl; intro j _; ring
  rw [hid] at hh
  have hb := mul_le_mul_of_nonneg_left (bilinear_bound q (degree q) hq hdn F hF he) hD
  nlinarith

end UpperTailResearch

namespace UpperTailResearch
open scoped BigOperators
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def background (q : ι → ι → ℝ) (p : ℝ) (i j : ι) : ℝ :=
  p * (degree q i + degree q j)

lemma codegree_symm (q : ι → ι → ℝ) (i j : ι) :
    codegree q q i j = codegree q q j i := by
  apply sum_congr rfl; intro k _; ring

lemma sum_background (q : ι → ι → ℝ) (p : ℝ) :
    (∑ i, ∑ j, background q p i j) =
      2 * p * (Fintype.card ι : ℝ) * ∑ i, degree q i := by
  simp_rw [background, mul_add, sum_add_distrib, ← mul_sum]
  simp only [sum_const, nsmul_eq_mul, card_univ, ← sum_mul, ← mul_sum]
  ring

lemma background_nonneg (q : ι → ι → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (p : ℝ) (hp : 0 ≤ p) (i j : ι) : 0 ≤ background q p i j :=
  mul_nonneg hp (add_nonneg (degree_nonneg q hq i) (degree_nonneg q hq j))

lemma background_le (q : ι → ι → ℝ) (p D : ℝ) (hp : 0 ≤ p)
    (hd : ∀ i, degree q i ≤ D) (i j : ι) : background q p i j ≤ 2*p*D := by
  dsimp [background]
  nlinarith [mul_le_mul_of_nonneg_left (hd i) hp, mul_le_mul_of_nonneg_left (hd j) hp]

lemma background_square_point (q : ι → ι → ℝ) (p : ℝ) (i j : ι) :
    background q p i j ^ 2 ≤ 2*p^2*(degree q i^2+degree q j^2) := by
  have hh := mul_nonneg (sq_nonneg p) (sq_nonneg (degree q i-degree q j))
  dsimp [background]; nlinarith

lemma sum_background_square (q : ι → ι → ℝ) (p : ℝ) :
    (∑ i, ∑ j, background q p i j ^ 2) ≤
      4*p^2*(Fintype.card ι : ℝ)*∑ i, degree q i^2 := by
  calc
    _ ≤ ∑ i, ∑ j, 2*p^2*(degree q i^2+degree q j^2) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => background_square_point q p i j
    _ = _ := by
      simp_rw [mul_add, sum_add_distrib, ← mul_sum]
      simp only [sum_const, nsmul_eq_mul, card_univ, ← sum_mul, ← mul_sum]
      ring

lemma sum_second_codegree (q : ι → ι → ℝ) (a : ι → ℝ) :
    (∑ i, ∑ j, a j * codegree q q i j) = ∑ i, ∑ j, a i * codegree q q i j := by
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  rw [codegree_symm q j i]

lemma sum_background_square_codegree (q : ι → ι → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (hs : ∀ i j, q i j = q j i)
    (p F D : ℝ) (hF : 0 ≤ F) (hD : 0 ≤ D) (he : energy q ≤ F^2)
    (hd : ∀ i, degree q i ≤ D) :
    (∑ i, ∑ j, background q p i j ^ 2 * codegree q q i j) ≤
      4*p^2*D*F*∑ i, degree q i^2 := by
  have hc := codegree_nonneg q q hq hq
  have hp := sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) =>
    sum_le_sum fun j (_ : j ∈ (univ : Finset ι)) =>
      mul_le_mul_of_nonneg_right (background_square_point q p i j) (hc i j)
  have hid : (∑ i, ∑ j, 2*p^2*(degree q i^2+degree q j^2) * codegree q q i j) =
      4*p^2*∑ i, ∑ j, degree q i^2*codegree q q i j := by
    have hid' : (∑ i, ∑ j, 2*p^2*(degree q i^2+degree q j^2) * codegree q q i j) =
        2*p^2*((∑ i, ∑ j, degree q i^2*codegree q q i j)+
          (∑ i, ∑ j, degree q j^2*codegree q q i j)) := by
      simp only [mul_add, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
    rw [hid', sum_second_codegree q (fun i => degree q i^2)]
    ring
  rw [hid] at hp
  have hb := mul_le_mul_of_nonneg_left
    (mixed_degree_codegree q hq hs F D hF hD he hd) (by positivity : 0 ≤ 4*p^2)
  nlinarith

end UpperTailResearch


namespace UpperTailResearch
noncomputable def entropy (p q : ℝ) : ℝ :=
  q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p))

lemma mul_log_ratio_lower (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
    x - y ≤ x * Real.log (x / y) := by
  by_cases h : x = 0
  · simp [h]; positivity
  have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
  have hl := Real.log_le_sub_one_of_pos (div_pos hy hx')
  have hid : Real.log (y / x) = -Real.log (x / y) := by
    rw [Real.log_div (ne_of_gt hy) h, Real.log_div h (ne_of_gt hy)]; ring
  rw [hid] at hl
  have hm := mul_le_mul_of_nonneg_left hl hx
  have he : x * (y / x - 1) = y - x := by field_simp <;> ring
  rw [he] at hm
  linarith

lemma entropy_nonneg (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Icc 0 1) :
    0 ≤ entropy p q := by
  have h1 := mul_log_ratio_lower q p hq.1 hp.1
  have h2 := mul_log_ratio_lower (1-q) (1-p) (by linarith [hq.2]) (by linarith [hp.2])
  dsimp [entropy]; linarith

@[simp] lemma entropy_self (p : ℝ) : entropy p p = 0 := by
  by_cases hp : p = 0
  · simp [entropy, hp]
  by_cases hp' : p = 1
  · simp [entropy, hp']
  simp [entropy, hp, sub_ne_zero.mpr (Ne.symm hp')]

lemma entropy_lower_linear (p q : ℝ) (hp : p ∈ Set.Ioo 0 1)
    (hq : q ∈ Set.Icc 0 1) :
    q * Real.log (q / p) - q ≤ entropy p q := by
  have h := mul_log_ratio_lower (1-q) (1-p) (by linarith [hq.2]) (by linarith [hp.2])
  dsimp [entropy]; linarith [hp.1]

lemma entropy_max (p q : ℝ) (hp : p ∈ Set.Ioo 0 1)
    (hq : q ∈ Set.Icc 0 1) : entropy p (max p q) ≤ entropy p q := by
  rcases le_total p q with h | h
  · simp [max_eq_right h]
  · simpa [max_eq_left h] using entropy_nonneg p q hp hq

lemma log_taylor_lower (x : ℝ) (hx : 0 < x) (hx' : x ≤ 1) :
    (1-x)^2 / 2 ≤ -Real.log x + x - 1 := by
  let f : ℝ → ℝ := fun t => -Real.log t + t - 1 - (1-t)^2/2
  have hder (t : ℝ) (ht : 0 < t) :
      HasDerivAt f (-1/t+1+(1-t)) t := by
    dsimp [f]
    convert! (((((Real.hasDerivAt_log (ne_of_gt ht)).neg.add (hasDerivAt_id t)).sub_const 1).sub
      ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).pow 2).div_const 2))) using 1 <;> (try dsimp) <;> ring
  have hc : ContinuousOn f (Set.Icc x 1) := by
    intro t ht
    exact (hder t (lt_of_lt_of_le hx ht.1)).continuousAt.continuousWithinAt
  have hm : AntitoneOn f (Set.Icc x 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc x 1) hc
    · intro t ht
      exact (hder t (lt_of_lt_of_le hx (Set.mem_Icc.mp (interior_subset ht)).1)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hp : 0 < t := lt_of_lt_of_le hx (Set.mem_Icc.mp (interior_subset ht)).1
      rw [(hder t hp).deriv]
      have hn : 0 ≤ (t-1)^2 := sq_nonneg (t-1)
      have he : -1/t+1+(1-t) = -(t-1)^2/t := by field_simp <;> ring
      rw [he]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn) (le_of_lt hp)
  have hh := hm ⟨le_refl x, hx'⟩ ⟨hx', le_refl 1⟩ hx'
  dsimp [f] at hh
  simp only [Real.log_one] at hh
  linarith

lemma entropy_lower_quadratic (p q : ℝ) (hp : p ∈ Set.Ioo 0 1)
    (hq : q ∈ Set.Icc p 1) : (q-p)^2 / (2*q) ≤ entropy p q := by
  have hq' : 0 < q := lt_of_lt_of_le hp.1 hq.1
  have h1 := mul_log_ratio_lower (1-q) (1-p) (by linarith [hq.2]) (by linarith [hp.2])
  have h2 := log_taylor_lower (p/q) (div_pos hp.1 hq') ((div_le_one hq').mpr hq.1)
  have hid : Real.log (p/q) = -Real.log (q/p) := by
    rw [Real.log_div (ne_of_gt hp.1) (ne_of_gt hq'), Real.log_div (ne_of_gt hq') (ne_of_gt hp.1)]; ring
  rw [hid] at h2
  have hm := mul_le_mul_of_nonneg_left h2 (le_of_lt hq')
  have he1 : q * ((1-p/q)^2/2) = (q-p)^2/(2*q) := by field_simp <;> ring
  have he2 : q * (Real.log (q/p) + p/q - 1) = q*Real.log (q/p)+p-q := by field_simp <;> ring
  simp only [neg_neg] at hm
  rw [he1, he2] at hm
  dsimp [entropy]; linarith

end UpperTailResearch


namespace UpperTailResearch
open Finset
open scoped BigOperators

def K23 : SimpleGraph (Fin 5) where
  Adj i j := (i.val < 2 ∧ 2 ≤ j.val) ∨ (j.val < 2 ∧ 2 ≤ i.val)
  symm := ⟨by intro i j; tauto⟩
  loopless := ⟨by intro i; simp⟩

instance : DecidableRel K23.Adj := fun i j => inferInstanceAs
  (Decidable ((i.val < 2 ∧ 2 ≤ j.val) ∨ (j.val < 2 ∧ 2 ≤ i.val)))

def sixEdges : Finset (Sym2 (Fin 5)) :=
  {s(0,2),s(0,3),s(0,4),s(1,2),s(1,3),s(1,4)}

lemma sixEdges_card : sixEdges.card=6 := by decide

lemma K23_edges : K23.edgeSet = (sixEdges : Set (Sym2 (Fin 5))) := by
  ext e
  induction e using Sym2.ind with
  | _ i j => fin_cases i <;> fin_cases j <;> decide

lemma K23_edge_count : K23.edgeSet.ncard = 6 := by
  rw [K23_edges, Set.ncard_coe_finset]
  decide

lemma K23_max_degree : K23.maxDegree = 3 := by decide

def edgeList : List (Sym2 (Fin 5)) :=
  [s(0,2),s(0,3),s(0,4),s(1,2),s(1,3),s(1,4)]

def balanceCheck : Bool :=
  (List.finRange 5).sublists.all fun U => edgeList.sublists.all fun E =>
    decide (U.toFinset.Nonempty → (U.toFinset ≠ univ ∨ E.toFinset ≠ sixEdges) →
      (∀ e ∈ E.toFinset, ∀ v ∈ e, v ∈ U.toFinset) →
        5 * E.toFinset.card < 6 * U.toFinset.card)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma balanceCheck_true : balanceCheck = true := by decide

lemma finite_balance :
    ∀ U ∈ (univ : Finset (Fin 5)).powerset,
    ∀ E ∈ sixEdges.powerset,
      U.Nonempty → (U ≠ univ ∨ E ≠ sixEdges) →
      (∀ e ∈ E, ∀ v ∈ e, v ∈ U) → 5 * E.card < 6 * U.card := by
  intro U hU E hE
  let ul := (List.finRange 5).filter (fun v => v ∈ U)
  let el := edgeList.filter (fun e => e ∈ E)
  have hu : ul.toFinset = U := by ext v; simp [ul]
  have hel : el.toFinset = E := by
    ext e
    have hh : e ∈ E → e ∈ sixEdges := fun he => mem_powerset.mp hE he
    simpa [el, edgeList, sixEdges] using (and_iff_right_of_imp hh)
  have hul : ul ∈ (List.finRange 5).sublists := List.mem_sublists.mpr (by exact List.filter_sublist)
  have hel' : el ∈ edgeList.sublists := List.mem_sublists.mpr (by exact List.filter_sublist)
  have h1 := List.all_eq_true.mp balanceCheck_true ul hul
  have h2 := List.all_eq_true.mp h1 el hel'
  have hh := of_decide_eq_true h2
  simpa only [hu, hel] using hh

lemma K23_strict_balance : ∀ J : K23.Subgraph,
    J < ⊤ → J.verts.Nonempty →
      J.edgeSet.ncard * 5 < K23.edgeSet.ncard * J.verts.ncard := by
  classical
  intro J hJ hne
  let U := J.verts.toFinset
  let E := J.edgeSet.toFinset
  have hE : E ⊆ sixEdges := by
    intro e he
    have he' : e ∈ J.edgeSet := Set.mem_toFinset.mp he
    have hh : e ∈ K23.edgeSet := J.edgeSet_subset he'
    simpa only [K23_edges, Finset.mem_coe] using hh
  have hends : ∀ e ∈ E, ∀ v ∈ e, v ∈ U := by
    intro e he v hv
    have he' : e ∈ J.edgeSet := Set.mem_toFinset.mp he
    apply Set.mem_toFinset.mpr
    exact J.mem_verts_of_mem_edge he' hv
  have hproper : U ≠ univ ∨ E ≠ sixEdges := by
    by_contra h
    push_neg at h
    have hv : J.verts = Set.univ := by
      calc
        J.verts = (U : Set (Fin 5)) := (Set.coe_toFinset _).symm
        _ = Set.univ := by rw [h.1]; simp
    have he : J.edgeSet = K23.edgeSet := by
      rw [K23_edges]
      calc
        J.edgeSet = (E : Set (Sym2 (Fin 5))) := (Set.coe_toFinset _).symm
        _ = (sixEdges : Set (Sym2 (Fin 5))) := congrArg
          (fun F : Finset (Sym2 (Fin 5)) => (F : Set (Sym2 (Fin 5)))) h.2
    have ht : J = ⊤ := SimpleGraph.Subgraph.ext hv (by
      funext v w
      exact congrArg (fun S : Set (Sym2 (Fin 5)) => s(v,w) ∈ S) he)
    exact hJ.ne ht
  have h := finite_balance U (mem_powerset.mpr (subset_univ _)) E
    (mem_powerset.mpr hE) (Set.toFinset_nonempty.mpr hne) hproper hends
  rw [K23_edge_count]
  have hu : U.card = J.verts.ncard := (Set.ncard_eq_toFinset_card' _).symm
  have he : E.card = J.edgeSet.ncard := (Set.ncard_eq_toFinset_card' _).symm
  rw [hu, he] at h
  omega

end UpperTailResearch

namespace UpperTailResearch
open scoped BigOperators
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def matrixCost (p : ℝ) (q : ι → ι → ℝ) : ℝ :=
  (∑ i, ∑ j, if i = j then 0 else entropy p (q i j)) / 2
noncomputable def mass (q : ι → ι → ℝ) : ℝ := (∑ i, degree q i) / 2
noncomputable def cut (q : ι → ι → ℝ) (t : ℝ) (i j : ι) : ℝ :=
  if t ≤ q i j then q i j else 0
noncomputable def low (q : ι → ι → ℝ) (p t : ℝ) (i j : ι) : ℝ :=
  if t ≤ q i j then 0 else max (q i j-p) 0

lemma cut_nonneg (q : ι → ι → ℝ) (hq : ∀ i j, 0 ≤ q i j) (t : ℝ) (i j : ι) :
    0 ≤ cut q t i j := by
  dsimp [cut]; split_ifs
  · exact hq i j
  · rfl
lemma low_nonneg (q : ι → ι → ℝ) (p t : ℝ) (i j : ι) :
    0 ≤ low q p t i j := by dsimp [low]; split_ifs <;> positivity

lemma cut_low_disjoint (q : ι → ι → ℝ) (p t : ℝ) (i j : ι) :
    cut q t i j * low q p t i j = 0 := by
  dsimp [cut, low]; split_ifs <;> ring

lemma cut_low_le (q : ι → ι → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (p t : ℝ) (hp : 0 ≤ p) (i j : ι) :
    cut q t i j + low q p t i j ≤ q i j := by
  dsimp [cut, low]; split_ifs
  · simp
  · have hh : max (q i j-p) 0 ≤ q i j := max_le (by linarith) (hq i j)
    simpa using hh

lemma dominated_by_background (q : ι → ι → ℝ) (p t : ℝ) (hp : 0 ≤ p) (i j : ι) :
    q i j ≤ p + (cut q t i j + low q p t i j) := by
  dsimp [cut, low]; split_ifs
  · linarith
  · have hh := le_max_left (q i j-p) 0; linarith

lemma matrixCost_nonneg (p : ℝ) (q : ι → ι → ℝ)
    (hp : p ∈ Set.Ioo 0 1) (hq : ∀ i j, q i j ∈ Set.Icc 0 1) :
    0 ≤ matrixCost p q := by
  apply div_nonneg _ (by norm_num)
  apply sum_nonneg; intro i _
  apply sum_nonneg; intro j _
  split_ifs; rfl; exact entropy_nonneg p (q i j) hp (hq i j)

lemma cutoff_mass_cost (p t : ℝ) (q : ι → ι → ℝ)
    (hp : p ∈ Set.Ioo 0 1) (ht : 0 < t)
    (hq : ∀ i j, q i j ∈ Set.Icc 0 1) (hdiag : ∀ i, q i i = 0) :
    (Real.log (t/p)-1) * mass (cut q t) ≤ matrixCost p q := by
  have hpoint (i j : ι) :
      (Real.log (t/p)-1)*cut q t i j ≤ if i=j then 0 else entropy p (q i j) := by
    by_cases hij : i=j
    · subst j; simp [cut, hdiag i, not_le.mpr ht]
    simp only [if_neg hij]
    dsimp [cut]
    split_ifs with h
    · have hq0 : 0 < q i j := lt_of_lt_of_le ht h
      have hl : Real.log (t/p) ≤ Real.log (q i j/p) :=
        Real.log_le_log (div_pos ht hp.1) (div_le_div_of_nonneg_right h hp.1.le)
      have hm := mul_le_mul_of_nonneg_left hl (hq i j).1
      have he := entropy_lower_linear p (q i j) hp (hq i j)
      nlinarith
    · simpa using entropy_nonneg p (q i j) hp (hq i j)
  have hh := sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) =>
    sum_le_sum fun j (_ : j ∈ (univ : Finset ι)) => hpoint i j
  simp only [← mul_sum] at hh
  dsimp [mass, degree, matrixCost]
  linarith

lemma low_energy_cost (p t : ℝ) (q : ι → ι → ℝ)
    (hp : p ∈ Set.Ioo 0 1) (ht : 0 ≤ t)
    (hq : ∀ i j, q i j ∈ Set.Icc 0 1) (hdiag : ∀ i, q i i = 0) :
    energy (low q p t) ≤ 4*t*matrixCost p q := by
  have hpoint (i j : ι) :
      low q p t i j ^ 2 ≤ 2*t*(if i=j then 0 else entropy p (q i j)) := by
    have he0 := entropy_nonneg p (q i j) hp (hq i j)
    by_cases hij : i=j
    · subst j
      simp [low, hdiag i, max_eq_right (by linarith [hp.1] : -p ≤ 0)]
    simp only [if_neg hij]
    dsimp [low]
    split_ifs with h
    · nlinarith [mul_nonneg ht he0]
    by_cases hqp : q i j ≤ p
    · rw [max_eq_right (by linarith)]
      nlinarith [mul_nonneg ht he0]
    have hpos : 0 < q i j := lt_trans hp.1 (lt_of_not_ge hqp)
    have he := entropy_lower_quadratic p (q i j) hp ⟨le_of_lt (lt_of_not_ge hqp), (hq i j).2⟩
    have hm := (div_le_iff₀ (by positivity : 0 < 2*q i j)).mp he
    have hh := mul_le_mul_of_nonneg_right (le_of_not_ge h)
      (entropy_nonneg p (q i j) hp (hq i j))
    rw [max_eq_left (by linarith)]
    nlinarith
  have hh := sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) =>
    sum_le_sum fun j (_ : j ∈ (univ : Finset ι)) => hpoint i j
  simp only [← mul_sum] at hh
  dsimp [energy, matrixCost]
  nlinarith

lemma cut_energy_mass (q : ι → ι → ℝ) (t : ℝ)
    (hq : ∀ i j, q i j ∈ Set.Icc 0 1) : energy (cut q t) ≤ 2*mass (cut q t) := by
  have hh (i j : ι) : cut q t i j ^ 2 ≤ cut q t i j := by
    dsimp [cut]; split_ifs
    · nlinarith [mul_nonneg (hq i j).1 (sub_nonneg.mpr (hq i j).2)]
    · simp
  have h := sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) =>
    sum_le_sum fun j (_ : j ∈ (univ : Finset ι)) => hh i j
  dsimp [energy, mass, degree]; linarith

lemma energy_cut_add_low (q : ι → ι → ℝ) (p t : ℝ) :
    energy (fun i j => cut q t i j + low q p t i j) =
      energy (cut q t) + energy (low q p t) := by
  simp only [energy, ← sum_add_distrib]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  nlinarith [cut_low_disjoint q p t i j]

lemma row_cut_budget (q : ι → ι → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hq : ∀ i j, 0 ≤ q i j) (i : ι) :
    degree q i ≤ 2*mass (cut q t)+(Fintype.card ι : ℝ)*t := by
  have hp (j : ι) : q i j ≤ cut q t i j+t := by
    dsimp [cut]; split_ifs with h <;> linarith
  have hh := sum_le_sum fun j (_ : j ∈ (univ : Finset ι)) => hp j
  have hrow : degree (cut q t) i ≤ ∑ j, degree (cut q t) j :=
    single_le_sum (fun j _ => degree_nonneg (cut q t) (cut_nonneg q hq t) j) (mem_univ i)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at hh
  dsimp [mass, degree] at *
  linarith

end UpperTailResearch

namespace UpperTailResearch
open scoped BigOperators
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma energy_add_three (a b c : ι → ι → ℝ) :
    energy (fun i j => a i j+b i j+c i j) ≤ 3*(energy a+energy b+energy c) := by
  have hp (i j : ι) : (a i j+b i j+c i j)^2 ≤
      3*(a i j^2+b i j^2+c i j^2) := by
    nlinarith [sq_nonneg (a i j-b i j), sq_nonneg (a i j-c i j), sq_nonneg (b i j-c i j)]
  have hh := sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) =>
    sum_le_sum fun j (_ : j ∈ (univ : Finset ι)) => hp i j
  simpa only [energy, mul_add, sum_add_distrib, mul_sum] using hh

lemma entry_square_le_energy (q : ι → ι → ℝ) (i j : ι) : q i j^2 ≤ energy q := by
  apply le_trans (single_le_sum (fun k _ => sq_nonneg (q i k)) (mem_univ j))
  exact single_le_sum (fun k _ => sum_nonneg fun l _ => sq_nonneg (q k l)) (mem_univ i)

lemma third_moment_energy (q : ι → ι → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (K : ℝ) (hK : 0 ≤ K) (he : energy q ≤ K^2) :
    (∑ i, ∑ j, q i j^3) ≤ K^3 := by
  have hp (i j : ι) : q i j ≤ K := by
    have hh := le_trans (entry_square_le_energy q i j) he
    nlinarith [hq i j]
  calc
    _ ≤ ∑ i, ∑ j, K*q i j^2 := by
      apply sum_le_sum; intro i _
      apply sum_le_sum; intro j _
      have hh := mul_le_mul_of_nonneg_right (hp i j) (sq_nonneg (q i j))
      nlinarith
    _ = K*energy q := by simp only [energy, mul_sum]
    _ ≤ K^3 := by nlinarith [mul_le_mul_of_nonneg_left he hK]

lemma codegree_add (a b : ι → ι → ℝ) (i j : ι) :
    codegree (fun i j => a i j+b i j) (fun i j => a i j+b i j) i j =
      codegree a a i j+codegree a b i j+codegree b a i j+codegree b b i j := by
  simp only [codegree, add_mul, mul_add, sum_add_distrib]
  ring

lemma cross_energy (a b : ι → ι → ℝ) :
    energy (fun i j => codegree a b i j+codegree b a i j+codegree b b i j) ≤
      6*energy a*energy b+3*energy b^2 := by
  have hh := energy_add_three (codegree a b) (codegree b a) (codegree b b)
  have h1 := codegree_square_sum a b
  have h2 := codegree_square_sum b a
  have h3 := codegree_square_sum b b
  dsimp [energy] at hh ⊢
  dsimp [energy] at h1 h2 h3
  nlinarith

lemma codegree_perturbation_cube (a b : ι → ι → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (hb : ∀ i j, 0 ≤ b i j)
    (K : ℝ) (hK : 0 ≤ K)
    (he : 6*energy a*energy b+3*energy b^2 ≤ K^2) :
    (∑ i, ∑ j, if i=j then 0 else
      codegree (fun i j => a i j+b i j) (fun i j => a i j+b i j) i j ^ 3) ≤
    (17/16 : ℝ)*(∑ i, ∑ j, if i=j then 0 else codegree a a i j^3)+275000*K^3 := by
  let c := fun i j => codegree a b i j+codegree b a i j+codegree b b i j
  have hc : ∀ i j, 0 ≤ c i j := by
    intro i j
    exact add_nonneg (add_nonneg (codegree_nonneg a b ha hb i j)
      (codegree_nonneg b a hb ha i j)) (codegree_nonneg b b hb hb i j)
  have hsum := third_moment_energy c hc K hK (le_trans (cross_energy a b) he)
  have hp (i j : ι) : (if i=j then 0 else
      codegree (fun i j => a i j+b i j) (fun i j => a i j+b i j) i j ^ 3) ≤
      (17/16 : ℝ)*(if i=j then 0 else codegree a a i j^3)+275000*c i j^3 := by
    by_cases hij : i=j
    · have hcp := hc i j; simp only [if_pos hij, mul_zero, zero_add]; positivity
    simp only [if_neg hij, codegree_add]
    simpa [c, add_assoc] using young_cube (codegree a a i j) (c i j)
      (codegree_nonneg a a ha ha i j) (hc i j)
  have hh := sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) =>
    sum_le_sum fun j (_ : j ∈ (univ : Finset ι)) => hp i j
  simp only [sum_add_distrib, ← mul_sum] at hh
  linarith

end UpperTailResearch


namespace UpperTailResearch
open scoped BigOperators
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def sixWeight (q : ι → ι → ℝ) (f : Fin 5 → ι) : ℝ :=
  q (f 0) (f 2)*q (f 0) (f 3)*q (f 0) (f 4)*
    q (f 1) (f 2)*q (f 1) (f 3)*q (f 1) (f 4)
noncomputable def injectionCopies (q : ι → ι → ℝ) : ℝ :=
  ∑ f : Fin 5 ↪ ι, sixWeight q f
noncomputable def relaxedCopies (q : ι → ι → ℝ) : ℝ :=
  ∑ f : Fin 5 → ι, if f 0=f 1 then 0 else sixWeight q f

lemma sum_fin_function_succ (k : ℕ) (F : (Fin (k+1) → ι) → ℝ) :
    (∑ f, F f) = ∑ x : ι, ∑ g : Fin k → ι, F (Fin.cons x g) := by
  simpa +unfoldPartialApp [Fintype.sum_prod_type, Fin.consEquiv] using
    ((Fin.consEquiv (fun _ : Fin (k+1) => ι)).sum_comp F).symm

lemma injection_le_relaxed (q : ι → ι → ℝ) (hq : ∀ i j, 0 ≤ q i j) :
    injectionCopies q ≤ relaxedCopies q := by
  classical
  let e : (Fin 5 ↪ ι) ↪ (Fin 5 → ι) :=
    ⟨fun f => f, by intro f g h; exact DFunLike.coe_injective h⟩
  have hn (f : Fin 5 → ι) : 0 ≤ if f 0=f 1 then 0 else sixWeight q f := by
    split_ifs
    · rfl
    · dsimp [sixWeight]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (hq _ _) (hq _ _)) (hq _ _)) (hq _ _)) (hq _ _)) (hq _ _)
  calc
    _ = ∑ f ∈ univ.map e, if f 0=f 1 then 0 else sixWeight q f := by
      rw [sum_map]
      apply sum_congr rfl; intro f _
      have hf : f 0 ≠ f 1 := by intro h; have hh := f.injective h; exact (by decide : (0 : Fin 5) ≠ 1) hh
      change sixWeight q f = if f 0=f 1 then 0 else sixWeight q f
      rw [if_neg hf]
    _ ≤ ∑ f : Fin 5 → ι, if f 0=f 1 then 0 else sixWeight q f :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun f _ _ => hn f)
    _ = _ := rfl

lemma relaxed_eq_codegree (q : ι → ι → ℝ) :
    relaxedCopies q = ∑ u, ∑ v, if u=v then 0 else codegree q q u v ^ 3 := by
  rw [relaxedCopies, sum_fin_function_succ]
  apply sum_congr rfl; intro u _
  rw [sum_fin_function_succ]
  apply sum_congr rfl; intro v _
  by_cases huv : u=v
  · simp [huv]
  simp only [Fin.cons_zero, Fin.cons_succ, if_neg huv]
  rw [codegree, Fintype.sum_pow]
  apply sum_congr rfl; intro f _
  have h0 : (Fin.cons u (Fin.cons v f) : Fin 5 → ι) 0 = u := rfl
  have h1 : (Fin.cons u (Fin.cons v f) : Fin 5 → ι) 1 = v := rfl
  have h2 : (Fin.cons u (Fin.cons v f) : Fin 5 → ι) 2 = f 0 := rfl
  have h3 : (Fin.cons u (Fin.cons v f) : Fin 5 → ι) 3 = f 1 := rfl
  have h4 : (Fin.cons u (Fin.cons v f) : Fin 5 → ι) 4 = f 2 := rfl
  simp only [sixWeight,h0,h1,h2,h3,h4,if_neg huv,Fin.prod_univ_succ,Fin.succ_zero_eq_one,Fin.succ_one_eq_two,mul_one]
  ring

lemma injection_le_codegree (q : ι → ι → ℝ) (hq : ∀ i j, 0 ≤ q i j) :
    injectionCopies q ≤ ∑ u, ∑ v, if u=v then 0 else codegree q q u v ^ 3 := by
  rw [← relaxed_eq_codegree]
  exact injection_le_relaxed q hq

lemma injectionCopies_const (p : ℝ) :
    injectionCopies (fun _ _ : ι => p) =
      (Fintype.card ι).descFactorial 5 * p^6 := by
  simp only [injectionCopies, sixWeight]
  have hp : p*p*p*p*p*p = p^6 := by ring
  simp only [hp, sum_const, nsmul_eq_mul, card_univ, Fintype.card_embedding_eq, Fintype.card_fin]

end UpperTailResearch

namespace UpperTailResearch
open scoped BigOperators
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def hiPart (s : ℝ) (q : ι → ι → ℝ) := cut q (1/s^4)
noncomputable def loPart (s : ℝ) (q : ι → ι → ℝ) := low q (1/s^48) (1/s^4)
noncomputable def residual (s : ℝ) (q : ι → ι → ℝ) (i j : ι) := hiPart s q i j+loPart s q i j

lemma mass_nonneg (q : ι → ι → ℝ) (hq : ∀ i j, 0 ≤ q i j) : 0 ≤ mass q :=
  div_nonneg (sum_nonneg fun i _ => degree_nonneg q hq i) (by norm_num)

lemma log_cut_ratio (s : ℝ) (hs : 0 < s) (a b : ℕ) :
    Real.log ((1/s^a)/(1/s^b)) = ((b : ℝ)-(a : ℝ))*Real.log s := by
  rw [Real.log_div (by positivity) (by positivity)]
  simp only [one_div, Real.log_inv, Real.log_pow]
  ring

lemma high_mass_budget (s : ℝ) (hs : 0 < s) (hl : 1 ≤ Real.log s)
    (q : ι → ι → ℝ) (hp : (1/s^48) ∈ Set.Ioo 0 1)
    (hq : ∀ i j, q i j ∈ Set.Icc 0 1) (hd : ∀ i, q i i=0)
    (hI : matrixCost (1/s^48) q ≤ 320*s^64*Real.log s) :
    mass (hiPart s q) ≤ (15/2 : ℝ)*s^64 := by
  have hb := cutoff_mass_cost (1/s^48) (1/s^4) q hp (by positivity) hq hd
  rw [log_cut_ratio s hs] at hb
  norm_num at hb
  have hm := mass_nonneg (hiPart s q) (cut_nonneg q (fun i j => (hq i j).1) _)
  replace hb : (44*Real.log s-1)*mass (hiPart s q) ≤ matrixCost (1/s^48) q := by
    simpa only [hiPart, one_div] using hb
  have hc : 43*Real.log s ≤ 44*Real.log s-1 := by linarith
  have hh := mul_le_mul_of_nonneg_right hc hm
  have hlog : 0 < Real.log s := by linarith
  have hh' : (43*mass (hiPart s q))*Real.log s ≤ (320*s^64)*Real.log s := by nlinarith
  have hh'' := le_of_mul_le_mul_right hh' hlog
  nlinarith [pow_nonneg hs.le 64]

lemma medium_mass_budget (s : ℝ) (hs : 0 < s) (hl : 1 ≤ Real.log s)
    (q : ι → ι → ℝ) (hp : (1/s^48) ∈ Set.Ioo 0 1)
    (hq : ∀ i j, q i j ∈ Set.Icc 0 1) (hd : ∀ i, q i i=0)
    (hI : matrixCost (1/s^48) q ≤ 320*s^64*Real.log s) :
    mass (cut q (1/s^40)) ≤ 46*s^64 := by
  have hb := cutoff_mass_cost (1/s^48) (1/s^40) q hp (by positivity) hq hd
  rw [log_cut_ratio s hs] at hb
  norm_num at hb
  replace hb : (8*Real.log s-1)*mass (cut q (1/s^40)) ≤ matrixCost (1/s^48) q := by
    simpa only [one_div] using hb
  have hm := mass_nonneg (cut q (1/s^40)) (cut_nonneg q (fun i j => (hq i j).1) _)
  have hc : 7*Real.log s ≤ 8*Real.log s-1 := by linarith
  have hh := mul_le_mul_of_nonneg_right hc hm
  have hlog : 0 < Real.log s := by linarith
  have hh' : (7*mass (cut q (1/s^40)))*Real.log s ≤ (320*s^64)*Real.log s := by nlinarith
  have hh'' := le_of_mul_le_mul_right hh' hlog
  nlinarith [pow_nonneg hs.le 64]

lemma low_energy_budget (s : ℝ) (hs : 1280 ≤ s) (hl : Real.log s ≤ s)
    (q : ι → ι → ℝ) (hp : (1/s^48) ∈ Set.Ioo 0 1)
    (hq : ∀ i j, q i j ∈ Set.Icc 0 1) (hd : ∀ i, q i i=0)
    (hI : matrixCost (1/s^48) q ≤ 320*s^64*Real.log s) :
    energy (loPart s q) ≤ s^62 := by
  have hs0 : 0 < s := by linarith
  have hb := low_energy_cost (1/s^48) (1/s^4) q hp (by positivity) hq hd
  have hh := mul_le_mul_of_nonneg_left hI (by positivity : 0 ≤ 4*(1/s^4))
  have heq : 4*(1/s^4)*(320*s^64*Real.log s) = 1280*s^60*Real.log s := by
    field_simp <;> ring
  rw [heq] at hh
  have hh' : 1280*Real.log s ≤ s^2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ s) (by linarith : 0 ≤ s-1280)]
  have hpow := mul_le_mul_of_nonneg_left hh' (pow_nonneg hs0.le 60)
  change energy (loPart s q) ≤ 4*(1/s^4)*matrixCost (1/s^48) q at hb
  nlinarith

lemma residual_energy_budget (s : ℝ) (hs : 1280 ≤ s) (hl : 1 ≤ Real.log s)
    (hu : Real.log s ≤ s) (q : ι → ι → ℝ) (hp : (1/s^48) ∈ Set.Ioo 0 1)
    (hq : ∀ i j, q i j ∈ Set.Icc 0 1) (hd : ∀ i, q i i=0)
    (hI : matrixCost (1/s^48) q ≤ 320*s^64*Real.log s) :
    energy (residual s q) ≤ (4*s^32)^2 := by
  have hs0 : 0 < s := by linarith
  have hm := high_mass_budget s hs0 hl q hp hq hd hI
  have he := cut_energy_mass q (1/s^4) hq
  have he' := low_energy_budget s hs hu q hp hq hd hI
  have hpw : s^62 ≤ s^64 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hid : energy (residual s q) = energy (hiPart s q)+energy (loPart s q) :=
    energy_cut_add_low q (1/s^48) (1/s^4)
  change energy (hiPart s q) ≤ 2*mass (hiPart s q) at he
  rw [hid]
  nlinarith

lemma residual_degree_budget (s : ℝ) (hs : 1280 ≤ s) (hl : 1 ≤ Real.log s)
    (q : ι → ι → ℝ) (hp : (1/s^48) ∈ Set.Ioo 0 1)
    (hq : ∀ i j, q i j ∈ Set.Icc 0 1) (hd : ∀ i, q i i=0)
    (hn : (Fintype.card ι : ℝ)=s^96)
    (hI : matrixCost (1/s^48) q ≤ 320*s^64*Real.log s) (i : ι) :
    degree (residual s q) i ≤ 128*s^64 := by
  have hs0 : 0 < s := by linarith
  have hm := medium_mass_budget s hs0 hl q hp hq hd hI
  have hb := row_cut_budget q (1/s^40) (by positivity) (fun i j => (hq i j).1) i
  rw [hn] at hb
  have heq : s^96*(1/s^40)=s^56 := by field_simp <;> ring
  rw [heq] at hb
  have hle : degree (residual s q) i ≤ degree q i := by
    apply sum_le_sum; intro j _
    exact cut_low_le q (fun i j => (hq i j).1) (1/s^48) (1/s^4) hp.1.le i j
  have hpw : s^56 ≤ s^64 := pow_le_pow_right₀ (by linarith) (by norm_num)
  nlinarith [pow_nonneg hs0.le 64]

end UpperTailResearch

namespace UpperTailResearch
open scoped BigOperators
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma sum_product_bound (a b : ι → ι → ℝ) (M : ℝ)
    (ha : ∀ i j, a i j ≤ M) (hb : ∀ i j, 0 ≤ b i j) :
    (∑ i, ∑ j, a i j*b i j) ≤ M*∑ i, ∑ j, b i j := by
  calc
    _ ≤ ∑ i, ∑ j, M*b i j :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (ha i j) (hb i j)
    _ = _ := by simp only [mul_sum]

lemma sum_cube_bound (a : ι → ι → ℝ) (M : ℝ) (ha : ∀ i j, a i j ≤ M) :
    (∑ i, ∑ j, a i j^3) ≤ M*∑ i, ∑ j, a i j^2 := by
  have hh := sum_product_bound a (fun i j => a i j^2) M ha (fun i j => sq_nonneg _)
  have he (i j : ι) : a i j*a i j^2 = a i j^3 := by ring
  simpa only [he] using hh

noncomputable def backgroundError (N p F D : ℝ) : ℝ :=
  6*p*N^2*F+3*N*F^2+12*p^2*N^2*F^2+12*p*D*N*F^2+
    3*F^4+8*p^3*D*N^2*F^2+12*p^2*D*N*F^3+6*p*D*F^4

lemma background_cubic_bound (q : ι → ι → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (hs : ∀ i j, q i j=q j i)
    (p F D : ℝ) (hp : 0 ≤ p) (hF : 0 ≤ F) (hD : 0 ≤ D)
    (he : energy q ≤ F^2) (hd : ∀ i, degree q i ≤ D) :
    (∑ i, ∑ j, if i=j then 0 else
      (1+background q p i j+codegree q q i j)^3) ≤
    (Fintype.card ι : ℝ)^2+backgroundError (Fintype.card ι) p F D+
      (∑ i, ∑ j, if i=j then 0 else codegree q q i j^3) := by
  let N : ℝ := Fintype.card ι
  let E := ∑ i, degree q i^2
  let b := background q p
  let c := codegree q q
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hE : 0 ≤ E := sum_nonneg fun i _ => sq_nonneg _
  have hb0 := background_nonneg q hq p hp
  have hc0 := codegree_nonneg q q hq hq
  have hbmax := background_le q p D hp hd
  have hdeg : E ≤ N*F^2 := (degree_square_sum q).trans (mul_le_mul_of_nonneg_left he hN)
  have hm1 : (∑ i, ∑ j, b i j) ≤ 2*p*N^2*F := by
    have hh := mul_le_mul_of_nonneg_left (sum_degree_bound q hq F hF he)
      (by positivity : 0 ≤ 2*p*N)
    rw [sum_background]
    dsimp [N] at *
    nlinarith
  have hm2 : (∑ i, ∑ j, c i j) ≤ N*F^2 := by
    rw [sum_codegree q hs]; exact hdeg
  have hm3 : (∑ i, ∑ j, b i j^2) ≤ 4*p^2*N^2*F^2 := by
    have hh := sum_background_square q p
    have hh' := mul_le_mul_of_nonneg_left hdeg (by positivity : 0 ≤ 4*p^2*N)
    nlinarith
  have hm4 : (∑ i, ∑ j, b i j*c i j) ≤ 2*p*D*N*F^2 := by
    have hh := sum_product_bound b c (2*p*D) hbmax hc0
    have hh' := mul_le_mul_of_nonneg_left hm2 (by positivity : 0 ≤ 2*p*D)
    nlinarith
  have hm5 : (∑ i, ∑ j, c i j^2) ≤ F^4 := by
    have hh := codegree_square_sum q q
    have hh' := mul_nonneg (sub_nonneg.mpr he) (add_nonneg (sq_nonneg F) (energy_nonneg q))
    nlinarith
  have hm6 : (∑ i, ∑ j, b i j^3) ≤ 8*p^3*D*N^2*F^2 := by
    have hh := sum_cube_bound b (2*p*D) hbmax
    have hh' := mul_le_mul_of_nonneg_left hm3 (by positivity : 0 ≤ 2*p*D)
    nlinarith
  have hm7 : (∑ i, ∑ j, b i j^2*c i j) ≤ 4*p^2*D*N*F^3 := by
    have hh := sum_background_square_codegree q hq hs p F D hF hD he hd
    have hh' := mul_le_mul_of_nonneg_left hdeg (by positivity : 0 ≤ 4*p^2*D*F)
    nlinarith
  have hm8 : (∑ i, ∑ j, b i j*c i j^2) ≤ 2*p*D*F^4 := by
    have hh := sum_product_bound b (fun i j => c i j^2) (2*p*D) hbmax (fun i j => sq_nonneg _)
    have hh' := mul_le_mul_of_nonneg_left hm5 (by positivity : 0 ≤ 2*p*D)
    nlinarith
  let err := fun i j => 3*b i j+3*c i j+3*b i j^2+6*b i j*c i j+
    3*c i j^2+b i j^3+3*b i j^2*c i j+3*b i j*c i j^2
  have herr : (∑ i, ∑ j, err i j) ≤ backgroundError N p F D := by
    dsimp [err,backgroundError]
    simp only [mul_assoc, sum_add_distrib, ← mul_sum]
    nlinarith
  have hpoint (i j : ι) : (if i=j then 0 else (1+b i j+c i j)^3) ≤
      1+err i j+(if i=j then 0 else c i j^3) := by
    have hb := hb0 i j
    have hc := hc0 i j
    by_cases hij : i=j
    · simp only [if_pos hij, add_zero]
      dsimp [err]; positivity
    · simp only [if_neg hij]
      exact le_of_eq (by dsimp [err]; ring)
  have hh := sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) =>
    sum_le_sum fun j (_ : j ∈ (univ : Finset ι)) => hpoint i j
  have hconst : (∑ i : ι, ∑ j : ι, (1 : ℝ)) = N^2 := by simp [N,pow_two]
  simp only [sum_add_distrib] at hh
  rw [hconst] at hh
  change (∑ i, ∑ j, if i=j then 0 else (1+b i j+c i j)^3) ≤
    N^2+backgroundError N p F D+(∑ i, ∑ j, if i=j then 0 else c i j^3)
  linarith

end UpperTailResearch

namespace UpperTailResearch
open scoped BigOperators
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma hiPart_bounds (s : ℝ) (q : ι → ι → ℝ) (hq : ∀ i j, q i j ∈ Set.Icc 0 1) :
    ∀ i j, hiPart s q i j ∈ Set.Icc 0 1 := by
  intro i j; dsimp [hiPart,cut]; split_ifs; exact hq i j; constructor <;> norm_num

lemma residual_nonneg (s : ℝ) (q : ι → ι → ℝ) (hq : ∀ i j, 0 ≤ q i j) :
    ∀ i j, 0 ≤ residual s q i j := by
  intro i j
  exact add_nonneg (cut_nonneg q hq _ i j) (low_nonneg q _ _ i j)

lemma hiPart_symm (s : ℝ) (q : ι → ι → ℝ) (hs : ∀ i j, q i j=q j i) :
    ∀ i j, hiPart s q i j=hiPart s q j i := by
  intro i j; dsimp [hiPart,cut]; rw [hs i j]

lemma residual_symm (s : ℝ) (q : ι → ι → ℝ) (hs : ∀ i j, q i j=q j i) :
    ∀ i j, residual s q i j=residual s q j i := by
  intro i j; dsimp [residual,hiPart,loPart,cut,low]; rw [hs i j]

lemma high_core_budget (s : ℝ) (hs : 1000000 ≤ s) (hl : 1 ≤ Real.log s)
    (q : ι → ι → ℝ) (hp : (1/s^48) ∈ Set.Ioo 0 1)
    (hq : ∀ i j, q i j ∈ Set.Icc 0 1) (hd : ∀ i, q i i=0)
    (hsym : ∀ i j, q i j=q j i)
    (hI : matrixCost (1/s^48) q ≤ 320*s^64*Real.log s) :
    (∑ i, ∑ j, if i=j then 0 else codegree (hiPart s q) (hiPart s q) i j^3) ≤
      109*s^192+225*s^176 := by
  classical
  have hs0 : 0 < s := by linarith
  let A := hiPart s q
  let H := univ.filter (fun i => s^48 < degree A i)
  have hA := hiPart_bounds s q hq
  have hAn := fun i j => (hA i j).1
  have hm := high_mass_budget s hs0 hl q hp hq hd hI
  have he := cut_energy_mass q (1/s^4) hq
  change energy A ≤ 2*mass A at he
  have he' : energy A ≤ 15*s^64 := by nlinarith
  have hh := high_degree_card A (s^48) hAn
  have hcard : (H.card : ℝ) ≤ 15*s^16 := by
    have hmass : (∑ i, degree A i)=2*mass A := by dsimp [mass]; ring
    change (H.card : ℝ)*s^48 ≤ ∑ i, degree A i at hh
    rw [hmass] at hh
    have hh' : (H.card : ℝ)*s^48 ≤ (15*s^16)*s^48 := by nlinarith
    exact le_of_mul_le_mul_right hh' (pow_pos hs0 48)
  have hcard0 : (0 : ℝ) ≤ H.card := Nat.cast_nonneg _
  have hcard2 : (H.card : ℝ)^2 ≤ 225*s^32 := by
    have hh' := mul_nonneg (sub_nonneg.mpr hcard)
      (add_nonneg (by positivity : 0 ≤ 15*s^16) hcard0)
    nlinarith
  have hb := hub_degree_budget A H hA (hiPart_symm s q hsym)
  have hbig : 1800 ≤ s^32 := by
    have hh' := le_self_pow₀ (by linarith : 1 ≤ s) (by norm_num : 32 ≠ 0)
    linarith
  have hscale := mul_le_mul_of_nonneg_right hbig (pow_nonneg hs0.le 32)
  have hsum : (∑ i ∈ H, degree A i) ≤ (121/16 : ℝ)*s^64 := by
    change (∑ i ∈ H, degree A i) ≤ mass A+(H.card : ℝ)^2/2 at hb
    nlinarith
  have hsum0 : 0 ≤ ∑ i ∈ H, degree A i := sum_nonneg fun i _ => degree_nonneg A hAn i
  have hcube : (∑ i ∈ H, degree A i)^3 ≤ ((121/16 : ℝ)*s^64)^3 := by gcongr
  have hcube' : (∑ i ∈ H, degree A i)^3/4 ≤ 109*s^192 := by
    nlinarith [pow_nonneg hs0.le 192]
  have he2 : energy A^2 ≤ 225*s^128 := by
    have hh' := mul_nonneg (sub_nonneg.mpr he')
      (add_nonneg (by positivity : 0 ≤ 15*s^64) (energy_nonneg A))
    nlinarith
  have hc := codegree_cubic_split A hA (s^48) (pow_nonneg hs0.le 48)
  have hi : (∑ i, if s^48 < degree A i then degree A i else 0) = ∑ i ∈ H, degree A i := by
    simp [H,Finset.sum_filter]
  rw [hi] at hc
  have hh' := mul_le_mul_of_nonneg_left he2 (pow_nonneg hs0.le 48)
  nlinarith

lemma residual_core_budget (s : ℝ) (hs : 1000000 ≤ s) (hl : 1 ≤ Real.log s)
    (hu : Real.log s ≤ s) (q : ι → ι → ℝ) (hp : (1/s^48) ∈ Set.Ioo 0 1)
    (hq : ∀ i j, q i j ∈ Set.Icc 0 1) (hd : ∀ i, q i i=0)
    (hsym : ∀ i j, q i j=q j i)
    (hI : matrixCost (1/s^48) q ≤ 320*s^64*Real.log s) :
    (∑ i, ∑ j, if i=j then 0 else codegree (residual s q) (residual s q) i j^3) ≤
      116*s^192+240*s^176+275000000*s^189 := by
  have hs0 : 0 < s := by linarith
  let A := hiPart s q
  let B := loPart s q
  have hm := high_mass_budget s hs0 hl q hp hq hd hI
  have he := cut_energy_mass q (1/s^4) hq
  change energy A ≤ 2*mass A at he
  have heA : energy A ≤ 15*s^64 := by nlinarith
  have heB := low_energy_budget s (by linarith) hu q hp hq hd hI
  have hprod := mul_le_mul heA heB (energy_nonneg B) (by positivity : 0 ≤ 15*s^64)
  have hsq := mul_le_mul heB heB (energy_nonneg B) (by positivity : 0 ≤ s^62)
  have hpw : s^124 ≤ s^126 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hcross : 6*energy A*energy B+3*energy B^2 ≤ (10*s^63)^2 := by nlinarith
  have hc := codegree_perturbation_cube A B
    (fun i j => (hiPart_bounds s q hq i j).1)
    (low_nonneg q (1/s^48) (1/s^4)) (10*s^63) (by positivity) hcross
  have hcore := high_core_budget s hs hl q hp hq hd hsym hI
  have hh' := mul_le_mul_of_nonneg_left hcore (by norm_num : (0 : ℝ) ≤ 17/16)
  change (∑ i, ∑ j, if i=j then 0 else codegree (residual s q) (residual s q) i j^3) ≤ _ at hc
  nlinarith [pow_nonneg hs0.le 192,pow_nonneg hs0.le 176]

lemma background_error_budget (s : ℝ) (hs : 1 ≤ s) :
    backgroundError (s^96) (1/s^48) (4*s^32) (128*s^64) ≤ 1000000*s^176 := by
  have hs0 : 0 < s := by linarith
  have hid : backgroundError (s^96) (1/s^48) (4*s^32) (128*s^64) =
      40984*s^176+98544*s^160+196608*s^144+768*s^128 := by
    dsimp [backgroundError]
    field_simp <;> ring
  rw [hid]
  have h1 : s^160 ≤ s^176 := pow_le_pow_right₀ hs (by norm_num)
  have h2 : s^144 ≤ s^176 := pow_le_pow_right₀ hs (by norm_num)
  have h3 : s^128 ≤ s^176 := pow_le_pow_right₀ hs (by norm_num)
  nlinarith [pow_nonneg hs0.le 176]

end UpperTailResearch

namespace UpperTailResearch
open Finset
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma codegree_background (q r : ι → ι → ℝ) (p : ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (hr : ∀ i j, 0 ≤ r i j) (hp : 0 ≤ p)
    (hb : ∀ i j, q i j ≤ p+r i j) (i j : ι) :
    codegree q q i j ≤ (Fintype.card ι : ℝ)*p^2+background r p i j+codegree r r i j := by
  calc
    _ ≤ ∑ k, (p+r i k)*(p+r j k) := by
      apply sum_le_sum; intro k _
      exact mul_le_mul (hb i k) (hb j k) (hq j k) (add_nonneg hp (hr i k))
    _ = _ := by
      dsimp [codegree,background,degree]
      simp only [add_mul,mul_add,sum_add_distrib,sum_mul,mul_sum,
        sum_const,card_univ,nsmul_eq_mul]
      ring

lemma residual_background (s : ℝ) (q : ι → ι → ℝ) (hq : ∀ i j, 0 ≤ q i j) :
    ∀ i j, q i j ≤ 1/s^48+residual s q i j :=
  dominated_by_background q _ _ (by positivity)

lemma uniform_injection_bound (s : ℝ) (hs : 1000000 ≤ s) (hl : 1 ≤ Real.log s)
    (hu : Real.log s ≤ s) (q : ι → ι → ℝ) (hp : (1/s^48) ∈ Set.Ioo 0 1)
    (hq : ∀ i j, q i j ∈ Set.Icc 0 1) (hd : ∀ i, q i i=0)
    (hsym : ∀ i j, q i j=q j i) (hn : (Fintype.card ι : ℝ)=s^96)
    (hI : matrixCost (1/s^48) q ≤ 320*s^64*Real.log s) :
    injectionCopies q ≤ 119*s^192 := by
  classical
  have hs0 : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hqn := fun i j => (hq i j).1
  have hrn := residual_nonneg s q hqn
  have hrs := residual_symm s q hsym
  have he := residual_energy_budget s (by linarith) hl hu q hp hq hd hI
  have hdr := residual_degree_budget s (by linarith) hl q hp hq hd hn hI
  have hc := codegree_background q (residual s q) (1/s^48) hqn hrn hp.1.le
    (residual_background s q hqn)
  have hscale : (Fintype.card ι : ℝ)*(1/s^48)^2=1 := by
    rw [hn]; field_simp <;> ring
  simp only [hscale] at hc
  have hcube : (∑ i, ∑ j, if i=j then 0 else codegree q q i j^3) ≤
      ∑ i, ∑ j, if i=j then 0 else
        (1+background (residual s q) (1/s^48) i j+
          codegree (residual s q) (residual s q) i j)^3 := by
    apply sum_le_sum; intro i _
    apply sum_le_sum; intro j _
    split_ifs
    · rfl
    · exact pow_le_pow_left₀ (codegree_nonneg q q hqn hqn i j) (hc i j) 3
  have hb := background_cubic_bound (residual s q) hrn hrs (1/s^48)
    (4*s^32) (128*s^64) hp.1.le (by positivity) (by positivity) he hdr
  rw [hn] at hb
  have he' := background_error_budget s hs1
  have hc' := residual_core_budget s hs hl hu q hp hq hd hsym hI
  have hp2 : 1000240 ≤ s^16 := by
    have h2 : s^2 ≤ s^16 := pow_le_pow_right₀ hs1 (by norm_num)
    nlinarith [sq_nonneg (s-1000000)]
  have hp3 : 275000000 ≤ s^3 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1000000) hs 3
    norm_num at hh
    linarith
  have he1 : 1000240*s^176 ≤ s^192 := by
    calc
      _ ≤ s^16*s^176 := mul_le_mul_of_nonneg_right hp2 (by positivity)
      _ = _ := by ring
  have he2 : 275000000*s^189 ≤ s^192 := by
    calc
      _ ≤ s^3*s^189 := mul_le_mul_of_nonneg_right hp3 (by positivity)
      _ = _ := by ring
  have hi := injection_le_codegree q hqn
  nlinarith

end UpperTailResearch


namespace UpperTailResearch.Model

open Filter
open scoped Topology

/-- Strict edge-density inequality for each proper nonempty subgraph. -/
def StrictlyBalanced {v : ℕ} (H : SimpleGraph (Fin v)) : Prop :=
  ∀ J : H.Subgraph, J < ⊤ → J.verts.Nonempty →
    J.edgeSet.ncard * v < H.edgeSet.ncard * J.verts.ncard

noncomputable def fractionalIndependence {v : ℕ} (H : SimpleGraph (Fin v)) : ℝ :=
  sSup {a : ℝ | ∃ x : Fin v → ℝ, (∀ i, x i ∈ Set.Icc 0 1) ∧
    (∀ i j, H.Adj i j → x i + x j ≤ 1) ∧ a = ∑ i, x i}

/-- Expected labelled copy count under independent edge probabilities. Each
injection contributes the product of the probabilities of the required edges. -/
noncomputable def weightedCopies {v n : ℕ} (H : SimpleGraph (Fin v))
    (q : Sym2 (Fin n) → ℝ) : ℝ := by
  classical
  exact ∑ f : Fin v ↪ Fin n, ∏ e ∈ H.edgeFinset, q (Sym2.map f e)

noncomputable def entropyCost (p x : ℝ) : ℝ :=
  x * Real.log (x / p) + (1-x) * Real.log ((1-x) / (1-p))

/-- The constraint uses the exact homogeneous expectation from (1.5). Only
unordered pairs of distinct vertices contribute to the entropy. -/
noncomputable def variationalCost {v : ℕ} (H : SimpleGraph (Fin v))
    (n : ℕ) (p δ : ℝ) : ℝ := by
  classical
  exact sInf {r : ℝ | ∃ q : Sym2 (Fin n) → ℝ,
    (∀ e, q e ∈ Set.Icc 0 1) ∧
    (1+δ) * weightedCopies H (fun _ : Sym2 (Fin n) => p) ≤ weightedCopies H q ∧
    r = ∑ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset, entropyCost p (q e)}

/-- Exact G(n,p) probability of the upper-tail event. Its threshold uses
n^v, as in the conjecture, whereas the variational problem uses (1.5). -/
noncomputable def upperTail {v : ℕ} (H : SimpleGraph (Fin v))
    (n : ℕ) (p δ : ℝ) : ℝ := by
  classical
  exact ∑ G : SimpleGraph (Fin n),
    if (1+δ) * (n : ℝ)^v * p^H.edgeSet.ncard ≤ (G.labelledCopyCount H : ℝ)
    then p^G.edgeSet.ncard * (1-p)^(n.choose 2 - G.edgeSet.ncard) else 0


end UpperTailResearch.Model


namespace UpperTailResearch
open Finset
open scoped BigOperators

lemma unordered_ordered_sum {ι : Type*} [Fintype ι] [LinearOrder ι]
    (f : Sym2 ι → ℝ) :
    2*(∑ e ∈ (⊤ : SimpleGraph ι).edgeFinset, f e) =
      ∑ i, ∑ j, if i=j then 0 else f s(i,j) := by
  classical
  have he : (⊤ : SimpleGraph ι).edgeFinset =
      (univ : Finset ι).sym2.filter (fun e => ¬e.IsDiag) := by
    ext e; simp
  have hfilter : (univ : Finset ι).offDiag.filter (fun x => x.1<x.2) =
      (univ : Finset (ι×ι)).filter (fun x => x.1<x.2) := by
    ext x; simp only [mem_filter,mem_offDiag,mem_univ,true_and]
    exact and_iff_right_of_imp (fun h => ne_of_lt h)
  have hupper : (∑ e ∈ (⊤ : SimpleGraph ι).edgeFinset, f e) =
      ∑ i, ∑ j, if i < j then f s(i,j) else 0 := by
    rw [he,sum_sym2_filter_not_isDiag,hfilter,sum_filter,Fintype.sum_prod_type]
  have hpoint (i j : ι) : (if i=j then 0 else f s(i,j)) =
      (if i < j then f s(i,j) else 0)+(if j < i then f s(i,j) else 0) := by
    rcases lt_trichotomy i j with h | h | h <;> simp [h,ne_of_lt,ne_of_gt,not_lt_of_ge,le_of_lt]
  have hswap : (∑ i, ∑ j, if j < i then f s(i,j) else 0) =
      ∑ i, ∑ j, if i < j then f s(i,j) else 0 := by
    rw [sum_comm]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    rw [Sym2.eq_swap (a := j) (b := i)]
  simp_rw [hpoint]
  simp only [sum_add_distrib]
  rw [hswap,hupper]
  ring

noncomputable def qMatrix {n : ℕ} (q : Sym2 (Fin n) → ℝ) (i j : Fin n) : ℝ :=
  if i=j then 0 else q s(i,j)

lemma qMatrix_bounds {n : ℕ} (q : Sym2 (Fin n) → ℝ) (hq : ∀ e, q e ∈ Set.Icc 0 1) :
    ∀ i j, qMatrix q i j ∈ Set.Icc 0 1 := by
  intro i j; dsimp [qMatrix]; split_ifs; constructor <;> norm_num; exact hq _
lemma qMatrix_symm {n : ℕ} (q : Sym2 (Fin n) → ℝ) :
    ∀ i j, qMatrix q i j=qMatrix q j i := by
  intro i j
  by_cases hij : i=j
  · subst j; rfl
  · simp only [qMatrix,if_neg hij,if_neg (Ne.symm hij)]
    exact congrArg q Sym2.eq_swap
lemma qMatrix_diag {n : ℕ} (q : Sym2 (Fin n) → ℝ) : ∀ i, qMatrix q i i=0 := by
  intro i; simp [qMatrix]

lemma matrixCost_eq_canonical {n : ℕ} (q : Sym2 (Fin n) → ℝ) (p : ℝ) :
    matrixCost p (qMatrix q) =
      ∑ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset, Model.entropyCost p (q e) := by
  have hh := unordered_ordered_sum (fun e => Model.entropyCost p (q e))
  have he (i j : Fin n) :
      (if i=j then 0 else entropy p (qMatrix q i j)) =
      (if i=j then 0 else Model.entropyCost p (q s(i,j))) := by
    by_cases hij : i=j <;> simp [qMatrix,hij,entropy,Model.entropyCost]
  simp only [matrixCost,he]
  linarith

lemma K23_edgeFinset [Fintype K23.edgeSet] : K23.edgeFinset=sixEdges := by
  apply Finset.coe_injective
  simpa using K23_edges

lemma weightedCopies_sixEdges {n : ℕ} (q : Sym2 (Fin n) → ℝ) :
    Model.weightedCopies K23 q =
      ∑ f : Fin 5 ↪ Fin n, ∏ e ∈ sixEdges, q (Sym2.map f e) := by
  classical
  unfold Model.weightedCopies
  apply sum_congr rfl
  intro f _
  apply prod_congr
  · apply Finset.coe_injective
    simpa using K23_edges
  · intro e he; rfl

lemma weightedCopies_matrix {n : ℕ} (q : Sym2 (Fin n) → ℝ) :
    Model.weightedCopies K23 q = injectionCopies (qMatrix q) := by
  rw [weightedCopies_sixEdges]
  unfold injectionCopies
  apply sum_congr rfl; intro f _
  have hne (i j : Fin 5) (h : i ≠ j) : f i ≠ f j := f.injective.ne h
  simp (disch := decide) only [sixEdges,prod_insert,prod_singleton,Sym2.map_mk]
  have h02 := hne 0 2 (by decide)
  have h03 := hne 0 3 (by decide)
  have h04 := hne 0 4 (by decide)
  have h12 := hne 1 2 (by decide)
  have h13 := hne 1 3 (by decide)
  have h14 := hne 1 4 (by decide)
  simp only [sixWeight,qMatrix,if_neg h02,if_neg h03,if_neg h04,
    if_neg h12,if_neg h13,if_neg h14]
  ring

lemma weightedCopies_constant {n : ℕ} (p : ℝ) :
    Model.weightedCopies K23 (fun _ : Sym2 (Fin n) => p) =
      (n.descFactorial 5 : ℝ)*p^6 := by
  rw [weightedCopies_sixEdges]
  have hprod : (∏ e ∈ sixEdges, p)=p^6 := by
    rw [prod_const,sixEdges_card]
  simp only [hprod,sum_const,nsmul_eq_mul,card_univ,Fintype.card_embedding_eq,Fintype.card_fin]

lemma K23_fraction_ge : 3 ≤ Model.fractionalIndependence K23 := by
  have hb : BddAbove {a : ℝ | ∃ x : Fin 5 → ℝ, (∀ i, x i ∈ Set.Icc 0 1) ∧
      (∀ i j, K23.Adj i j → x i+x j ≤ 1) ∧ a=∑ i, x i} := by
    refine ⟨5,?_⟩
    rintro a ⟨x,hx,_,rfl⟩
    calc
      _ ≤ ∑ _ : Fin 5, (1:ℝ) := sum_le_sum fun i _ => (hx i).2
      _ = 5 := by norm_num
  apply le_csSup hb
  refine ⟨![0,0,1,1,1],?_,?_,?_⟩
  · intro i; fin_cases i <;> norm_num
  · intro i j hij; fin_cases i <;> fin_cases j <;> norm_num [K23] at *
  · norm_num [Fin.sum_univ_succ]

end UpperTailResearch


namespace UpperTailResearch

lemma bernoulli_lower (p : ℝ) (hp : p ∈ Set.Icc 0 1) (m : ℕ) :
    1-(m:ℝ)*p ≤ (1-p)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hh := mul_le_mul_of_nonneg_right ih (by linarith [hp.2] : 0 ≤ 1-p)
    rw [pow_succ]
    push_cast
    nlinarith [sq_nonneg p, mul_nonneg (Nat.cast_nonneg m) (sq_nonneg p)]

lemma cast_falling_three (n : ℕ) (hn : 2 ≤ n) :
    (n.descFactorial 3 : ℝ) = (n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2) := by
  simp only [Nat.descFactorial, Nat.cast_mul, Nat.cast_one, Nat.sub_zero,
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hn, Nat.cast_ofNat]
  ring

lemma cast_falling_five (n : ℕ) (hn : 4 ≤ n) :
    (n.descFactorial 5 : ℝ) =
      (n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)*((n:ℝ)-3)*((n:ℝ)-4) := by
  simp only [Nat.descFactorial, Nat.cast_mul, Nat.cast_one, Nat.sub_zero,
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
    Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub hn, Nat.cast_ofNat]
  ring

lemma falling_five_lower (n : ℕ) (hn : 4000 ≤ n) :
    ((999/1000:ℝ)*(n:ℝ))^5 ≤ (n.descFactorial 5 : ℝ) := by
  rw [cast_falling_five n (by omega)]
  have hn' : (4000:ℝ) ≤ n := by exact_mod_cast hn
  have ha : (0:ℝ) ≤ (999/1000:ℝ)*(n:ℝ) := by positivity
  have h1 : (0:ℝ) ≤ (n:ℝ)-1 := by linarith
  have h2 : (0:ℝ) ≤ (n:ℝ)-2 := by linarith
  have h3 : (0:ℝ) ≤ (n:ℝ)-3 := by linarith
  have h4 : (0:ℝ) ≤ (n:ℝ)-4 := by linarith
  calc
    _ = ((999/1000:ℝ)*n)*((999/1000:ℝ)*n)*((999/1000:ℝ)*n)*
      ((999/1000:ℝ)*n)*((999/1000:ℝ)*n) := by ring
    _ ≤ _ := by gcongr <;> first | positivity | linarith

lemma scalar_parameter_prob (s : ℝ) (hs : 2 ≤ s) : (1/s^48) ∈ Set.Ioo 0 1 := by
  have hs0 : 0 < s := by linarith
  have hh := le_self_pow₀ (by linarith : 1 ≤ s) (by norm_num : 48 ≠ 0)
  constructor
  · positivity
  · apply (div_lt_one (pow_pos hs0 48)).mpr
    linarith

lemma scalar_log_bounds (s : ℝ) (hs : 1000000 ≤ s) :
    1 ≤ Real.log s ∧ Real.log s ≤ s := by
  have hs0 : 0 < s := by linarith
  constructor
  · have hl := Real.le_log_iff_exp_le (x:=1) hs0
    apply hl.mpr
    have he := Real.exp_one_lt_d9
    linarith
  · have hh := Real.log_le_sub_one_of_pos hs0
    linarith

lemma falling_threshold_lower (s : ℕ) (hs : 1000000 ≤ s) :
    (477/4:ℝ)*(s:ℝ)^192 ≤
      (1921/16:ℝ)*((s^96).descFactorial 5:ℝ)*(1/(s:ℝ)^48)^6 := by
  have hs' : (1000000:ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0:ℝ) < s := by linarith
  have hn : 4000 ≤ s^96 := by
    have hh := le_self_pow₀ (by omega : 1 ≤ s) (by norm_num : 96 ≠ 0)
    omega
  have hh := falling_five_lower (s^96) hn
  have hh' := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (1/(s:ℝ)^48)^6)
  have hid : ((999/1000:ℝ)*(s^96:ℕ))^5*(1/(s:ℝ)^48)^6 =
      (999/1000:ℝ)^5*(s:ℝ)^192 := by
    push_cast
    field_simp <;> ring
  rw [hid] at hh'
  nlinarith [pow_pos hs0 192]

lemma common_threshold_lower (s : ℕ) :
    (128:ℝ)*(s:ℝ)^192 ≤ 2*((4*s^64+2).descFactorial 3:ℝ) := by
  rw [cast_falling_three _ (by omega)]
  push_cast
  nlinarith [pow_nonneg (Nat.cast_nonneg s : (0:ℝ) ≤ s) 64,
    pow_nonneg (Nat.cast_nonneg s : (0:ℝ) ≤ s) 128]

lemma block_card_budget (u : ℕ) (hu : 1 ≤ u) :
    2+(4*(2*u)^64+2)*(2^28*u^32) ≤ (2*u)^96 := by
  have hs : 2 ≤ 2*u := by omega
  have h32 : (2*u)^32 ≤ (2*u)^96 := pow_le_pow_right₀ (by omega : 1 ≤ 2*u) (by norm_num : 32 ≤ 96)
  have h96 : 4 ≤ (2*u)^96 := by
    have hh := pow_le_pow_left₀ (by omega : 0 ≤ (2:ℕ)) hs 96
    norm_num at hh
    omega
  have hb : 16*(2^28*u^32) = (2*u)^32 := by ring
  have hh : 16*(2+(4*(2*u)^64+2)*(2^28*u^32)) =
      32+4*(2*u)^96+2*(2*u)^32 := by
    calc
      _ = 32+(4*(2*u)^64+2)*(16*(2^28*u^32)) := by ring
      _ = _ := by rw [hb]; ring
  omega

lemma block_base_lower (s : ℝ) (hs : 2 ≤ s) (B : ℕ)
    (hB : (B:ℝ)=s^32/16) :
    1/(32*s^64) ≤ (B:ℝ)*(1/s^48)^2*(1-1/s^48)^(2*B-2) := by
  have hs0 : 0 < s := by linarith
  have hp := scalar_parameter_prob s hs
  have hhalf : (2*B-2:ℕ)*(1/s^48) ≤ (1/2:ℝ) := by
    have hnat : ((2*B-2:ℕ):ℝ) ≤ (2*B:ℕ) := by exact_mod_cast (Nat.sub_le (2*B) 2)
    have hm := mul_le_mul_of_nonneg_right hnat hp.1.le
    have h16 : (1:ℝ) ≤ s^16 := one_le_pow₀ (by linarith : 1 ≤ s)
    have hid : (2*B:ℕ)*(1/s^48) = 1/(8*s^16) := by
      push_cast
      rw [hB]
      field_simp <;> ring
    have hmain : (2*B:ℕ)*(1/s^48) ≤ (1/2:ℝ) := by
      rw [hid]
      apply (div_le_iff₀ (by positivity : 0 < 8*s^16)).mpr
      nlinarith [h16]
    linarith
  have hber := bernoulli_lower (1/s^48) ⟨hp.1.le,hp.2.le⟩ (2*B-2)
  have hh := mul_le_mul_of_nonneg_left (show (1/2:ℝ) ≤ (1-1/s^48)^(2*B-2) by linarith)
    (show 0 ≤ (B:ℝ)*(1/s^48)^2 by positivity)
  have hid : (B:ℝ)*(1/s^48)^2*(1/2:ℝ)=1/(32*s^64) := by
    rw [hB]; field_simp <;> ring
  rwa [hid] at hh

lemma block_log_upper (s : ℝ) (hs : 1000000 ≤ s) (T : ℕ)
    (hT : (T:ℝ)=4*s^64+2) (z : ℝ)
    (hz : (1/(32*s^64))^T ≤ z) :
    -Real.log z ≤ 280*s^64*Real.log s := by
  have hs0 : 0 < s := by linarith
  have hl := (scalar_log_bounds s hs).1
  have hbase : 0 < (1/(32*s^64):ℝ) := by positivity
  have hz0 : 0 < z := lt_of_lt_of_le (pow_pos hbase T) hz
  have hh := Real.log_le_log (pow_pos hbase T) hz
  have hlog : Real.log (1/(32*s^64)) = -Real.log 32-64*Real.log s := by
    rw [Real.log_div (by norm_num) (by positivity),Real.log_one,
      Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    ring
  rw [Real.log_pow,hlog,hT] at hh
  have h32 : Real.log (32:ℝ) ≤ 5 := by
    have hid : (32:ℝ)=(2:ℝ)^5 := by norm_num
    rw [hid,Real.log_pow]
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at *; linarith
  have hbig : (35:ℝ) ≤ s^64 := by
    have hh' := le_self_pow₀ (by linarith : 1 ≤ s) (by norm_num : 64 ≠ 0)
    linarith
  have hcoef : Real.log 32+64*Real.log s ≤ 69*Real.log s := by linarith
  have hprod := mul_le_mul_of_nonneg_left hcoef (show 0 ≤ 4*s^64+2 by positivity)
  have hbudget := mul_nonneg (show 0 ≤ 4*s^64-138 by linarith) (show 0 ≤ Real.log s by linarith)
  nlinarith

end UpperTailResearch

namespace UpperTailResearch
open Finset
open scoped BigOperators

lemma scalar_small_p (s : ℝ) (hs : 2 ≤ s) :
    (128:ℝ)*(1/s^48)^6 ≤ 1 := by
  have hs0 : 0 < s := by linarith
  have h7 : (128:ℝ) ≤ s^7 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hs 7
    norm_num at hh
    exact hh
  have hpw : s^7 ≤ s^288 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h288 : (128:ℝ) ≤ s^288 := h7.trans hpw
  have hid : (1/s^48)^6=1/s^288 := by field_simp <;> ring
  rw [hid,mul_one_div]
  exact (div_le_one (pow_pos hs0 288)).mpr h288

lemma variational_lower (s : ℕ) (hs : 1000000 ≤ s) :
    320*(s:ℝ)^64*Real.log s ≤
      Model.variationalCost K23 (s^96) (1/(s:ℝ)^48) (1905/16) := by
  classical
  let p : ℝ := 1/(s:ℝ)^48
  have hs' : (1000000:ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0:ℝ) < s := by linarith
  have hp : p ∈ Set.Ioo 0 1 := scalar_parameter_prob s (by linarith)
  have hlogs := scalar_log_bounds s hs'
  let C := {r : ℝ | ∃ q : Sym2 (Fin (s^96)) → ℝ,
    (∀ e, q e ∈ Set.Icc 0 1) ∧
    (1+(1905/16:ℝ))*Model.weightedCopies K23 (fun _ : Sym2 (Fin (s^96)) => p) ≤
      Model.weightedCopies K23 q ∧
    r=∑ e ∈ (⊤ : SimpleGraph (Fin (s^96))).edgeFinset, Model.entropyCost p (q e)}
  have hne : C.Nonempty := by
    refine ⟨∑ e ∈ (⊤ : SimpleGraph (Fin (s^96))).edgeFinset,
      Model.entropyCost p 1, (fun _ => 1),?_,?_,rfl⟩
    · intro e; norm_num
    · rw [weightedCopies_constant,weightedCopies_constant]
      norm_num only [one_pow,mul_one]
      have hsmall : (1921/16:ℝ)*p^6 ≤ 1 := by
        have hh := scalar_small_p (s:ℝ) (by linarith)
        change 128*p^6 ≤ 1 at hh
        nlinarith [pow_nonneg hp.1.le 6]
      have hn : (0:ℝ) ≤ (s^96).descFactorial 5 := Nat.cast_nonneg _
      have hh := mul_le_mul_of_nonneg_left hsmall hn
      norm_num at *
      nlinarith
  change 320*(s:ℝ)^64*Real.log s ≤ sInf C
  apply le_csInf hne
  rintro r ⟨q,hq,hfeas,rfl⟩
  by_contra hbad
  have hI : matrixCost p (qMatrix q) ≤ 320*(s:ℝ)^64*Real.log s := by
    rw [matrixCost_eq_canonical]
    exact le_of_lt (lt_of_not_ge hbad)
  have hn : (Fintype.card (Fin (s^96)):ℝ)=(s:ℝ)^96 := by simp
  have hu := uniform_injection_bound (s:ℝ) hs' hlogs.1 hlogs.2 (qMatrix q) hp
    (qMatrix_bounds q hq) (qMatrix_diag q) (qMatrix_symm q) hn hI
  rw [weightedCopies_constant,weightedCopies_matrix] at hfeas
  have hl := falling_threshold_lower s hs
  norm_num only [show (1+(1905/16:ℝ))=(1921/16:ℝ) by norm_num] at hfeas
  have hfeas' : (1921/16:ℝ)*((s^96).descFactorial 5:ℝ)*(1/(s:ℝ)^48)^6 ≤
      injectionCopies (qMatrix q) := by simpa only [mul_assoc] using hfeas
  nlinarith [pow_pos hs0 192]

end UpperTailResearch


namespace UpperTailResearch
open Filter
open scoped Topology

noncomputable def pfun (n : ℕ) : ℝ :=
  if 2 ≤ n then (n:ℝ)^(-(1/2:ℝ)) else 1/2

lemma pfun_bounds (n : ℕ) : pfun n ∈ Set.Ioo 0 1 := by
  by_cases hn : 2 ≤ n
  · have hn1 : (1:ℝ) < n := by exact_mod_cast (by omega : 1<n)
    simp only [pfun,if_pos hn,Set.mem_Ioo]
    exact ⟨Real.rpow_pos_of_pos (by linarith) _,
      Real.rpow_lt_one_of_one_lt_of_neg hn1 (by norm_num)⟩
  · norm_num [pfun,hn]

lemma pfun_at_power (s : ℕ) (hs : 2 ≤ s) :
    pfun (s^96)=1/(s:ℝ)^48 := by
  have hn : 2 ≤ s^96 := by
    have hh := le_self_pow₀ (by omega : 1 ≤ s) (by norm_num : 96 ≠ 0)
    omega
  have hs0 : (0:ℝ) < s := by exact_mod_cast (by omega : 0<s)
  rw [pfun,if_pos hn,Nat.cast_pow,←Real.rpow_natCast,←Real.rpow_mul hs0.le]
  norm_num

lemma pfun_mean (n : ℕ) (hn : 2 ≤ n) :
    (n:ℝ)^5*pfun n^6=(n:ℝ)^2 := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0<n)
  rw [pfun,if_pos hn]
  calc
    _ = (n:ℝ)^(5:ℝ)*(n:ℝ)^((-(1/2:ℝ))*6) := by
      rw [Real.rpow_mul hn0.le]
      norm_num
    _ = (n:ℝ)^((5:ℝ)+(-(1/2:ℝ))*6) := (Real.rpow_add hn0 _ _).symm
    _ = (n:ℝ)^2 := by norm_num

lemma pfun_first_limit :
    Tendsto (fun n : ℕ => pfun n/(n:ℝ)^(-(1:ℝ)/3)) atTop (𝓝 0) := by
  have hh := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/6)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0<n)
  rw [pfun,if_pos hn,←Real.rpow_sub hn0]
  norm_num

lemma pfun_second_limit (r : ℝ) :
    Tendsto (fun n : ℕ => (Real.log n)^r/((n:ℝ)^5*pfun n^6)) atTop (𝓝 0) := by
  have hh := ((isLittleO_log_rpow_rpow_atTop (s:=2) r (by norm_num)).tendsto_div_nhds_zero).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [pfun_mean n hn]
  norm_num

end UpperTailResearch


namespace UpperTailResearch
open MeasureTheory MeasureTheory.Measure ProbabilityTheory unitInterval
open scoped BigOperators

lemma binomial_pattern {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) (s : Finset (Sym2 V)) (b : Sym2 V → Prop) [DecidablePred b]
    (hs : ∀ e ∈ s, ¬e.IsDiag) :
    SimpleGraph.binomialRandom V p {G | ∀ e ∈ s, e ∈ G.edgeSet ↔ b e} =
      ∏ e ∈ s, if b e then (toNNReal p : ENNReal) else (toNNReal (σ p) : ENNReal) := by
  classical
  have hm : MeasurableSet {G : SimpleGraph V | ∀ e ∈ s, e ∈ G.edgeSet ↔ b e} := by
    apply measurableSet_setOfPred.mpr
    apply Measurable.forall
    intro e
    apply Measurable.forall
    intro he
    fun_prop
  rw [SimpleGraph.binomialRandom_eq_map, Measure.map_apply SimpleGraph.measurable_fromEdgeSet hm,
    setBernoulli_apply', infinitePi_eq_pi]
  have heq : ((fun w : Sym2 V → Prop => {e | w e}) ⁻¹'
      ((SimpleGraph.fromEdgeSet : Set (Sym2 V) → SimpleGraph V) ⁻¹'
        {G | ∀ e ∈ s, e ∈ G.edgeSet ↔ b e})) =
      (s : Set (Sym2 V)).pi (fun e => {w : Prop | w ↔ b e}) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_pi, Finset.mem_coe]
    apply forall_congr'
    intro e
    apply forall_congr'
    intro he
    simp [SimpleGraph.edgeSet_fromEdgeSet, hs e he]
  rw [heq, Measure.pi_pi_finset]
  apply Finset.prod_congr rfl
  intro e he
  by_cases hb : b e <;> simp [hb, hs e he]

end UpperTailResearch

namespace UpperTailResearch
open MeasureTheory MeasureTheory.Measure ProbabilityTheory unitInterval
open scoped BigOperators

lemma graph_singleton_measurable {V : Type*} [Fintype V] (G : SimpleGraph V) :
    MeasurableSet {G} := by
  have heq : ({G} : Set (SimpleGraph V)) = {H | ∀ v w, H.Adj v w ↔ G.Adj v w} := by
    ext H
    simp only [Set.mem_singleton_iff, Set.mem_setOf_eq]
    constructor
    · intro h; subst H; simp
    · intro h; ext v w; exact h v w
  rw [heq]
  apply measurableSet_setOfPred.mpr
  fun_prop

lemma binomial_real_finset {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) (S : Finset (SimpleGraph V)) :
    (SimpleGraph.binomialRandom V p).real S =
      ∑ G ∈ S, (p : ℝ)^G.edgeSet.ncard *
        (1-(p : ℝ))^((Fintype.card V).choose 2-G.edgeSet.ncard) := by
  classical
  have h := sum_measureReal_preimage_singleton (μ := SimpleGraph.binomialRandom V p)
    (f := id) S (fun G _ => by simpa using graph_singleton_measurable G)
  simp only [Set.preimage_id] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro G _
  simp [measureReal_def, SimpleGraph.binomialRandom_singleton, Nat.card_eq_fintype_card]

end UpperTailResearch


namespace UpperTailResearch
open MeasureTheory MeasureTheory.Measure ProbabilityTheory unitInterval
open scoped BigOperators
open Finset

structure BlockSystem (V : Type*) (T B : ℕ) where
  hubs : Fin 2 ↪ V
  leaves : (Fin T × Fin B) ↪ V
  disjoint : ∀ k x, hubs k ≠ leaves x

namespace BlockSystem
variable {V : Type*} [Fintype V] [DecidableEq V] {T B : ℕ}

noncomputable def edgeEmbedding (s : BlockSystem V T B) :
    (Fin 2 × (Fin T × Fin B)) ↪ Sym2 V where
  toFun x := s(s.hubs x.1, s.leaves x.2)
  inj' := by
    intro x y h
    rcases Sym2.eq_iff.mp h with h | h
    · exact Prod.ext (s.hubs.injective h.1) (s.leaves.injective h.2)
    · exact False.elim (s.disjoint x.1 y.2 h.1)

noncomputable def selectedEmbedding (s : BlockSystem V T B) (f : Fin T → Fin B) :
    (Fin 2 × Fin T) ↪ Sym2 V where
  toFun x := s.edgeEmbedding (x.1,(x.2,f x.2))
  inj' := by
    intro x y h
    have hh := s.edgeEmbedding.injective h
    exact Prod.ext (congrArg (fun z : Fin 2 × (Fin T × Fin B) => z.1) hh)
      (congrArg (fun z : Fin 2 × (Fin T × Fin B) => z.2.1) hh)

noncomputable def usedEdges (s : BlockSystem V T B) : Finset (Sym2 V) :=
  univ.map s.edgeEmbedding
noncomputable def selectedEdges (s : BlockSystem V T B) (f : Fin T → Fin B) : Finset (Sym2 V) :=
  univ.map (s.selectedEmbedding f)

lemma used_card (s : BlockSystem V T B) : s.usedEdges.card = 2*T*B := by
  simp [usedEdges, mul_assoc]
lemma selected_card (s : BlockSystem V T B) (f : Fin T → Fin B) :
    (s.selectedEdges f).card = 2*T := by simp [selectedEdges]

lemma selected_subset (s : BlockSystem V T B) (f : Fin T → Fin B) :
    s.selectedEdges f ⊆ s.usedEdges := by
  intro e he
  rcases mem_map.mp he with ⟨x,_,rfl⟩
  apply mem_map.mpr
  exact ⟨(x.1,(x.2,f x.2)),mem_univ _,rfl⟩

lemma used_nondiag (s : BlockSystem V T B) (e : Sym2 V) (he : e ∈ s.usedEdges) :
    ¬e.IsDiag := by
  rcases mem_map.mp he with ⟨x,_,rfl⟩
  have hx : s.edgeEmbedding x = s(s.hubs x.1,s.leaves x.2) := rfl
  rw [hx,Sym2.mk_isDiag_iff]
  exact s.disjoint x.1 x.2

lemma selected_mem (s : BlockSystem V T B) (f : Fin T → Fin B)
    (k : Fin 2) (i : Fin T) (j : Fin B) :
    s.edgeEmbedding (k,(i,j)) ∈ s.selectedEdges f ↔ j=f i := by
  constructor
  · intro h
    rcases mem_map.mp h with ⟨x,_,hx⟩
    have hh := s.edgeEmbedding.injective hx
    have hi : x.2=i := congrArg (fun z => z.2.1) hh
    have hj : f x.2=j := congrArg (fun z => z.2.2) hh
    rw [hi] at hj
    exact hj.symm
  · intro h
    apply mem_map.mpr
    refine ⟨(k,i),mem_univ _,?_⟩
    have hh : s.selectedEmbedding f (k,i) = s.edgeEmbedding (k,(i,f i)) := rfl
    simpa only [h] using hh

noncomputable def pattern (s : BlockSystem V T B) (f : Fin T → Fin B) : Set (SimpleGraph V) :=
  {G | ∀ e ∈ s.usedEdges, e ∈ G.edgeSet ↔ e ∈ s.selectedEdges f}

lemma pattern_measure (s : BlockSystem V T B) (p : unitInterval) (f : Fin T → Fin B) :
    SimpleGraph.binomialRandom V p (s.pattern f) =
      (toNNReal p : ENNReal)^(2*T)*(toNNReal (σ p) : ENNReal)^(2*T*B-2*T) := by
  classical
  rw [pattern, binomial_pattern p s.usedEdges (fun e => e ∈ s.selectedEdges f) s.used_nondiag]
  rw [Finset.prod_ite]
  have hi : s.usedEdges.filter (fun e => e ∈ s.selectedEdges f) = s.selectedEdges f := by
    ext e; simp only [mem_filter]
    exact and_iff_right_of_imp (fun h => s.selected_subset f h)
  have ho : s.usedEdges.filter (fun e => e ∉ s.selectedEdges f) = s.usedEdges \ s.selectedEdges f := by
    ext e; simp
  rw [hi,ho]
  simp only [prod_const, card_sdiff_of_subset (s.selected_subset f),s.used_card,s.selected_card]

end BlockSystem
end UpperTailResearch

namespace UpperTailResearch
open MeasureTheory MeasureTheory.Measure ProbabilityTheory unitInterval
open scoped BigOperators
open Finset

lemma graph_set_measurable {V : Type*} [Fintype V] (S : Set (SimpleGraph V)) :
    MeasurableSet S := by
  classical
  letI : MeasurableSingletonClass (SimpleGraph V) := ⟨graph_singleton_measurable⟩
  exact S.toFinite.measurableSet

namespace BlockSystem
variable {V : Type*} [Fintype V] [DecidableEq V] {T B : ℕ}

lemma pattern_real (s : BlockSystem V T B) (p : unitInterval) (f : Fin T → Fin B) :
    (SimpleGraph.binomialRandom V p).real (s.pattern f) =
      (p : ℝ)^(2*T)*(1-(p : ℝ))^(2*T*B-2*T) := by
  simp [measureReal_def, s.pattern_measure p f]

lemma patterns_disjoint (s : BlockSystem V T B) : Pairwise (fun f g : Fin T → Fin B => Disjoint (s.pattern f) (s.pattern g)) := by
  classical
  intro f g hfg
  apply Set.disjoint_left.mpr
  intro G hf hg
  obtain ⟨i,hi⟩ : ∃ i, f i ≠ g i := by
    by_contra h
    push_neg at h
    exact hfg (funext h)
  let e := s.edgeEmbedding ((0 : Fin 2),(i,f i))
  have he : e ∈ s.usedEdges := mem_map.mpr ⟨(0,(i,f i)),mem_univ _,rfl⟩
  have hfp : e ∈ s.selectedEdges f := (s.selected_mem f 0 i (f i)).mpr rfl
  have hgp : e ∈ s.selectedEdges g := (hg e he).mp ((hf e he).mpr hfp)
  exact hi ((s.selected_mem g 0 i (f i)).mp hgp)

lemma pattern_union_real (s : BlockSystem V T B) (p : unitInterval) :
    (SimpleGraph.binomialRandom V p).real (⋃ f : Fin T → Fin B, s.pattern f) =
      ((B : ℝ)*(p : ℝ)^2*(1-(p : ℝ))^(2*B-2))^T := by
  classical
  rw [measureReal_iUnion_fintype s.patterns_disjoint (fun f => graph_set_measurable _)]
  simp_rw [s.pattern_real]
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  have he : 2*T*B-2*T = (2*B-2)*T := by
    rw [Nat.sub_mul]
    congr 1 <;> ring
  rw [he,pow_mul,pow_mul,mul_pow,mul_pow]
  ring

def commonEvent (s : BlockSystem V T B) : Set (SimpleGraph V) :=
  {G | ∃ l : Fin T ↪ V, ∀ k i, G.Adj (s.hubs k) (l i)}

lemma pattern_union_subset (s : BlockSystem V T B) :
    (⋃ f : Fin T → Fin B, s.pattern f) ⊆ s.commonEvent := by
  classical
  intro G hG
  rcases Set.mem_iUnion.mp hG with ⟨f,hf⟩
  let l : Fin T ↪ V := ⟨fun i => s.leaves (i,f i), by
    intro i j hh
    exact congrArg Prod.fst (s.leaves.injective hh)⟩
  refine ⟨l,?_⟩
  intro k i
  have he : s.edgeEmbedding (k,(i,f i)) ∈ s.usedEdges :=
    mem_map.mpr ⟨(k,(i,f i)),mem_univ _,rfl⟩
  have hp := (s.selected_mem f k i (f i)).mpr rfl
  have hh := (hf _ he).mpr hp
  exact hh

lemma commonEvent_lower (s : BlockSystem V T B) (p : unitInterval) :
    ((B : ℝ)*(p : ℝ)^2*(1-(p : ℝ))^(2*B-2))^T ≤
      (SimpleGraph.binomialRandom V p).real s.commonEvent := by
  rw [← s.pattern_union_real p]
  exact measureReal_mono s.pattern_union_subset

noncomputable def of_card_le {n T B : ℕ} (h : 2+T*B ≤ n) : BlockSystem (Fin n) T B := by
  classical
  let e : (Fin 2 ⊕ (Fin T × Fin B)) ↪ Fin n := Classical.choice
    (Function.Embedding.nonempty_of_card_le (by simpa using h))
  exact {
    hubs := ⟨fun k => e (Sum.inl k), by intro k l hh; exact Sum.inl.inj (e.injective hh)⟩
    leaves := ⟨fun x => e (Sum.inr x), by intro x y hh; exact Sum.inr.inj (e.injective hh)⟩
    disjoint := by intro k x hh; have he := e.injective hh; cases he }

end BlockSystem
end UpperTailResearch


namespace UpperTailResearch
open Finset
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V] {T : ℕ}

noncomputable def commonMap (h : Fin 2 ↪ V) (l : Fin T ↪ V)
    (o : Equiv.Perm (Fin 2)) (r : Fin 3 ↪ Fin T) : Fin 5 → V :=
  ![h (o 0),h (o 1),l (r 0),l (r 1),l (r 2)]

lemma commonMap_injective (h : Fin 2 ↪ V) (l : Fin T ↪ V)
    (hd : ∀ k i, h k ≠ l i) (o : Equiv.Perm (Fin 2)) (r : Fin 3 ↪ Fin T) :
    Function.Injective (commonMap h l o r) := by
  have he : commonMap h l o r =
      (Sum.elim (fun k => h (o k)) (fun i => l (r i))) ∘
        (finSumFinEquiv : Fin 2 ⊕ Fin 3 ≃ Fin 5).symm := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact ((h.injective.comp o.injective).sumElim (l.injective.comp r.injective)
    (fun k i => hd _ _)).comp (finSumFinEquiv.symm.injective)


noncomputable def commonCopy (G : SimpleGraph V) (h : Fin 2 ↪ V) (l : Fin T ↪ V)
    (ha : ∀ k i, G.Adj (h k) (l i)) (o : Equiv.Perm (Fin 2)) (r : Fin 3 ↪ Fin T) :
    SimpleGraph.Copy K23 G where
  toHom := {
    toFun := commonMap h l o r
    map_rel' := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> norm_num [K23] at hij
      all_goals first | exact ha _ _ | exact G.adj_symm (ha _ _) }
  injective' := commonMap_injective h l (fun k i => G.ne_of_adj (ha k i)) o r


lemma commonCopy_injective (G : SimpleGraph V) (h : Fin 2 ↪ V) (l : Fin T ↪ V)
    (ha : ∀ k i, G.Adj (h k) (l i)) :
    Function.Injective (fun x : Equiv.Perm (Fin 2) × (Fin 3 ↪ Fin T) =>
      commonCopy G h l ha x.1 x.2) := by
  rintro ⟨o,r⟩ ⟨o',r'⟩ hh
  have h0 := congrArg (fun f : SimpleGraph.Copy K23 G => f 0) hh
  have h1 := congrArg (fun f : SimpleGraph.Copy K23 G => f 1) hh
  have h2 := congrArg (fun f : SimpleGraph.Copy K23 G => f 2) hh
  have h3 := congrArg (fun f : SimpleGraph.Copy K23 G => f 3) hh
  have h4 := congrArg (fun f : SimpleGraph.Copy K23 G => f 4) hh
  simp only [commonCopy,commonMap,SimpleGraph.Copy.coe_mk] at h0 h1 h2 h3 h4
  have ho : o=o' := by
    apply Equiv.ext
    intro i
    fin_cases i
    · exact h.injective h0
    · exact h.injective h1
  have hr : r=r' := by
    apply DFunLike.ext
    intro i
    fin_cases i
    · exact l.injective h2
    · exact l.injective h3
    · exact l.injective h4
  exact Prod.ext ho hr


-- Keep the enumeration instance explicit; resynthesizing it makes conversion
-- unfold the large graph-homomorphism enumeration unnecessarily.
lemma card_explicit_nat (A : Type*) (I : Fintype A) :
    @Fintype.card A I = Nat.card A :=
  (@Nat.card_eq_fintype_card A I).symm

set_option maxHeartbeats 200000 in
lemma common_copy_lower (G : SimpleGraph V) (h : Fin 2 ↪ V) (l : Fin T ↪ V)
    (ha : ∀ k i, G.Adj (h k) (l i)) :
    2*T.descFactorial 3 ≤ G.labelledCopyCount K23 := by
  haveI : Finite (SimpleGraph.Copy K23 G) := by
    classical
    infer_instance
  have hcard := Nat.card_le_card_of_injective
    (fun x : Equiv.Perm (Fin 2) × (Fin 3 ↪ Fin T) => commonCopy G h l ha x.1 x.2)
    (commonCopy_injective G h l ha)
  have hlabel : G.labelledCopyCount K23 = Nat.card (SimpleGraph.Copy K23 G) := by
    classical
    unfold SimpleGraph.labelledCopyCount
    apply card_explicit_nat
  have hsource : Nat.card (Equiv.Perm (Fin 2) × (Fin 3 ↪ Fin T)) =
      2*T.descFactorial 3 := by
    rw [Nat.card_prod,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
      Fintype.card_perm,Fintype.card_embedding_eq]
    norm_num
  rw [hsource,←hlabel] at hcard
  exact hcard


end UpperTailResearch

namespace UpperTailResearch
open MeasureTheory ProbabilityTheory unitInterval
open Finset
open scoped BigOperators

lemma upperTail_eq_measure (n : ℕ) (p : unitInterval) (δ : ℝ) :
    Model.upperTail K23 n p δ = (SimpleGraph.binomialRandom (Fin n) p).real
      {G | (1+δ)*(n:ℝ)^5*(p:ℝ)^K23.edgeSet.ncard ≤ (G.labelledCopyCount K23:ℝ)} := by
  classical
  let S : Finset (SimpleGraph (Fin n)) := univ.filter (fun G =>
    (1+δ)*(n:ℝ)^5*(p:ℝ)^K23.edgeSet.ncard ≤ (G.labelledCopyCount K23:ℝ))
  have hS : (S : Set (SimpleGraph (Fin n))) =
      {G | (1+δ)*(n:ℝ)^5*(p:ℝ)^K23.edgeSet.ncard ≤ (G.labelledCopyCount K23:ℝ)} := by
    ext G; simp [S]
  have hh := binomial_real_finset p S
  rw [hS] at hh
  simpa only [Model.upperTail,S,sum_filter,Fintype.card_fin] using hh.symm

lemma commonEvent_in_tail {n T B : ℕ} (sys : BlockSystem (Fin n) T B) (p δ : ℝ)
    (hT : (1+δ)*(n:ℝ)^5*p^K23.edgeSet.ncard ≤ (2*T.descFactorial 3:ℕ)) :
    sys.commonEvent ⊆
      {G | (1+δ)*(n:ℝ)^5*p^K23.edgeSet.ncard ≤ (G.labelledCopyCount K23:ℝ)} := by
  intro G hG
  rcases hG with ⟨l,hl⟩
  have hh := common_copy_lower G sys.hubs l hl
  have hh' : (2*T.descFactorial 3:ℕ) ≤ (G.labelledCopyCount K23:ℝ) := by exact_mod_cast hh
  exact hT.trans hh'

lemma tail_block_lower (u : ℕ) (hu : 1000000 ≤ u) :
    (1/(32*(2*u:ℝ)^64))^(4*(2*u)^64+2) ≤
      Model.upperTail K23 ((2*u)^96) (1/(2*u:ℝ)^48) 127 := by
  classical
  let s : ℕ := 2*u
  let T : ℕ := 4*s^64+2
  let B : ℕ := 2^28*u^32
  let p : ℝ := 1/(s:ℝ)^48
  have hs2 : (2:ℝ) ≤ s := by dsimp [s]; push_cast; exact_mod_cast (by omega : 2 ≤ 2*u)
  have hp : p ∈ Set.Ioo 0 1 := scalar_parameter_prob s hs2
  let pI : unitInterval := ⟨p,hp.1.le,hp.2.le⟩
  let sys : BlockSystem (Fin (s^96)) T B := BlockSystem.of_card_le
    (block_card_budget u (by omega))
  have hB : (B:ℝ)=(s:ℝ)^32/16 := by
    dsimp [B,s]
    push_cast
    norm_num [mul_pow] <;> ring
  have hbase := block_base_lower (s:ℝ) hs2 B hB
  have hpow := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1/(32*(s:ℝ)^64)) hbase T
  have hsys := sys.commonEvent_lower pI
  have hT : (1+(127:ℝ))*((s^96:ℕ):ℝ)^5*(pI:ℝ)^K23.edgeSet.ncard ≤
      (2*T.descFactorial 3:ℕ) := by
    have hid : (1+(127:ℝ))*((s^96:ℕ):ℝ)^5*(pI:ℝ)^K23.edgeSet.ncard =
        128*(s:ℝ)^192 := by
      rw [K23_edge_count]
      dsimp [pI,p]
      push_cast
      have hs0 : (0:ℝ)<s := by linarith
      field_simp <;> ring
    rw [hid]
    conv_rhs => rw [Nat.cast_mul]
    norm_num only [Nat.cast_ofNat]
    exact common_threshold_lower s
  have hinc := commonEvent_in_tail sys (pI:ℝ) 127 hT
  have hmono := measureReal_mono (μ := SimpleGraph.binomialRandom (Fin (s^96)) pI) hinc
  rw [←upperTail_eq_measure] at hmono
  change ((B:ℝ)*p^2*(1-p)^(2*B-2))^T ≤
    (SimpleGraph.binomialRandom (Fin (s^96)) pI).real sys.commonEvent at hsys
  have hh := hpow.trans (hsys.trans hmono)
  have hpI : (pI:ℝ)=1/(2*u:ℝ)^48 := by
    change 1/(s:ℝ)^48=1/(2*u:ℝ)^48
    simp only [s,Nat.cast_mul,Nat.cast_ofNat]
  have hscast : (s:ℝ)=2*(u:ℝ) := by simp only [s,Nat.cast_mul,Nat.cast_ofNat]
  change (1/(32*(s:ℝ)^64))^T ≤ Model.upperTail K23 (s^96) (pI:ℝ) 127 at hh
  rw [hpI,hscast] at hh
  exact hh

lemma tail_log_bound (u : ℕ) (hu : 1000000 ≤ u) :
    -Real.log (Model.upperTail K23 ((2*u)^96) (1/(2*u:ℝ)^48) 127) ≤
      280*(2*u:ℝ)^64*Real.log (2*u) := by
  have hs : (1000000:ℝ) ≤ 2*u := by exact_mod_cast (by omega : 1000000 ≤ 2*u)
  apply block_log_upper (2*u:ℝ) hs (4*(2*u)^64+2) _ _ (tail_block_lower u hu)
  push_cast
  rfl

end UpperTailResearch

namespace UpperTailResearch.Model
open Filter
open scoped Topology

def Claim : Prop := ∀ (v : ℕ) (H : SimpleGraph (Fin v)) [DecidableRel H.Adj],
    StrictlyBalanced H → 0 < H.maxDegree → 1 < fractionalIndependence H →
    ∀ (ε δ : ℝ), ε ∈ Set.Ioo 0 1 → 0 < δ →
    ∀ p : ℕ → ℝ, (∀ n, p n ∈ Set.Ioo 0 1) →
      Tendsto (fun n : ℕ => p n / (n : ℝ)^(-(1 : ℝ) / H.maxDegree)) atTop (𝓝 0) →
      Tendsto (fun n : ℕ =>
        (Real.log n)^(fractionalIndependence H / (fractionalIndependence H-1)) /
          ((n : ℝ)^v * p n ^ H.edgeSet.ncard)) atTop (𝓝 0) →
      ∀ᶠ n in atTop,
        (1-ε) * variationalCost H n (p n) (δ*(1-ε)) ≤ -Real.log (upperTail H n (p n) δ) ∧
        -Real.log (upperTail H n (p n) δ) ≤ (1+ε) * variationalCost H n (p n) (δ*(1+ε))
end UpperTailResearch.Model

namespace UpperTailResearch
open Filter
open scoped Topology

lemma root_false : ¬ Model.Claim := by
  intro hMain
  have hbal : Model.StrictlyBalanced K23 := K23_strict_balance
  have hdegree : 0 < K23.maxDegree := by rw [K23_max_degree]; norm_num
  have hfrac : 1 < Model.fractionalIndependence K23 := lt_of_lt_of_le (by norm_num : (1:ℝ)<3) K23_fraction_ge
  have hfirst : Tendsto (fun n : ℕ => pfun n/(n:ℝ)^(-(1:ℝ)/K23.maxDegree)) atTop (𝓝 0) := by
    simpa only [K23_max_degree,Nat.cast_ofNat] using pfun_first_limit
  have hsecond : Tendsto (fun n : ℕ =>
      (Real.log n)^(Model.fractionalIndependence K23/(Model.fractionalIndependence K23-1))/
        ((n:ℝ)^5*pfun n^K23.edgeSet.ncard)) atTop (𝓝 0) := by
    simpa only [K23_edge_count] using pfun_second_limit
      (Model.fractionalIndependence K23/(Model.fractionalIndependence K23-1))
  have he := hMain 5 K23 hbal hdegree hfrac (1/16) 127 (by norm_num) (by norm_num)
    pfun pfun_bounds hfirst hsecond
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  let u : ℕ := max N 1000000
  let s : ℕ := 2*u
  have hu : 1000000 ≤ u := le_max_right _ _
  have hs : 1000000 ≤ s := by dsimp [s]; omega
  have hs2 : 2 ≤ s := by omega
  have hn : N ≤ s^96 := by
    have hh := le_self_pow₀ (by omega : 1 ≤ s) (by norm_num : 96 ≠ 0)
    have hNu : N ≤ u := le_max_left _ _
    dsimp [s] at *
    omega
  have hc := (hN (s^96) hn).1
  rw [pfun_at_power s hs2] at hc
  norm_num only at hc
  have hcost := variational_lower s hs
  have htail : -Real.log (Model.upperTail K23 (s^96) (1/(s:ℝ)^48) 127) ≤
      280*(s:ℝ)^64*Real.log s := by
    simpa only [s,Nat.cast_mul,Nat.cast_ofNat] using tail_log_bound u hu
  have hscaled := mul_le_mul_of_nonneg_left hcost (by norm_num : (0:ℝ) ≤ 15/16)
  have hs0 : (0:ℝ)<s := by exact_mod_cast (by omega : 0<s)
  have hlogs := (scalar_log_bounds (s:ℝ) (by exact_mod_cast hs)).1
  have hpos := mul_pos (pow_pos hs0 64) (by linarith : 0 < Real.log s)
  nlinarith

end UpperTailResearch


theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2503_05311.main) := by
  change ¬ UpperTailResearch.Model.Claim
  exact UpperTailResearch.root_false
