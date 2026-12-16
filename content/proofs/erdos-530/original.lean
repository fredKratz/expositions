/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @mattdorman (upstream commit 1b1722260ba8261df44966f896282daa0a75708b).
Proof from @shubhamphal (PR #181764, commit 17ee34b4011cd676527f3fda79686f22eb4a1aa5).
Source: https://github.com/shubhamphal/open-math-agents/blob/17ee34b4011cd676527f3fda79686f22eb4a1aa5/proofs/erdos-530.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_erdos_530
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Sum



/-!
# Erdős Problem 530 (Part ii) — Disproof of `ℓ(N) ~ N^{1/2}`

For `N : ℕ`, let `ℓ(N)` be the largest `k` such that every `N`-element subset `A ⊂ ℝ` contains a
Sidon subset `S ⊆ A` of size `k`. Riddell (1969) and Erdős (1973, 1980; Erdős Problem #530,
Part ii) asked whether `ℓ(N) ~ N^{1/2}` as `N → ∞`.

We disprove this unconditionally with an explicit constant `c = 1 - 2^{-1050004} < 1` and explicit
threshold `N₀ = 2^{29400300}`: for every `N ≥ 2^{29400300}`, there exists `A ⊆ {1, …, 2N}` of
cardinality `N` every Sidon subset of which has cardinality strictly less than `c √N`. In
particular `ℓ(N) / √N < 1 - 2^{-1050004}` for all `N ≥ 2^{29400300}`, so `ℓ(N) / √N` does not
converge to `1` and `ℓ(N)` is not asymptotically equivalent to `√N`.

The proof is completely elementary and self-contained on top of finite sums, Cauchy–Schwarz, and
the binomial theorem:
1. Finite discrete product probability on `Ω.powerset` (zero measure theory).
2. A dimension-free branching-transcript lemma bounding the hitting-number drop of any rank-`≤ r`
   hypergraph under `δ`-percolation.
3. Sliding-window second-moment identities (including boundary ramps) showing that every Sidon set
   `S ⊆ [1, M]` of size `⌈(1 - 5δ/8)√M⌉` is covered by a sub-exponential family of canonical
   degree-`1` extension containers of size at most `(1 + 84000 δ)√M`.
4. Percolation on `[1, M]` (`M = ⌊N / (1 - δ - δ²)⌋`) with retention probability `1 - δ`.
-/


open Finset

/-- A Sidon set is a set such that all pairwise sums of elements are distinct apart from
coincidences forced by the commutativity of addition (matching `FormalConjecturesForMathlib`). -/
def IsSidon {α : Type*} [AddCommMonoid α] (A : Set α) : Prop :=
  ∀ᵉ (i₁ ∈ A) (j₁ ∈ A) (i₂ ∈ A) (j₂ ∈ A),
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

namespace Erdos530

/-- `HasSidonSubsetOfCard A k` holds if `A` contains a Sidon subset of cardinality `k`
(matching Formal Conjectures `ErdosProblems/530.lean`). -/
def HasSidonSubsetOfCard (A : Finset ℝ) (k : ℕ) : Prop :=
  ∃ S : Finset ℝ, S ⊆ A ∧ IsSidon (S : Set ℝ) ∧ S.card = k

/-- `UniformSidonSubsetSize N k` holds if every `N`-element `A : Finset ℝ` contains a Sidon subset
of cardinality `k` (matching Formal Conjectures `ErdosProblems/530.lean`). -/
def UniformSidonSubsetSize (N k : ℕ) : Prop :=
  ∀ A : Finset ℝ, A.card = N → HasSidonSubsetOfCard A k

/-- `ell N` (`ℓ(N)`) is the largest `k ≤ N` such that every `N`-element `A : Finset ℝ` contains a
Sidon subset of cardinality `k` (matching Formal Conjectures `ErdosProblems/530.lean`). -/
noncomputable def ell (N : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (UniformSidonSubsetSize N) N

/-- `HasSidonCoverOfCardAtMost A k` holds if `A` is the union of at most `k` Sidon subsets
(matching Formal Conjectures `ErdosProblems/530.lean`, Alon–Erdős 1985 variant). -/
def HasSidonCoverOfCardAtMost (A : Finset ℝ) (k : ℕ) : Prop :=
  ∃ C : Finset (Finset ℝ),
    C.card ≤ k ∧ (∀ S ∈ C, S ⊆ A ∧ IsSidon (S : Set ℝ)) ∧ C.biUnion id = A

/-- `UniformSidonCoverBound N k` holds if every `N`-element `A : Finset ℝ` can be covered by at
most `k` Sidon subsets (matching Formal Conjectures `ErdosProblems/530.lean`). -/
def UniformSidonCoverBound (N k : ℕ) : Prop :=
  ∀ A : Finset ℝ, A.card = N → HasSidonCoverOfCardAtMost A k

/-- A finite set `S : Finset ℝ` is Sidon if `a + b = c + d` with `a, b, c, d ∈ S` forces
`{a, b} = {c, d}`. -/
def IsSidonFinset (S : Finset ℝ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- `sidonMinMax N` (`ℓ(N)`) is the largest `k : ℕ` such that every `N`-element `A : Finset ℝ`
contains a Sidon subset of cardinality `k`. -/
noncomputable def sidonMinMax (N : ℕ) : ℕ :=
  sSup {k : ℕ | ∀ A : Finset ℝ, A.card = N → ∃ S ⊆ A, S.card = k ∧ IsSidonFinset S}

/-- Erdős Problem #530, Part ii: the assertion that `ℓ(N) / √N → 1` as `N → ∞`. -/
def Erdos530Part2 : Prop :=
  Filter.Tendsto (fun N : ℕ ↦ (sidonMinMax N : ℝ) / Real.sqrt N) Filter.atTop (nhds 1)

/-! ### Section 1: Fixed Constants, Elementary Real Estimates, and Integer Sidon Sets -/

section Prelim

private noncomputable def δ₀ : ℝ := (2 : ℝ) ^ (-1050000 : ℤ)
private noncomputable def c₀ : ℝ := 1 - (2 : ℝ) ^ (-1050004 : ℤ)
private noncomputable def τ₀ : ℝ := (5 / 8 : ℝ) * δ₀
private noncomputable def η₀ : ℝ := 2250 * δ₀
private noncomputable def ε₀ : ℝ := (45 / 4 : ℝ) * δ₀
private def K₀ : ℕ := 84000
private def mε : ℕ := 336000

private lemma δ₀_pos : 0 < δ₀ := by unfold δ₀; positivity

private lemma δ₀_le_zpow {k : ℤ} (hk : -1050000 ≤ k) : δ₀ ≤ (2 : ℝ) ^ k :=
  zpow_le_zpow_right₀ (by norm_num) hk

private lemma δ₀_lt_inv_million : δ₀ < 1 / 1000000 :=
  lt_of_le_of_lt (δ₀_le_zpow (k := -20) (by norm_num)) (by norm_num)

private lemma δ₀_le_one : δ₀ ≤ 1 := le_of_lt (lt_trans δ₀_lt_inv_million (by norm_num))

private lemma c₀_eq : c₀ = 1 - δ₀ / 16 := by
  have h : (2 : ℝ) ^ (-1050004 : ℤ) = δ₀ * (2 : ℝ) ^ (-4 : ℤ) := by
    rw [δ₀, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  rw [c₀, h]; norm_num; ring

private lemma η₀_eq : η₀ = 3600 * τ₀ := by unfold η₀ τ₀; ring
private lemma ε₀_eq : ε₀ = η₀ / 200 := by unfold ε₀ η₀; ring

private lemma τ₀_pos : 0 < τ₀ := by unfold τ₀; linarith [δ₀_pos]
private lemma η₀_pos : 0 < η₀ := by unfold η₀; linarith [δ₀_pos]
private lemma ε₀_pos : 0 < ε₀ := by unfold ε₀; linarith [δ₀_pos]

private lemma τ₀_lt : τ₀ < 1 / 1000000 := by unfold τ₀; linarith [δ₀_lt_inv_million]

private lemma η₀_lt_quarter : η₀ < 1 / 4 := by
  unfold η₀; linarith [δ₀_lt_inv_million]

/-- Threshold hypothesis `M ≥ 2^{29400300}` packaged without carrying the large numeral into
downstream linear-arithmetic contexts. -/
private def BigM (M : ℕ) : Prop :=
  1024 ≤ M ∧ (2 : ℝ) ^ (300 : ℤ) * δ₀ ^ (-28 : ℤ) ≤ (M : ℝ)

private lemma bigM_of_ge {M : ℕ} (hM : 2 ^ 29400300 ≤ M) : BigM M := by
  refine ⟨?_, ?_⟩
  · have hle : ∀ k : ℕ, 10 ≤ k → 1024 ≤ 2 ^ k := fun k hk ↦
      (show 1024 ≤ 2 ^ 10 by decide).trans (Nat.pow_le_pow_right (by decide) hk)
    exact (hle 29400300 (by omega)).trans hM
  · have h1 : ((2 ^ 29400300 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast] at h1
    refine le_trans ?_ h1
    rw [δ₀, ← zpow_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact le_of_eq (congr_arg ((2 : ℝ) ^ ·) (by norm_num))

private lemma BigM.mono {M M' : ℕ} (h : BigM M) (hle : M ≤ M') : BigM M' :=
  ⟨h.1.trans hle, h.2.trans (Nat.cast_le.mpr hle)⟩

private lemma nat_ge_of_N0 {M : ℕ} (hM : BigM M) : 1024 ≤ M := hM.1

private lemma zpow_δ₀_mono {a b : ℤ} (hab : b ≤ a) : δ₀ ^ (-b) ≤ δ₀ ^ (-a) := by
  have h1 : (1 : ℝ) ≤ δ₀⁻¹ := (one_le_inv₀ δ₀_pos).mpr δ₀_le_one
  simpa only [zpow_neg, inv_zpow'] using zpow_le_zpow_right₀ h1 hab

private lemma cast_ge_pow_δ₀ {M : ℕ} (hM : BigM M) {a b : ℤ}
    (ha : a ≤ 300) (hb : b ≤ 28) :
    (2 : ℝ) ^ a * δ₀ ^ (-b) ≤ (M : ℝ) :=
  le_trans (mul_le_mul (zpow_le_zpow_right₀ (by norm_num) ha) (zpow_δ₀_mono hb)
    (zpow_nonneg δ₀_pos.le _) (by positivity)) hM.2

private lemma sqrt_ge_N0 {M : ℕ} (hM : BigM M) :
    (2 : ℝ) ^ (150 : ℤ) * δ₀ ^ (-14 : ℤ) ≤ Real.sqrt M := by
  refine Real.le_sqrt_of_sq_le (le_trans ?_ hM.2)
  rw [mul_pow, ← zpow_natCast ((2 : ℝ) ^ _), ← zpow_mul,
    ← zpow_natCast (δ₀ ^ _), ← zpow_mul]
  exact le_of_eq (congr_arg₂ (· * ·) (by norm_num) (by norm_num))

private lemma sqrt_ge_pow_δ₀ {M : ℕ} (hM : BigM M) {a b : ℤ}
    (ha : a ≤ 150) (hb : b ≤ 14) :
    (2 : ℝ) ^ a * δ₀ ^ (-b) ≤ Real.sqrt M :=
  le_trans (mul_le_mul (zpow_le_zpow_right₀ (by norm_num) ha) (zpow_δ₀_mono hb)
    (zpow_nonneg δ₀_pos.le _) (by positivity)) (sqrt_ge_N0 hM)

private lemma one_le_δ₀_neg {b : ℤ} (hb : 0 ≤ b) : (1 : ℝ) ≤ δ₀ ^ (-b) := by
  simpa using zpow_δ₀_mono (b := 0) hb

private lemma exp_le_one_add_add_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t ≤ 1 + t + t ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := t) (by rw [abs_of_nonneg ht0]; exact ht1)
  linarith [(abs_le.mp h).2]

private lemma exp_one_lt_three : Real.exp 1 < 3 :=
  lt_trans Real.exp_one_lt_d9 (by norm_num)

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 :=
  lt_trans (by norm_num) Real.log_two_gt_d9

private lemma log_le_sixteen_rpow {y : ℝ} (hy : 1 ≤ y) :
    Real.log y ≤ 16 * y ^ (1 / 16 : ℝ) := by
  have hy0 : 0 ≤ y := by linarith
  set z : ℝ := y ^ (1 / 16 : ℝ)
  have hz_pos : 0 < z := Real.rpow_pos_of_pos (by linarith) _
  have hz_pow : z ^ (16 : ℕ) = y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0]; norm_num
  have hlog : Real.log y = 16 * Real.log z := by
    rw [← hz_pow, Real.log_pow]; norm_num
  linarith [Real.log_le_sub_one_of_pos hz_pos]

private lemma IsSidon.subset {α : Type*} [AddCommMonoid α] {A B : Set α}
    (hB : IsSidon B) (hAB : A ⊆ B) : IsSidon A :=
  fun i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ h ↦ hB i₁ (hAB hi₁) j₁ (hAB hj₁) i₂ (hAB hi₂) j₂ (hAB hj₂) h

private def IsSidonInt (S : Finset ℤ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

private lemma IsSidonInt.subset {S T : Finset ℤ} (hT : IsSidonInt T) (hST : S ⊆ T) :
    IsSidonInt S :=
  fun a ha b hb c hc d hd h ↦ hT a (hST ha) b (hST hb) c (hST hc) d (hST hd) h

private lemma IsSidonInt.diff_eq {S : Finset ℤ} (hS : IsSidonInt S) {a₁ a₂ b₁ b₂ : ℤ}
    (ha₁ : a₁ ∈ S) (ha₂ : a₂ ∈ S) (hb₁ : b₁ ∈ S) (hb₂ : b₂ ∈ S)
    (hne : a₁ - a₂ ≠ 0) (heq : a₁ - a₂ = b₁ - b₂) :
    a₁ = b₁ ∧ a₂ = b₂ := by
  rcases hS a₁ ha₁ b₂ hb₂ b₁ hb₁ a₂ ha₂ (by omega) with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact ⟨h1, h2.symm⟩
  · exfalso; exact hne (by omega)

end Prelim

/-! ### Section 2: Finite Discrete Product Probability on Powersets (Lemma 1) -/

section FinProb

private noncomputable def finWeight {α : Type*} (Ω : Finset α) (p : ℝ) (A : Finset α) : ℝ :=
  p ^ A.card * (1 - p) ^ (Ω.card - A.card)

private noncomputable def finProb {α : Type*} (Ω : Finset α) (p : ℝ)
    (P : Finset α → Prop) : ℝ :=
  open scoped Classical in
  ∑ A ∈ Ω.powerset with P A, finWeight Ω p A

private lemma finWeight_nonneg {α : Type*} {Ω : Finset α} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset α) : 0 ≤ finWeight Ω p A :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)

private lemma finProb_nonneg {α : Type*} {Ω : Finset α} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P : Finset α → Prop) : 0 ≤ finProb Ω p P := by
  classical
  exact sum_nonneg fun A _ ↦ finWeight_nonneg hp0 hp1 A

private lemma sum_powerset_pow_mul_pow {α : Type*} (Ω : Finset α) (a b : ℝ) :
    ∑ A ∈ Ω.powerset, a ^ A.card * b ^ (Ω.card - A.card) = (a + b) ^ Ω.card := by
  rw [Finset.sum_powerset_apply_card (fun j ↦ a ^ j * b ^ (Ω.card - j)), add_pow]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [nsmul_eq_mul]
  ring

private lemma sum_finWeight {α : Type*} (Ω : Finset α) (p : ℝ) :
    ∑ A ∈ Ω.powerset, finWeight Ω p A = 1 := by
  unfold finWeight
  rw [sum_powerset_pow_mul_pow, add_sub_cancel, one_pow]

private lemma finProb_mono {α : Type*} {Ω : Finset α} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {P Q : Finset α → Prop}
    (h : ∀ A ⊆ Ω, P A → Q A) : finProb Ω p P ≤ finProb Ω p Q := by
  classical
  refine sum_le_sum_of_subset_of_nonneg (fun A hA ↦ ?_) fun A _ _ ↦ finWeight_nonneg hp0 hp1 A
  rw [mem_filter, mem_powerset] at hA ⊢
  exact ⟨hA.1, h A hA.1 hA.2⟩

private lemma finProb_eq_zero {α : Type*} {Ω : Finset α} {p : ℝ} {P : Finset α → Prop}
    (h : ∀ A ⊆ Ω, ¬ P A) : finProb Ω p P = 0 := by
  classical
  refine sum_eq_zero fun A hA ↦ ?_
  rw [mem_filter, mem_powerset] at hA
  exact (h A hA.1 hA.2).elim

private lemma finProb_exists_le {α : Type*} {ι : Type*} {Ω : Finset α} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (I : Finset ι) (P : ι → Finset α → Prop) :
    finProb Ω p (fun A ↦ ∃ i ∈ I, P i A) ≤ ∑ i ∈ I, finProb Ω p (P i) := by
  classical
  have hsub : ({A ∈ Ω.powerset | ∃ i ∈ I, P i A} : Finset (Finset α)) =
      I.biUnion fun i ↦ {A ∈ Ω.powerset | P i A} := by
    ext A; simp only [mem_filter, mem_biUnion]
    exact ⟨fun ⟨hA, i, hi, hP⟩ ↦ ⟨i, hi, hA, hP⟩, fun ⟨i, hi, hA, hP⟩ ↦ ⟨hA, i, hi, hP⟩⟩
  simp only [finProb]
  rw [hsub]
  calc
    ∑ A ∈ I.biUnion (fun i ↦ {A ∈ Ω.powerset | P i A}), finWeight Ω p A
      ≤ ∑ A ∈ I.biUnion (fun i ↦ {A ∈ Ω.powerset | P i A}),
          ∑ i ∈ I, if P i A then finWeight Ω p A else 0 := by
        refine sum_le_sum fun A hA ↦ ?_
        obtain ⟨i, hi, hAf⟩ := mem_biUnion.mp hA
        have hPi := (mem_filter.mp hAf).2
        have hle := single_le_sum (f := fun j ↦ if P j A then finWeight Ω p A else 0)
          (fun j _ ↦ by by_cases h : P j A <;> simp [h, finWeight_nonneg hp0 hp1 A]) hi
        simpa only [if_pos hPi] using hle
    _ = ∑ i ∈ I, ∑ A ∈ I.biUnion (fun j ↦ {A ∈ Ω.powerset | P j A}) with P i A,
          finWeight Ω p A := by
        rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ (sum_filter _ _).symm
    _ ≤ ∑ i ∈ I, ∑ A ∈ {A ∈ Ω.powerset | P i A}, finWeight Ω p A := by
        refine sum_le_sum fun i _ ↦
          sum_le_sum_of_subset_of_nonneg (fun A hA ↦ ?_) fun A _ _ ↦ finWeight_nonneg hp0 hp1 A
        obtain ⟨hbi, hPi⟩ := mem_filter.mp hA
        obtain ⟨_, _, hAf⟩ := mem_biUnion.mp hbi
        exact mem_filter.mpr ⟨(mem_filter.mp hAf).1, hPi⟩

private lemma finProb_exists_not_and_not {α : Type*} {Ω : Finset α} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {P₁ P₂ : Finset α → Prop}
    (hlt : finProb Ω p P₁ + finProb Ω p P₂ < 1) :
    ∃ A ⊆ Ω, ¬ P₁ A ∧ ¬ P₂ A := by
  classical
  by_contra! hall
  have h1 : (1 : ℝ) ≤ finProb Ω p P₁ + finProb Ω p P₂ := by
    rw [← sum_finWeight Ω p]
    set S₁ : Finset (Finset α) := {A ∈ Ω.powerset | P₁ A}
    set S₂ : Finset (Finset α) := {A ∈ Ω.powerset | P₂ A}
    have hcov : Ω.powerset = S₁ ∪ S₂ := by
      ext A
      simp only [S₁, S₂, mem_union, mem_filter, mem_powerset]
      refine ⟨fun hA ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      by_cases hP : P₁ A
      · exact Or.inl ⟨hA, hP⟩
      · exact Or.inr ⟨hA, hall A hA hP⟩
    have hui := sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := finWeight Ω p)
    have hint : 0 ≤ ∑ A ∈ S₁ ∩ S₂, finWeight Ω p A :=
      sum_nonneg fun A _ ↦ finWeight_nonneg hp0 hp1 A
    rw [hcov]
    change ∑ A ∈ S₁ ∪ S₂, finWeight Ω p A ≤
      (∑ A ∈ S₁, finWeight Ω p A) + ∑ A ∈ S₂, finWeight Ω p A
    linarith
  linarith

private lemma sum_powerset_split {α : Type*} [DecidableEq α] {Ω C : Finset α} (hC : C ⊆ Ω)
    (p : ℝ) (g : Finset α → ℝ) :
    ∑ A ∈ Ω.powerset, finWeight Ω p A * g A =
      ∑ A₁ ∈ C.powerset, ∑ A₂ ∈ (Ω \ C).powerset,
        finWeight C p A₁ * finWeight (Ω \ C) p A₂ * g (A₁ ∪ A₂) := by
  rw [← sum_product']
  refine sum_nbij' (fun A ↦ (A ∩ C, A \ C)) (fun q ↦ q.1 ∪ q.2) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    rw [mem_powerset] at hA
    rw [mem_product, mem_powerset, mem_powerset]
    exact ⟨inter_subset_right, sdiff_subset_sdiff hA Subset.rfl⟩
  · intro q hq
    rw [mem_product, mem_powerset, mem_powerset] at hq
    exact mem_powerset.mpr (union_subset (hq.1.trans hC) (hq.2.trans sdiff_subset))
  · intro A _; rw [union_comm, sdiff_union_inter]
  · intro q hq
    rw [mem_product, mem_powerset, mem_powerset] at hq
    have hd1 : Disjoint q.2 C := disjoint_of_subset_left hq.2 sdiff_disjoint
    refine Prod.ext (ext fun a ↦ ?_) (ext fun a ↦ ?_)
    · simp only [mem_inter, mem_union]
      exact ⟨fun ⟨h, haC⟩ ↦ h.elim id fun h2 ↦ (disjoint_left.mp hd1 h2 haC).elim,
        fun h1 ↦ ⟨Or.inl h1, hq.1 h1⟩⟩
    · simp only [mem_sdiff, mem_union]
      exact ⟨fun ⟨h, haC⟩ ↦ h.elim (fun h1 ↦ (haC (hq.1 h1)).elim) id,
        fun h2 ↦ ⟨Or.inr h2, disjoint_left.mp hd1 h2⟩⟩
  · intro A hA
    rw [mem_powerset] at hA
    have huc : (A ∩ C) ∪ (A \ C) = A := by rw [union_comm, sdiff_union_inter]
    have hdA : Disjoint (A ∩ C) (A \ C) := disjoint_sdiff_self_right.mono_left inter_subset_right
    have hac : A.card = (A ∩ C).card + (A \ C).card := by
      conv_lhs => rw [← huc]
      exact card_union_of_disjoint hdA
    have hΩc : (Ω \ C).card + C.card = Ω.card := card_sdiff_add_card_eq_card hC
    have hc1 : (A ∩ C).card ≤ C.card := card_le_card inter_subset_right
    have hc2 : (A \ C).card ≤ (Ω \ C).card := card_le_card (sdiff_subset_sdiff hA Subset.rfl)
    have hsub : Ω.card - A.card = (C.card - (A ∩ C).card) + ((Ω \ C).card - (A \ C).card) := by
      omega
    simp only [finWeight]
    rw [huc, hsub, hac, pow_add, pow_add]
    ring

private lemma finProb_inter {α : Type*} [DecidableEq α] {Ω C : Finset α} (hC : C ⊆ Ω)
    (p : ℝ) (Q : Finset α → Prop) :
    finProb Ω p (fun A ↦ Q (A ∩ C)) = finProb C p Q := by
  classical
  have hrewrite (S : Finset α) (R : Finset α → Prop) :
      finProb S p R = ∑ A ∈ S.powerset, finWeight S p A * (if R A then 1 else 0) := by
    simp [finProb, sum_filter]
  rw [hrewrite, sum_powerset_split hC]
  have hinter {A₁ A₂ : Finset α} (h1 : A₁ ⊆ C) (h2 : A₂ ⊆ Ω \ C) : (A₁ ∪ A₂) ∩ C = A₁ := by
    have hd : Disjoint A₂ C := disjoint_of_subset_left h2 sdiff_disjoint
    ext x; simp only [mem_inter, mem_union]
    exact ⟨fun ⟨hx, hxC⟩ ↦ hx.elim id fun hx2 ↦ (disjoint_left.mp hd hx2 hxC).elim,
      fun hx1 ↦ ⟨Or.inl hx1, h1 hx1⟩⟩
  calc
    ∑ A₁ ∈ C.powerset, ∑ A₂ ∈ (Ω \ C).powerset,
        finWeight C p A₁ * finWeight (Ω \ C) p A₂ * (if Q ((A₁ ∪ A₂) ∩ C) then 1 else 0)
      = ∑ A₁ ∈ C.powerset, finWeight C p A₁ * (if Q A₁ then 1 else 0) *
          ∑ A₂ ∈ (Ω \ C).powerset, finWeight (Ω \ C) p A₂ := by
        refine sum_congr rfl fun A₁ hA₁ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun A₂ hA₂ ↦ ?_
        rw [hinter (mem_powerset.mp hA₁) (mem_powerset.mp hA₂)]
        ring
    _ = finProb C p Q := by
        simp only [sum_finWeight, mul_one, ← hrewrite]

private lemma finProb_subset {α : Type*} {Ω U : Finset α} (hU : U ⊆ Ω) (p : ℝ) :
    finProb Ω p (fun A ↦ U ⊆ A) = p ^ U.card := by
  classical
  let Q : Finset α → Prop := fun B ↦ B = U
  have heq : finProb Ω p (fun A ↦ U ⊆ A) = finProb Ω p (fun A ↦ Q (A ∩ U)) :=
    congr_arg (finProb Ω p) (funext fun A ↦ propext inter_eq_right.symm)
  rw [heq, finProb_inter hU p Q]
  simp only [finProb, Q]
  have hflt : {A ∈ U.powerset | A = U} = {U} := by
    ext A; simp only [mem_filter, mem_powerset, mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ Subset.rfl, h⟩⟩
  rw [hflt, sum_singleton, finWeight, Nat.sub_self, pow_zero, mul_one]

private lemma finProb_sdiff {α : Type*} [DecidableEq α] (Ω : Finset α) (p : ℝ)
    (Q : Finset α → Prop) :
    finProb Ω p (fun A ↦ Q (Ω \ A)) = finProb Ω (1 - p) Q := by
  classical
  unfold finProb
  refine sum_nbij' (fun A ↦ Ω \ A) (fun B ↦ Ω \ B) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    rw [mem_filter, mem_powerset] at hA ⊢
    exact ⟨sdiff_subset, hA.2⟩
  · intro B hB
    rw [mem_filter, mem_powerset] at hB ⊢
    exact ⟨sdiff_subset, by dsimp only; rw [Finset.sdiff_sdiff_eq_self hB.1]; exact hB.2⟩
  · intro A hA; exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp hA).1)
  · intro B hB; exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp hB).1)
  · intro A hA
    have hsub : A ⊆ Ω := mem_powerset.mp (mem_filter.mp hA).1
    have hle : A.card ≤ Ω.card := card_le_card hsub
    unfold finWeight
    rw [card_sdiff_of_subset hsub, sub_sub_cancel, Nat.sub_sub_self hle, mul_comm]

private lemma finProb_disjoint_avoid {α : Type*} {M : Finset (Finset α)} :
    ∀ {Ω : Finset α} (p : ℝ),
      (∀ f ∈ M, f ⊆ Ω) →
      (M : Set (Finset α)).PairwiseDisjoint id →
      finProb Ω p (fun A ↦ ∀ f ∈ M, ¬ f ⊆ A) = ∏ f ∈ M, (1 - p ^ f.card) := by
  classical
  induction M using Finset.induction_on with
  | empty =>
    intro Ω p _ _
    simp [finProb, sum_finWeight]
  | @insert f₀ M' hf₀ ih =>
    intro Ω p hsub hpd
    have hf₀_sub : f₀ ⊆ Ω := hsub f₀ (mem_insert_self f₀ M')
    have hM'_sub : ∀ f ∈ M', f ⊆ Ω \ f₀ := by
      intro f hf
      have hd : Disjoint f f₀ :=
        hpd (mem_insert_of_mem hf) (mem_insert_self f₀ M') (ne_of_mem_of_not_mem hf hf₀)
      exact subset_sdiff.mpr ⟨hsub f (mem_insert_of_mem hf), hd⟩
    have hM'_pd : (M' : Set (Finset α)).PairwiseDisjoint id :=
      hpd.subset (coe_subset.mpr (subset_insert f₀ M'))
    have hrew (S : Finset α) (R : Finset α → Prop) :
        finProb S p R = ∑ A ∈ S.powerset, finWeight S p A * (if R A then 1 else 0) := by
      simp [finProb, sum_filter]
    rw [hrew, sum_powerset_split hf₀_sub]
    have hcond {A₁ A₂ : Finset α} (h1 : A₁ ⊆ f₀) (h2 : A₂ ⊆ Ω \ f₀) :
        (∀ f ∈ insert f₀ M', ¬ f ⊆ A₁ ∪ A₂) ↔ (A₁ ≠ f₀ ∧ ∀ f ∈ M', ¬ f ⊆ A₂) := by
      rw [forall_mem_insert]
      have hleft : ¬ f₀ ⊆ A₁ ∪ A₂ ↔ A₁ ≠ f₀ := by
        refine not_congr ⟨fun h ↦ Subset.antisymm h1 fun x hx ↦ ?_,
          fun h ↦ h ▸ subset_union_left⟩
        rcases mem_union.mp (h hx) with hx1 | hx2
        · exact hx1
        · exact ((mem_sdiff.mp (h2 hx2)).2 hx).elim
      have hright : (∀ f ∈ M', ¬ f ⊆ A₁ ∪ A₂) ↔ ∀ f ∈ M', ¬ f ⊆ A₂ := by
        refine forall₂_congr fun f hf ↦ not_congr ⟨fun h x hx ↦ ?_,
          fun h ↦ h.trans subset_union_right⟩
        rcases mem_union.mp (h hx) with hx1 | hx2
        · exact ((mem_sdiff.mp (hM'_sub f hf hx)).2 (h1 hx1)).elim
        · exact hx2
      rw [hleft, hright]
    have hfactor :
        ∑ A₁ ∈ f₀.powerset, ∑ A₂ ∈ (Ω \ f₀).powerset,
            finWeight f₀ p A₁ * finWeight (Ω \ f₀) p A₂ *
              (if ∀ f ∈ insert f₀ M', ¬ f ⊆ A₁ ∪ A₂ then (1 : ℝ) else 0) =
          (∑ A₁ ∈ f₀.powerset, finWeight f₀ p A₁ * (if A₁ ≠ f₀ then 1 else 0)) *
            finProb (Ω \ f₀) p (fun A₂ ↦ ∀ f ∈ M', ¬ f ⊆ A₂) := by
      rw [hrew, sum_mul]
      refine sum_congr rfl fun A₁ hA₁ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun A₂ hA₂ ↦ ?_
      have hc := hcond (mem_powerset.mp hA₁) (mem_powerset.mp hA₂)
      simp only [hc]
      by_cases hne : A₁ = f₀
      · simp [hne]
      · simp only [ne_eq, hne, not_false_eq_true, true_and]
        by_cases hall : ∀ f ∈ M', ¬ f ⊆ A₂ <;> simp [hall]
    have hfirst :
        ∑ A₁ ∈ f₀.powerset, finWeight f₀ p A₁ * (if A₁ ≠ f₀ then (1 : ℝ) else 0) =
          1 - p ^ f₀.card := by
      have htot := sum_finWeight f₀ p
      have hmem : f₀ ∈ f₀.powerset := mem_powerset.mpr Subset.rfl
      rw [← sum_erase_add _ _ hmem] at htot
      have heq : ∑ A₁ ∈ f₀.powerset, finWeight f₀ p A₁ * (if A₁ ≠ f₀ then (1 : ℝ) else 0) =
          ∑ A₁ ∈ f₀.powerset.erase f₀, finWeight f₀ p A₁ := by
        simp_rw [mul_ite, mul_one, mul_zero, ← sum_filter]
        refine sum_congr (by ext A; simp [mem_erase, and_comm]) fun _ _ ↦ rfl
      have hwf₀ : finWeight f₀ p f₀ = p ^ f₀.card := by simp [finWeight]
      linarith
    have hstep1 :
        ∑ A₁ ∈ f₀.powerset, ∑ A₂ ∈ (Ω \ f₀).powerset,
            finWeight f₀ p A₁ * finWeight (Ω \ f₀) p A₂ *
              (if ∀ f ∈ insert f₀ M', ¬ f ⊆ A₁ ∪ A₂ then (1 : ℝ) else 0) =
          (1 - p ^ f₀.card) * ∏ f ∈ M', (1 - p ^ f.card) := by
      rw [hfactor, hfirst, ih p hM'_sub hM'_pd]
    rw [← prod_insert (f := fun f : Finset α ↦ 1 - p ^ f.card) hf₀] at hstep1
    convert hstep1

private lemma sum_finWeight_ite_mem {α : Type*} {Ω : Finset α} {x : α}
    (hx : x ∈ Ω) (p : ℝ) :
    open scoped Classical in
    ∑ A ∈ Ω.powerset, finWeight Ω p A * (if x ∈ A then (1 : ℝ) else 0) = p := by
  classical
  have hsub : ({x} : Finset α) ⊆ Ω := singleton_subset_iff.mpr hx
  have h := finProb_subset hsub p
  simp only [finProb, singleton_subset_iff, card_singleton, pow_one, sum_filter, mul_ite,
    mul_one, mul_zero] at h ⊢
  exact h

private lemma sum_finWeight_card {α : Type*} (Ω : Finset α) (p : ℝ) :
    ∑ A ∈ Ω.powerset, finWeight Ω p A * (A.card : ℝ) = p * Ω.card := by
  classical
  have hcard {A : Finset α} (hA : A ⊆ Ω) :
      (A.card : ℝ) = ∑ x ∈ Ω, if x ∈ A then (1 : ℝ) else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hA, sum_const, nsmul_eq_mul, mul_one]
  calc
    ∑ A ∈ Ω.powerset, finWeight Ω p A * (A.card : ℝ)
      = ∑ A ∈ Ω.powerset, ∑ x ∈ Ω, finWeight Ω p A * (if x ∈ A then (1 : ℝ) else 0) := by
        refine sum_congr rfl fun A hA ↦ ?_
        rw [hcard (mem_powerset.mp hA), mul_sum]
    _ = ∑ x ∈ Ω, ∑ A ∈ Ω.powerset, finWeight Ω p A * (if x ∈ A then (1 : ℝ) else 0) := sum_comm
    _ = ∑ _x ∈ Ω, p := sum_congr rfl fun x hx ↦ sum_finWeight_ite_mem hx p
    _ = p * Ω.card := by rw [sum_const, nsmul_eq_mul, mul_comm]

private lemma sum_finWeight_variance {α : Type*} (Ω : Finset α) (p : ℝ) :
    ∑ A ∈ Ω.powerset, finWeight Ω p A * ((A.card : ℝ) - p * Ω.card) ^ 2 =
      Ω.card * p * (1 - p) := by
  classical
  have hdiff {A : Finset α} (hA : A ⊆ Ω) :
      (A.card : ℝ) - p * Ω.card = ∑ x ∈ Ω, ((if x ∈ A then (1 : ℝ) else 0) - p) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr hA, sum_const, nsmul_eq_mul, mul_one, mul_comm (Ω.card : ℝ) p]
  have hpair {x y : α} (hx : x ∈ Ω) (hy : y ∈ Ω) :
      ∑ A ∈ Ω.powerset, finWeight Ω p A *
          (((if x ∈ A then (1 : ℝ) else 0) - p) * ((if y ∈ A then (1 : ℝ) else 0) - p)) =
        if x = y then p * (1 - p) else 0 := by
    by_cases hxy : x = y
    · subst hxy
      have hexp (A : Finset α) :
          finWeight Ω p A *
              (((if x ∈ A then (1 : ℝ) else 0) - p) * ((if x ∈ A then (1 : ℝ) else 0) - p)) =
            (1 - 2 * p) * (finWeight Ω p A * (if x ∈ A then 1 else 0)) +
              p ^ 2 * finWeight Ω p A := by
        by_cases h : x ∈ A <;> simp only [h, ↓reduceIte] <;> ring
      rw [if_pos rfl]
      simp_rw [hexp]
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_finWeight_ite_mem hx p, sum_finWeight]
      ring
    · rw [if_neg hxy]
      have hsub : ({x, y} : Finset α) ⊆ Ω :=
        insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩
      have hboth : ∑ A ∈ Ω.powerset,
          finWeight Ω p A * (if ({x, y} : Finset α) ⊆ A then (1 : ℝ) else 0) = p ^ 2 := by
        have h := finProb_subset hsub p
        rw [card_pair hxy] at h
        simpa [finProb, sum_filter] using h
      have hexp (A : Finset α) :
          finWeight Ω p A *
              (((if x ∈ A then (1 : ℝ) else 0) - p) * ((if y ∈ A then (1 : ℝ) else 0) - p)) =
            finWeight Ω p A * (if ({x, y} : Finset α) ⊆ A then 1 else 0) -
              p * (finWeight Ω p A * (if x ∈ A then 1 else 0)) -
              p * (finWeight Ω p A * (if y ∈ A then 1 else 0)) +
              p ^ 2 * finWeight Ω p A := by
        have hmem : ({x, y} : Finset α) ⊆ A ↔ x ∈ A ∧ y ∈ A := by
          simp [insert_subset_iff]
        by_cases h1 : x ∈ A <;> by_cases h2 : y ∈ A <;> simp [hmem, h1, h2] <;> ring
      simp_rw [hexp]
      rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, hboth,
        ← mul_sum, ← mul_sum, ← mul_sum,
        sum_finWeight_ite_mem hx p, sum_finWeight_ite_mem hy p, sum_finWeight]
      ring
  calc
    ∑ A ∈ Ω.powerset, finWeight Ω p A * ((A.card : ℝ) - p * Ω.card) ^ 2
      = ∑ A ∈ Ω.powerset, ∑ x ∈ Ω, ∑ y ∈ Ω, finWeight Ω p A *
          (((if x ∈ A then (1 : ℝ) else 0) - p) * ((if y ∈ A then (1 : ℝ) else 0) - p)) := by
        refine sum_congr rfl fun A hA ↦ ?_
        rw [hdiff (mem_powerset.mp hA), sq, sum_mul, mul_sum]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [mul_sum, mul_sum]
    _ = ∑ x ∈ Ω, ∑ y ∈ Ω, ∑ A ∈ Ω.powerset, finWeight Ω p A *
          (((if x ∈ A then (1 : ℝ) else 0) - p) * ((if y ∈ A then (1 : ℝ) else 0) - p)) := by
        rw [sum_comm]
        exact sum_congr rfl fun _ _ ↦ sum_comm
    _ = ∑ x ∈ Ω, ∑ y ∈ Ω, if x = y then p * (1 - p) else 0 :=
        sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ hpair hx hy
    _ = Ω.card * p * (1 - p) := by
        simp [mul_assoc]

private lemma finProb_markov {α : Type*} {Ω : Finset α} {p R : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hR : 0 < R) :
    finProb Ω p (fun A ↦ R ≤ (A.card : ℝ)) ≤ p * Ω.card / R := by
  classical
  rw [le_div_iff₀ hR, ← sum_finWeight_card Ω p]
  unfold finProb
  rw [sum_mul]
  calc
    ∑ A ∈ Ω.powerset with R ≤ (A.card : ℝ), finWeight Ω p A * R
      ≤ ∑ A ∈ Ω.powerset with R ≤ (A.card : ℝ), finWeight Ω p A * (A.card : ℝ) :=
        sum_le_sum fun A hA ↦
          mul_le_mul_of_nonneg_left (mem_filter.mp hA).2 (finWeight_nonneg hp0 hp1 A)
    _ ≤ ∑ A ∈ Ω.powerset, finWeight Ω p A * (A.card : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun A _ _ ↦
          mul_nonneg (finWeight_nonneg hp0 hp1 A) (Nat.cast_nonneg _)

private lemma finProb_chebyshev_lower {α : Type*} {Ω : Finset α} {p R : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hR : 0 < R) :
    finProb Ω p (fun A ↦ (A.card : ℝ) ≤ p * Ω.card - R) ≤
      Ω.card * p * (1 - p) / R ^ 2 := by
  classical
  rw [le_div_iff₀ (sq_pos_of_pos hR), ← sum_finWeight_variance Ω p]
  unfold finProb
  rw [sum_mul]
  calc
    ∑ A ∈ Ω.powerset with (A.card : ℝ) ≤ p * Ω.card - R, finWeight Ω p A * R ^ 2
      ≤ ∑ A ∈ Ω.powerset with (A.card : ℝ) ≤ p * Ω.card - R,
          finWeight Ω p A * ((A.card : ℝ) - p * Ω.card) ^ 2 := by
        refine sum_le_sum fun A hA ↦ mul_le_mul_of_nonneg_left ?_ (finWeight_nonneg hp0 hp1 A)
        have hle := (mem_filter.mp hA).2
        nlinarith
    _ ≤ ∑ A ∈ Ω.powerset, finWeight Ω p A * ((A.card : ℝ) - p * Ω.card) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun A _ _ ↦
          mul_nonneg (finWeight_nonneg hp0 hp1 A) (sq_nonneg _)

private lemma finProb_upper_tail {α : Type*} {Ω : Finset α} {p γ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    finProb Ω p (fun A ↦ (p + γ) * Ω.card ≤ (A.card : ℝ)) ≤
      Real.exp (-(γ ^ 2 / 4) * Ω.card) := by
  classical
  set t : ℝ := γ / 2
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by simp only [t]; linarith
  have h1 : finProb Ω p (fun A ↦ (p + γ) * Ω.card ≤ (A.card : ℝ)) ≤
      Real.exp (-t * (p + γ) * Ω.card) *
        ∑ A ∈ Ω.powerset, (p * Real.exp t) ^ A.card * (1 - p) ^ (Ω.card - A.card) := by
    rw [mul_sum]
    unfold finProb
    calc
      ∑ A ∈ Ω.powerset with (p + γ) * Ω.card ≤ (A.card : ℝ), finWeight Ω p A
        ≤ ∑ A ∈ Ω.powerset with (p + γ) * Ω.card ≤ (A.card : ℝ),
            finWeight Ω p A * Real.exp (t * ((A.card : ℝ) - (p + γ) * Ω.card)) := by
          refine sum_le_sum fun A hA ↦ le_mul_of_one_le_right (finWeight_nonneg hp0 hp1 A) ?_
          exact Real.one_le_exp (mul_nonneg ht0 (sub_nonneg.mpr (mem_filter.mp hA).2))
      _ ≤ ∑ A ∈ Ω.powerset,
            finWeight Ω p A * Real.exp (t * ((A.card : ℝ) - (p + γ) * Ω.card)) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun A _ _ ↦
            mul_nonneg (finWeight_nonneg hp0 hp1 A) (Real.exp_nonneg _)
      _ = ∑ A ∈ Ω.powerset, Real.exp (-t * (p + γ) * Ω.card) *
            ((p * Real.exp t) ^ A.card * (1 - p) ^ (Ω.card - A.card)) := by
          refine sum_congr rfl fun A _ ↦ ?_
          unfold finWeight
          rw [mul_pow, ← Real.exp_nat_mul]
          have hexp : Real.exp (t * ((A.card : ℝ) - (p + γ) * Ω.card)) =
              Real.exp (-t * (p + γ) * Ω.card) * Real.exp ((A.card : ℝ) * t) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp]; ring
  rw [sum_powerset_pow_mul_pow] at h1
  have hbase : p * Real.exp t + (1 - p) ≤ Real.exp (p * t + t ^ 2) := by
    have het : Real.exp t - 1 ≤ t + t ^ 2 := by linarith [exp_le_one_add_add_sq ht0 ht1]
    have hmul : p * (Real.exp t - 1) ≤ p * t + t ^ 2 := by
      calc
        p * (Real.exp t - 1) ≤ p * (t + t ^ 2) := mul_le_mul_of_nonneg_left het hp0
        _ = p * t + p * t ^ 2 := by ring
        _ ≤ p * t + 1 * t ^ 2 := by gcongr
        _ = p * t + t ^ 2 := by ring
    calc
      p * Real.exp t + (1 - p) = p * (Real.exp t - 1) + 1 := by ring
      _ ≤ (p * t + t ^ 2) + 1 := by linarith
      _ ≤ Real.exp (p * t + t ^ 2) := Real.add_one_le_exp _
  have hnonneg : 0 ≤ p * Real.exp t + (1 - p) :=
    add_nonneg (mul_nonneg hp0 (Real.exp_nonneg _)) (sub_nonneg.mpr hp1)
  refine h1.trans ?_
  calc
    Real.exp (-t * (p + γ) * Ω.card) * (p * Real.exp t + (1 - p)) ^ Ω.card
      ≤ Real.exp (-t * (p + γ) * Ω.card) * (Real.exp (p * t + t ^ 2)) ^ Ω.card :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnonneg hbase _) (Real.exp_nonneg _)
    _ = Real.exp (-(γ ^ 2 / 4) * Ω.card) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; simp only [t]; ring

private lemma finProb_lower_tail {α : Type*} {Ω : Finset α} {p γ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    finProb Ω p (fun A ↦ (A.card : ℝ) ≤ (p - γ) * Ω.card) ≤
      Real.exp (-(γ ^ 2 / 4) * Ω.card) := by
  classical
  let Q : Finset α → Prop := fun B ↦ ((1 - p) + γ) * Ω.card ≤ (B.card : ℝ)
  have hsub : finProb Ω p (fun A ↦ (A.card : ℝ) ≤ (p - γ) * Ω.card) ≤
      finProb Ω p (fun A ↦ Q (Ω \ A)) := by
    refine finProb_mono hp0 hp1 fun A hA hle ↦ ?_
    have hcard : ((Ω \ A).card : ℝ) = (Ω.card : ℝ) - (A.card : ℝ) := by
      rw [card_sdiff_of_subset hA, Nat.cast_sub (card_le_card hA)]
    simp only [Q]; linarith
  rw [finProb_sdiff] at hsub
  exact hsub.trans (finProb_upper_tail (by linarith) (by linarith) hγ0 hγ1)

end FinProb

/-! ### Section 3: Dimension-Free Hitting-Set Transcript Lemma (Lemma 2) -/

section Transcript

private noncomputable def transcriptDecode {α : Type*} [DecidableEq α]
    (E : Finset (Finset α)) (r τ : ℕ) :
    ℕ → (Fin τ → Bool × Fin r) → Option (Finset α × Finset α)
  | 0, _ => some (∅, ∅)
  | i + 1, σ =>
    open scoped Classical in
    if hi : i < τ then
      match transcriptDecode E r τ i σ with
      | none => none
      | some p =>
        if hunc : ∃ e ∈ E, ¬ (e ∩ (p.1 ∪ p.2)).Nonempty then
          let e := Classical.choose hunc
          let step := σ ⟨i, hi⟩
          if hj : (step.2 : ℕ) < Fintype.card e then
            let x : α := ((Fintype.equivFin e).symm ⟨step.2, hj⟩).1
            if step.1 then some (p.1, insert x p.2) else some (insert x p.1, p.2)
          else none
        else none
    else none

private def tagCount {r τ : ℕ} (k : ℕ) (σ : Fin τ → Bool × Fin r) : ℕ :=
  (univ.filter fun m : Fin τ ↦ (m : ℕ) < k ∧ (σ m).1 = true).card

private lemma tagCount_succ {r τ i : ℕ} (hi : i < τ) (σ : Fin τ → Bool × Fin r) :
    tagCount (i + 1) σ = tagCount i σ + if (σ ⟨i, hi⟩).1 = true then 1 else 0 := by
  unfold tagCount
  by_cases hb : (σ ⟨i, hi⟩).1 = true
  · have hset : (univ.filter fun m : Fin τ ↦ (m : ℕ) < i + 1 ∧ (σ m).1 = true) =
        insert ⟨i, hi⟩ (univ.filter fun m : Fin τ ↦ (m : ℕ) < i ∧ (σ m).1 = true) := by
      ext m
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      refine ⟨fun ⟨hlt, hm⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
        · exact Or.inr ⟨h, hm⟩
        · exact Or.inl h
      · rcases h with heq | ⟨hlt, hm⟩
        · have hm_eq : m = ⟨i, hi⟩ := Fin.ext heq
          exact ⟨heq ▸ Nat.lt_succ_self i, hm_eq ▸ hb⟩
        · exact ⟨Nat.lt_succ_of_lt hlt, hm⟩
    have hnot : (⟨i, hi⟩ : Fin τ) ∉
        univ.filter fun m : Fin τ ↦ (m : ℕ) < i ∧ (σ m).1 = true := by simp
    rw [if_pos hb, hset, card_insert_of_notMem hnot]
  · rw [if_neg hb, add_zero]
    congr 1; ext m
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨hlt, hm⟩ ↦ ⟨?_, hm⟩, fun ⟨hlt, hm⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hm⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
    · exact h
    · have : m = ⟨i, hi⟩ := Fin.ext h
      subst this; exact (hb hm).elim

private lemma transcriptDecode_congr {α : Type*} [DecidableEq α]
    (E : Finset (Finset α)) (r τ : ℕ) :
    ∀ {k : ℕ} {σ₁ σ₂ : Fin τ → Bool × Fin r},
      (∀ m : Fin τ, (m : ℕ) < k → σ₁ m = σ₂ m) →
      transcriptDecode E r τ k σ₁ = transcriptDecode E r τ k σ₂
  | 0, _, _, _ => rfl
  | i + 1, σ₁, σ₂, h => by
    classical
    by_cases hi : i < τ
    · have hih := transcriptDecode_congr E r τ (k := i) (σ₁ := σ₁) (σ₂ := σ₂)
        fun m hm ↦ h m (Nat.lt_succ_of_lt hm)
      have hstep : σ₁ ⟨i, hi⟩ = σ₂ ⟨i, hi⟩ := h ⟨i, hi⟩ (Nat.lt_succ_self i)
      rw [transcriptDecode, transcriptDecode, dif_pos hi, dif_pos hi, hih]
      cases transcriptDecode E r τ i σ₂ with
      | none => rfl
      | some p => simp only [hstep]
    · simp only [transcriptDecode, dif_neg hi]

private lemma transcriptDecode_spec {α : Type*} [DecidableEq α]
    {V : Finset α} {E : Finset (Finset α)} (hE_sub : ∀ e ∈ E, e ⊆ V) (r τ : ℕ) :
    ∀ {k : ℕ} {σ : Fin τ → Bool × Fin r} {Tk Dk : Finset α},
      transcriptDecode E r τ k σ = some (Tk, Dk) →
      Tk ⊆ V ∧ Dk ⊆ V ∧ Tk.card + Dk.card = k ∧ Dk.card = tagCount k σ
  | 0, σ, Tk, Dk, h => by
    simp only [transcriptDecode, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [tagCount]
  | i + 1, σ, Tk, Dk, h => by
    classical
    rw [transcriptDecode] at h
    by_cases hi : i < τ
    · rw [dif_pos hi] at h
      cases hrec : transcriptDecode E r τ i σ with
      | none => simp [hrec] at h
      | some p =>
        rcases p with ⟨Ti, Di⟩
        obtain ⟨hTiV, hDiV, hsum, hcardD⟩ := transcriptDecode_spec hE_sub r τ hrec
        rw [hrec] at h
        dsimp only at h
        by_cases hunc : ∃ e ∈ E, ¬ (e ∩ (Ti ∪ Di)).Nonempty
        · rw [dif_pos hunc] at h
          set e := Classical.choose hunc
          obtain ⟨heE, heDisj⟩ := Classical.choose_spec hunc
          by_cases hj : ((σ ⟨i, hi⟩).2 : ℕ) < Fintype.card e
          · rw [dif_pos hj] at h
            set xSub : e := (Fintype.equivFin e).symm ⟨(σ ⟨i, hi⟩).2, hj⟩
            have hxV : xSub.1 ∈ V := hE_sub e heE xSub.2
            by_cases hb : (σ ⟨i, hi⟩).1 = true
            · rw [if_pos hb] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have hxNotD : xSub.1 ∉ Di := fun hxD ↦
                heDisj ⟨xSub.1, mem_inter.mpr ⟨xSub.2, mem_union_right _ hxD⟩⟩
              refine ⟨hTiV, insert_subset_iff.mpr ⟨hxV, hDiV⟩, ?_, ?_⟩
              · rw [card_insert_of_notMem hxNotD]; omega
              · rw [card_insert_of_notMem hxNotD, tagCount_succ hi, if_pos hb, hcardD]
            · rw [if_neg hb] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have hxNotT : xSub.1 ∉ Ti := fun hxT ↦
                heDisj ⟨xSub.1, mem_inter.mpr ⟨xSub.2, mem_union_left _ hxT⟩⟩
              refine ⟨insert_subset_iff.mpr ⟨hxV, hTiV⟩, hDiV, ?_, ?_⟩
              · rw [card_insert_of_notMem hxNotT]; omega
              · rw [tagCount_succ hi, if_neg hb, add_zero, hcardD]
          · rw [dif_neg hj] at h; cases h
        · rw [dif_neg hunc] at h; cases h
    · rw [dif_neg hi] at h; cases h

private lemma transcriptDecode_exists {α : Type*} [DecidableEq α]
    {V : Finset α} {E : Finset (Finset α)} {r τ : ℕ} (hr : 1 ≤ r)
    (hE_sub : ∀ e ∈ E, e ⊆ V) (hE_card : ∀ e ∈ E, e.card ≤ r)
    (hE_hit : ∀ H ⊆ V, (∀ e ∈ E, (e ∩ H).Nonempty) → τ ≤ H.card)
    {T D : Finset α} (hTD : ∀ e ∈ E, (e ∩ (T ∪ D)).Nonempty) :
    ∀ k ≤ τ, ∃ σ : Fin τ → Bool × Fin r, ∃ Tk Dk : Finset α,
      transcriptDecode E r τ k σ = some (Tk, Dk) ∧ Tk ⊆ T ∧ Dk ⊆ D
  | 0, _ =>
    ⟨fun _ ↦ (false, ⟨0, by omega⟩), ∅, ∅, rfl, empty_subset _, empty_subset _⟩
  | i + 1, hk => by
    classical
    have hi : i < τ := Nat.lt_of_succ_le hk
    obtain ⟨σ, Ti, Di, hdec, hTiT, hDiD⟩ :=
      transcriptDecode_exists hr hE_sub hE_card hE_hit hTD i (le_of_lt hi)
    obtain ⟨hTiV, hDiV, hsum, _⟩ := transcriptDecode_spec hE_sub r τ hdec
    have hunc : ∃ e ∈ E, ¬ (e ∩ (Ti ∪ Di)).Nonempty := by
      by_contra! hhit
      have hge := hE_hit (Ti ∪ Di) (union_subset hTiV hDiV) hhit
      have hle : (Ti ∪ Di).card ≤ Ti.card + Di.card := card_union_le Ti Di
      omega
    set e := Classical.choose hunc
    have heE : e ∈ E := (Classical.choose_spec hunc).1
    obtain ⟨y, hy⟩ := hTD e heE
    rw [mem_inter, mem_union] at hy
    set jFin : Fin (Fintype.card e) := Fintype.equivFin e ⟨y, hy.1⟩
    have hj_lt_card : (jFin : ℕ) < Fintype.card e := jFin.2
    have hj_lt_r : (jFin : ℕ) < r := by
      have hce : Fintype.card e = e.card := Fintype.card_coe e
      exact lt_of_lt_of_le (hce ▸ hj_lt_card) (hE_card e heE)
    let newStep : Bool × Fin r :=
      if y ∈ T then (false, ⟨jFin, hj_lt_r⟩) else (true, ⟨jFin, hj_lt_r⟩)
    let σ' : Fin τ → Bool × Fin r := fun m ↦ if (m : ℕ) = i then newStep else σ m
    have hdec' : transcriptDecode E r τ i σ' = some (Ti, Di) := by
      rw [transcriptDecode_congr E r τ fun m hm ↦ if_neg (Nat.ne_of_lt hm), hdec]
    have hσ'i : σ' ⟨i, hi⟩ = newStep := if_pos rfl
    refine ⟨σ', ?_⟩
    by_cases hyT : y ∈ T
    · have hnew : newStep = (false, ⟨jFin, hj_lt_r⟩) := if_pos hyT
      refine ⟨insert y Ti, Di, ?_, insert_subset_iff.mpr ⟨hyT, hTiT⟩, hDiD⟩
      rw [transcriptDecode, dif_pos hi, hdec']
      dsimp only
      rw [dif_pos hunc]
      have hcond_j : ((σ' ⟨i, hi⟩).2 : ℕ) < Fintype.card e := by
        rw [hσ'i, hnew]; exact hj_lt_card
      have hcond_b : (σ' ⟨i, hi⟩).1 = false := by rw [hσ'i, hnew]
      rw [dif_pos hcond_j, if_neg (by simp [hcond_b])]
      refine congr_arg (fun z ↦ some (insert z Ti, Di)) ?_
      have hfin : (⟨((σ' ⟨i, hi⟩).2 : ℕ), hcond_j⟩ : Fin (Fintype.card e)) = jFin := by
        ext; simp [hσ'i, hnew]
      rw [hfin, Equiv.symm_apply_apply]
    · have hyD : y ∈ D := hy.2.resolve_left hyT
      have hnew : newStep = (true, ⟨jFin, hj_lt_r⟩) := if_neg hyT
      refine ⟨Ti, insert y Di, ?_, hTiT, insert_subset_iff.mpr ⟨hyD, hDiD⟩⟩
      rw [transcriptDecode, dif_pos hi, hdec']
      dsimp only
      rw [dif_pos hunc]
      have hcond_j : ((σ' ⟨i, hi⟩).2 : ℕ) < Fintype.card e := by
        rw [hσ'i, hnew]; exact hj_lt_card
      have hcond_b : (σ' ⟨i, hi⟩).1 = true := by rw [hσ'i, hnew]
      rw [dif_pos hcond_j, if_pos hcond_b]
      refine congr_arg (fun z ↦ some (Ti, insert z Di)) ?_
      have hfin : (⟨((σ' ⟨i, hi⟩).2 : ℕ), hcond_j⟩ : Fin (Fintype.card e)) = jFin := by
        ext; simp [hσ'i, hnew]
      rw [hfin, Equiv.symm_apply_apply]

/-- **Lemma 2 (Rank-`≤ r` hitting-set transcript lemma)**: for any hypergraph `E` on `V` of rank
at most `r` and minimum hitting-set size at least `τ`, under `δ`-percolation the probability that
the residual hitting number drops to `≤ s` (with `τ - s ≥ ε τ` and `0 < δ < ε < 1`) is at most
`(r (e δ / ε)^ε)^τ`, completely independent of `|V|`. -/
private lemma hitting_set_drop_prob {α : Type*} [DecidableEq α]
    {V : Finset α} {E : Finset (Finset α)} {r τ s : ℕ} {δ ε : ℝ}
    (hr : 1 ≤ r) (hδ0 : 0 < δ) (hδε : δ < ε) (hε1 : ε < 1)
    (hE_sub : ∀ e ∈ E, e ⊆ V) (hE_card : ∀ e ∈ E, e.card ≤ r)
    (hE_hit : ∀ H ⊆ V, (∀ e ∈ E, (e ∩ H).Nonempty) → τ ≤ H.card)
    (hdrop : ε * (τ : ℝ) ≤ (τ : ℝ) - (s : ℝ)) :
    finProb V δ (fun D ↦ ∃ T ⊆ V \ D, T.card ≤ s ∧ ∀ e ∈ E, (e ∩ (T ∪ D)).Nonempty) ≤
      ((r : ℝ) * (Real.exp 1 * δ / ε) ^ ε) ^ τ := by
  classical
  have hδ1 : δ ≤ 1 := by linarith
  have hε0 : 0 < ε := lt_trans hδ0 hδε
  let good : Finset (Fin τ → Bool × Fin r) :=
    univ.filter fun σ ↦ τ - s ≤ tagCount τ σ ∧ (transcriptDecode E r τ τ σ).isSome
  let outD : (Fin τ → Bool × Fin r) → Finset α := fun σ ↦
    match transcriptDecode E r τ τ σ with
    | none => ∅
    | some p => p.2
  have hcov : finProb V δ (fun D ↦ ∃ T ⊆ V \ D, T.card ≤ s ∧ ∀ e ∈ E, (e ∩ (T ∪ D)).Nonempty) ≤
      finProb V δ (fun D ↦ ∃ σ ∈ good, outD σ ⊆ D) := by
    refine finProb_mono hδ0.le hδ1 fun D _ ⟨T, _, hTs, hTD⟩ ↦ ?_
    obtain ⟨σ, Tτ, Dτ, hdec, hTτ, hDτ⟩ :=
      transcriptDecode_exists hr hE_sub hE_card hE_hit hTD τ le_rfl
    obtain ⟨_, _, hsum, hcardD⟩ := transcriptDecode_spec hE_sub r τ hdec
    have hTle : Tτ.card ≤ s := (card_le_card hTτ).trans hTs
    refine ⟨σ, mem_filter.mpr ⟨mem_univ _, ⟨by omega, by simp [hdec]⟩⟩, ?_⟩
    simpa [outD, hdec] using hDτ
  have hunion : finProb V δ (fun D ↦ ∃ σ ∈ good, outD σ ⊆ D) ≤
      ∑ σ ∈ good, δ ^ tagCount τ σ := by
    refine (finProb_exists_le hδ0.le hδ1 good (fun σ D ↦ outD σ ⊆ D)).trans (le_of_eq ?_)
    refine sum_congr rfl fun σ hσ ↦ ?_
    have hsome := (mem_filter.mp hσ).2.2
    cases hdec : transcriptDecode E r τ τ σ with
    | none => simp [hdec] at hsome
    | some p =>
      obtain ⟨_, hDV, _, hcardD⟩ := transcriptDecode_spec hE_sub r τ hdec
      simp only [outD, hdec, finProb_subset hDV, hcardD]
  have hratio_pos : 0 < δ / ε := div_pos hδ0 hε0
  have hratio_le : δ / ε ≤ 1 := (div_le_one hε0).mpr hδε.le
  have hterm : ∑ σ ∈ good, δ ^ tagCount τ σ ≤
      (δ / ε) ^ (ε * (τ : ℝ)) * ∑ σ : Fin τ → Bool × Fin r, ε ^ tagCount τ σ := by
    calc
      ∑ σ ∈ good, δ ^ tagCount τ σ
        ≤ ∑ σ ∈ good, (δ / ε) ^ (ε * (τ : ℝ)) * ε ^ tagCount τ σ := by
          refine sum_le_sum fun σ hσ ↦ ?_
          have hb_nat : τ - s ≤ tagCount τ σ := (mem_filter.mp hσ).2.1
          have hb_real : ε * (τ : ℝ) ≤ (tagCount τ σ : ℝ) := by
            by_cases hs : s ≤ τ
            · have : (τ : ℝ) - (s : ℝ) ≤ (tagCount τ σ : ℝ) := by
                rw [← Nat.cast_sub hs]; exact_mod_cast hb_nat
              linarith
            · push Not at hs
              have : (τ : ℝ) - (s : ℝ) ≤ 0 := by
                have : (τ : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs.le
                linarith
              exact le_trans (hdrop.trans this) (Nat.cast_nonneg _)
          have hrp : (δ / ε) ^ (tagCount τ σ : ℝ) ≤ (δ / ε) ^ (ε * (τ : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le hb_real
          rw [Real.rpow_natCast, div_pow, div_le_iff₀ (pow_pos hε0 _)] at hrp
          exact hrp
      _ ≤ ∑ σ : Fin τ → Bool × Fin r, (δ / ε) ^ (ε * (τ : ℝ)) * ε ^ tagCount τ σ :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ by positivity
      _ = (δ / ε) ^ (ε * (τ : ℝ)) * ∑ σ : Fin τ → Bool × Fin r, ε ^ tagCount τ σ := by
          rw [mul_sum]
  have hprod_sum :
      ∑ σ : Fin τ → Bool × Fin r, ε ^ tagCount τ σ = ((r : ℝ) * (1 + ε)) ^ τ := by
    have hpow (σ : Fin τ → Bool × Fin r) :
        ε ^ tagCount τ σ = ∏ m : Fin τ, if (σ m).1 = true then ε else (1 : ℝ) := by
      rw [prod_ite, prod_const_one, mul_one, prod_const]
      congr 1; unfold tagCount
      congr 1; ext m; simp only [mem_filter, mem_univ, true_and, and_iff_right m.2]
    have hinner : ∑ a : Bool × Fin r, (if a.1 = true then ε else (1 : ℝ)) =
        (r : ℝ) * (1 + ε) := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    simp_rw [hpow]
    rw [← Fintype.prod_sum fun (_ : Fin τ) (a : Bool × Fin r) ↦
      if a.1 = true then ε else (1 : ℝ)]
    simp [hinner]
  refine hcov.trans (hunion.trans (hterm.trans ?_))
  rw [hprod_sum, Real.rpow_mul hratio_pos.le, Real.rpow_natCast, mul_pow, mul_left_comm]
  have h1e : 1 + ε ≤ (Real.exp 1) ^ ε := by
    rw [Real.exp_one_rpow]
    linarith [Real.add_one_le_exp ε]
  have hcombine : (δ / ε) ^ ε * (1 + ε) ≤ (Real.exp 1 * δ / ε) ^ ε := by
    calc
      (δ / ε) ^ ε * (1 + ε) ≤ (δ / ε) ^ ε * (Real.exp 1) ^ ε :=
        mul_le_mul_of_nonneg_left h1e (Real.rpow_nonneg hratio_pos.le _)
      _ = (δ / ε * Real.exp 1) ^ ε :=
        (Real.mul_rpow hratio_pos.le (Real.exp_nonneg _)).symm
      _ = (Real.exp 1 * δ / ε) ^ ε := by congr 1; ring
  have hbase_le : (r : ℝ) * ((δ / ε) ^ ε * (1 + ε)) ≤
      (r : ℝ) * (Real.exp 1 * δ / ε) ^ ε :=
    mul_le_mul_of_nonneg_left hcombine (Nat.cast_nonneg r)
  have hrew : ((δ / ε) ^ ε) ^ τ * ((1 + ε) ^ τ) = ((δ / ε) ^ ε * (1 + ε)) ^ τ :=
    (mul_pow _ _ _).symm
  calc
    (r : ℝ) ^ τ * (((δ / ε) ^ ε) ^ τ * (1 + ε) ^ τ)
      = ((r : ℝ) * ((δ / ε) ^ ε * (1 + ε))) ^ τ := by rw [hrew, ← mul_pow]
    _ ≤ ((r : ℝ) * (Real.exp 1 * δ / ε) ^ ε) ^ τ :=
      pow_le_pow_left₀ (by positivity) hbase_le τ

end Transcript

/-! ### Section 4: Window Identities, Erdős–Turán, and Single-Container Percolation -/

section WindowAndPercolation

private noncomputable def winCount (S : Finset ℤ) (w t : ℤ) : ℕ :=
  (S ∩ Icc t (t + w - 1)).card

private def diffSet (S : Finset ℤ) : Finset ℤ :=
  ((S ×ˢ S).filter fun p ↦ p.1 ≠ p.2).image fun p ↦ p.1 - p.2

private lemma card_window_range {M w : ℕ} (hM : 1 ≤ M) (hw : 1 ≤ w) :
    (Icc (2 - (w : ℤ)) (M : ℤ)).card = M + w - 1 := by
  rw [Int.card_Icc]; omega

private lemma sum_winCount {M w : ℕ} (hw : 1 ≤ w) {S : Finset ℤ}
    (hS : S ⊆ Icc (1 : ℤ) (M : ℤ)) :
    ∑ t ∈ Icc (2 - (w : ℤ)) (M : ℤ), (winCount S w t : ℝ) = (w : ℝ) * S.card := by
  have hwin (t : ℤ) : (winCount S w t : ℝ) =
      ∑ a ∈ S, if a ∈ Icc t (t + (w : ℤ) - 1) then (1 : ℝ) else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, mul_one, winCount]
  simp_rw [hwin]
  rw [sum_comm]
  have hinner {a : ℤ} (ha : a ∈ S) :
      ∑ t ∈ Icc (2 - (w : ℤ)) (M : ℤ),
          (if a ∈ Icc t (t + (w : ℤ) - 1) then (1 : ℝ) else 0) = (w : ℝ) := by
    have haI := mem_Icc.mp (hS ha)
    rw [← sum_filter]
    have hflt : {t ∈ Icc (2 - (w : ℤ)) (M : ℤ) | a ∈ Icc t (t + (w : ℤ) - 1)} =
        Icc (a - (w : ℤ) + 1) a := by
      ext t; simp only [mem_filter, mem_Icc]; omega
    rw [hflt, sum_const, nsmul_eq_mul, mul_one, Int.card_Icc]
    have : (a + 1 - (a - (w : ℤ) + 1)).toNat = w := by omega
    rw [this]
  rw [sum_congr rfl fun a ha ↦ hinner ha, sum_const, nsmul_eq_mul, mul_comm]

private lemma two_mul_sum_w_sub (w : ℕ) (hw : 1 ≤ w) :
    2 * ∑ d ∈ Icc (1 : ℤ) ((w : ℤ) - 1), ((w : ℝ) - d) = (w : ℝ) * ((w : ℝ) - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
  clear hw
  induction m with
  | zero => simp
  | succ n ih =>
    have hsplit : Icc (1 : ℤ) (((n + 1 + 1 : ℕ) : ℤ) - 1) =
        insert ((n : ℤ) + 1) (Icc (1 : ℤ) (((n + 1 : ℕ) : ℤ) - 1)) := by
      ext d; simp only [mem_Icc, mem_insert, Nat.cast_add, Nat.cast_one]; omega
    have hnot : ((n : ℤ) + 1) ∉ Icc (1 : ℤ) (((n + 1 : ℕ) : ℤ) - 1) := by
      simp only [mem_Icc, Nat.cast_add, Nat.cast_one]; omega
    have hshift :
        ∑ d ∈ Icc (1 : ℤ) (((n + 1 : ℕ) : ℤ) - 1), (((n + 1 + 1 : ℕ) : ℝ) - d) =
          (∑ d ∈ Icc (1 : ℤ) (((n + 1 : ℕ) : ℤ) - 1), (((n + 1 : ℕ) : ℝ) - d)) + (n : ℝ) := by
      have hcard : ((Icc (1 : ℤ) (((n + 1 : ℕ) : ℤ) - 1)).card : ℝ) = (n : ℝ) := by
        rw [Int.card_Icc]
        have : ((((n + 1 : ℕ) : ℤ) - 1) + 1 - 1).toNat = n := by omega
        rw [this]
      calc
        ∑ d ∈ Icc (1 : ℤ) (((n + 1 : ℕ) : ℤ) - 1), (((n + 1 + 1 : ℕ) : ℝ) - d)
          = ∑ d ∈ Icc (1 : ℤ) (((n + 1 : ℕ) : ℤ) - 1), ((((n + 1 : ℕ) : ℝ) - d) + 1) := by
            refine sum_congr rfl fun d _ ↦ ?_; push_cast; ring
        _ = (∑ d ∈ Icc (1 : ℤ) (((n + 1 : ℕ) : ℤ) - 1), (((n + 1 : ℕ) : ℝ) - d)) + (n : ℝ) := by
            rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, hcard]
    rw [hsplit, sum_insert hnot, hshift]
    push_cast at ih ⊢
    linarith

/-- **Lemma 3(2)**: exact sliding-window second-moment identity for a Sidon set `S ⊆ [1, M]`. -/
private lemma sum_winCount_sq {M w : ℕ} (hw : 1 ≤ w) {S : Finset ℤ}
    (hS_sub : S ⊆ Icc (1 : ℤ) (M : ℤ)) (hS : IsSidonInt S) :
    ∑ t ∈ Icc (2 - (w : ℤ)) (M : ℤ), (winCount S w t : ℝ) ^ 2 =
      (w : ℝ) * S.card + (w : ℝ) * ((w : ℝ) - 1) -
        2 * ∑ d ∈ Icc (1 : ℤ) ((w : ℤ) - 1) with d ∉ diffSet S, ((w : ℝ) - d) := by
  set I : Finset ℤ := Icc (2 - (w : ℤ)) (M : ℤ)
  have hpair_count {a b : ℤ} (ha : a ∈ S) (hb : b ∈ S) :
      ∑ t ∈ I, (if a ∈ Icc t (t + (w : ℤ) - 1) ∧ b ∈ Icc t (t + (w : ℤ) - 1)
          then (1 : ℝ) else 0) =
        if a = b then (w : ℝ)
        else if |a - b| ≤ (w : ℤ) - 1 then ((w : ℝ) - (|a - b| : ℤ)) else 0 := by
    have haI := mem_Icc.mp (hS_sub ha)
    have hbI := mem_Icc.mp (hS_sub hb)
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hflt : {t ∈ I | a ∈ Icc t (t + (w : ℤ) - 1) ∧ b ∈ Icc t (t + (w : ℤ) - 1)} =
        Icc (max a b - (w : ℤ) + 1) (min a b) := by
      ext t; simp only [I, mem_filter, mem_Icc]
      constructor
      · rintro ⟨_, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
        exact ⟨by omega, by omega⟩
      · rintro ⟨h1, h2⟩
        have hma : a ≤ max a b := le_max_left a b
        have hmb : b ≤ max a b := le_max_right a b
        have hna : min a b ≤ a := min_le_left a b
        have hnb : min a b ≤ b := min_le_right a b
        have hm1 : 1 ≤ max a b := le_trans haI.1 hma
        have hnM : min a b ≤ (M : ℤ) := le_trans hna haI.2
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    rw [hflt, Int.card_Icc]
    have hdiff : min a b + 1 - (max a b - (w : ℤ) + 1) = (w : ℤ) - |a - b| := by
      rcases le_total a b with hab | hab
      · rw [min_eq_left hab, max_eq_right hab, abs_of_nonpos (by omega)]; omega
      · rw [min_eq_right hab, max_eq_left hab, abs_of_nonneg (by omega)]; omega
    rw [hdiff]
    by_cases heq : a = b
    · subst heq; simp
    · rw [if_neg heq]
      by_cases hle : |a - b| ≤ (w : ℤ) - 1
      · rw [if_pos hle]
        have hnn : 0 ≤ (w : ℤ) - |a - b| := by omega
        have hcast : (((w : ℤ) - |a - b|).toNat : ℤ) = (w : ℤ) - |a - b| := Int.toNat_of_nonneg hnn
        exact_mod_cast hcast
      · rw [if_neg hle]
        have hnp : (w : ℤ) - |a - b| ≤ 0 := by omega
        simp [Int.toNat_of_nonpos hnp]
  have hexpand : ∑ t ∈ I, (winCount S w t : ℝ) ^ 2 =
      ∑ p ∈ S ×ˢ S,
        (if p.1 = p.2 then (w : ℝ)
         else if |p.1 - p.2| ≤ (w : ℤ) - 1 then ((w : ℝ) - (|p.1 - p.2| : ℤ)) else 0) := by
    have hsq (t : ℤ) : (winCount S w t : ℝ) ^ 2 =
        ∑ p ∈ S ×ˢ S,
          if p.1 ∈ Icc t (t + (w : ℤ) - 1) ∧ p.2 ∈ Icc t (t + (w : ℤ) - 1)
          then (1 : ℝ) else 0 := by
      have hw1 : (winCount S w t : ℝ) =
          ∑ a ∈ S, if a ∈ Icc t (t + (w : ℤ) - 1) then (1 : ℝ) else 0 := by
        rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, mul_one, winCount]
      rw [hw1, sq, sum_mul, sum_product]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun b _ ↦ ?_
      by_cases h1 : a ∈ Icc t (t + (w : ℤ) - 1) <;>
        by_cases h2 : b ∈ Icc t (t + (w : ℤ) - 1) <;> simp [h1, h2]
    simp_rw [hsq]
    rw [sum_comm]
    exact sum_congr rfl fun p hp ↦ hpair_count (mem_product.mp hp).1 (mem_product.mp hp).2
  let Ppos : Finset (ℤ × ℤ) :=
    (S ×ˢ S).filter fun p ↦ 1 ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ (w : ℤ) - 1
  have hsplit_pairs :
      ∑ p ∈ S ×ˢ S,
        (if p.1 = p.2 then (w : ℝ)
         else if |p.1 - p.2| ≤ (w : ℤ) - 1 then ((w : ℝ) - (|p.1 - p.2| : ℤ)) else 0) =
      (w : ℝ) * S.card + 2 * ∑ p ∈ Ppos, ((w : ℝ) - (p.1 - p.2 : ℤ)) := by
    have hdiag : ∑ p ∈ S ×ˢ S, (if p.1 = p.2 then (w : ℝ) else 0) = (w : ℝ) * S.card := by
      rw [sum_product]
      simp [mul_comm]
    let Pneg : Finset (ℤ × ℤ) :=
      (S ×ˢ S).filter fun p ↦ 1 ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ (w : ℤ) - 1
    have hsym : ∑ p ∈ Pneg, ((w : ℝ) - (p.2 - p.1 : ℤ)) =
        ∑ p ∈ Ppos, ((w : ℝ) - (p.1 - p.2 : ℤ)) := by
      refine sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      · intro p hp; simp only [Pneg, Ppos, mem_filter, mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro p hp; simp only [Pneg, Ppos, mem_filter, mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    have hpw (p : ℤ × ℤ) :
        (if p.1 = p.2 then (w : ℝ)
         else if |p.1 - p.2| ≤ (w : ℤ) - 1 then ((w : ℝ) - (|p.1 - p.2| : ℤ)) else 0) =
        (if p.1 = p.2 then (w : ℝ) else 0) +
          (if 1 ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ (w : ℤ) - 1 then ((w : ℝ) - (p.1 - p.2 : ℤ)) else 0) +
          (if 1 ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ (w : ℤ) - 1 then ((w : ℝ) - (p.2 - p.1 : ℤ)) else 0) := by
      rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
      · have h1 : p.1 ≠ p.2 := ne_of_lt hlt
        have h2 : ¬ (1 ≤ p.1 - p.2) := by omega
        have h3 : 1 ≤ p.2 - p.1 := by omega
        have habs : |p.1 - p.2| = p.2 - p.1 := by rw [abs_of_neg (by omega)]; omega
        simp [h1, h2, h3, habs]
      · simp [heq]
      · have h1 : p.1 ≠ p.2 := ne_of_gt hgt
        have h2 : 1 ≤ p.1 - p.2 := by omega
        have h3 : ¬ (1 ≤ p.2 - p.1) := by omega
        have habs : |p.1 - p.2| = p.1 - p.2 := abs_of_pos (by omega)
        simp [h1, h2, h3, habs]
    simp_rw [hpw]
    rw [sum_add_distrib, sum_add_distrib, hdiag, ← sum_filter, ← sum_filter]
    change (w : ℝ) * S.card + ∑ p ∈ Ppos, _ + ∑ p ∈ Pneg, _ = _
    rw [hsym]; ring
  have hbij : ∑ p ∈ Ppos, ((w : ℝ) - (p.1 - p.2 : ℤ)) =
      ∑ d ∈ Icc (1 : ℤ) ((w : ℤ) - 1) with d ∈ diffSet S, ((w : ℝ) - d) := by
    refine sum_bij (fun p _ ↦ p.1 - p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp
      simp only [Ppos, mem_filter, mem_product] at hp
      refine mem_filter.mpr ⟨mem_Icc.mpr hp.2, mem_image.mpr ⟨p, ?_, rfl⟩⟩
      exact mem_filter.mpr ⟨mem_product.mpr hp.1, by omega⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Ppos, mem_filter, mem_product] at hp₁ hp₂
      have h := hS.diff_eq hp₁.1.1 hp₁.1.2 hp₂.1.1 hp₂.1.2 (by omega) heq
      exact Prod.ext h.1 h.2
    · intro d hd
      rw [mem_filter, mem_Icc] at hd
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hd.2
      rw [mem_filter, mem_product] at hp
      exact ⟨p, mem_filter.mpr ⟨mem_product.mpr hp.1, hd.1⟩, rfl⟩
  have hpart := sum_filter_add_sum_filter_not (Icc (1 : ℤ) ((w : ℤ) - 1))
    (fun d ↦ d ∈ diffSet S) (fun d ↦ (w : ℝ) - d)
  have htot := two_mul_sum_w_sub w hw
  rw [hexpand, hsplit_pairs, hbij]
  linarith

private lemma sum_winCount_sq_lt {M w : ℕ} (hw : 1 ≤ w) {S : Finset ℤ}
    (hS_sub : S ⊆ Icc (1 : ℤ) (M : ℤ)) (hS : IsSidonInt S) :
    ∑ t ∈ Icc (2 - (w : ℤ)) (M : ℤ), (winCount S w t : ℝ) ^ 2 <
      (w : ℝ) ^ 2 + (w : ℝ) * S.card := by
  rw [sum_winCount_sq hw hS_sub hS]
  have hnn : 0 ≤ ∑ d ∈ Icc (1 : ℤ) ((w : ℤ) - 1) with d ∉ diffSet S, ((w : ℝ) - d) := by
    refine sum_nonneg fun d hd ↦ ?_
    have hdI := mem_Icc.mp (mem_filter.mp hd).1
    have : (d : ℝ) ≤ (w : ℝ) - 1 := by exact_mod_cast hdI.2
    linarith
  have hw1 : (1 : ℝ) ≤ (w : ℝ) := Nat.one_le_cast.mpr hw
  nlinarith

/-- **Lemma 3(3) (Erdős–Turán upper bound)**: every Sidon subset of `[1, M]` (`M ≥ 16`) has size
strictly less than `√M + 2 M^{1/4}`. -/
private lemma sidon_card_lt_erdos_turan {M : ℕ} (hM : 16 ≤ M) {S : Finset ℤ}
    (hS_sub : S ⊆ Icc (1 : ℤ) (M : ℤ)) (hS : IsSidonInt S) :
    (S.card : ℝ) < Real.sqrt M + 2 * (M : ℝ) ^ (1 / 4 : ℝ) := by
  have hM1 : 1 ≤ M := by omega
  set k : ℕ := S.card
  have hcoarse : (k : ℝ) ≤ 2 * Real.sqrt M := by
    let P : Finset (ℤ × ℤ) := (S ×ˢ S).filter fun p ↦ p.2 < p.1
    have hinj : P.card ≤ (Icc (1 : ℤ) ((M : ℤ) - 1)).card := by
      refine card_le_card_of_injOn (fun p ↦ p.1 - p.2) ?_ (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      · rintro ⟨a, b⟩ hp
        simp only [P, mem_coe, mem_filter, mem_product] at hp
        obtain ⟨h1a, h1b⟩ := mem_Icc.mp (hS_sub hp.1.1)
        obtain ⟨h2a, h2b⟩ := mem_Icc.mp (hS_sub hp.1.2)
        have hlt : b < a := hp.2
        exact mem_coe.mpr (mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩)
      · simp only [P, mem_coe, mem_filter, mem_product] at hp₁ hp₂
        have h := hS.diff_eq hp₁.1.1 hp₁.1.2 hp₂.1.1 hp₂.1.2 (by omega) heq
        exact Prod.ext h.1 h.2
    have hPcard : 2 * P.card + k = k * k := by
      let Q : Finset (ℤ × ℤ) := (S ×ˢ S).filter fun p ↦ p.1 < p.2
      let D0 : Finset (ℤ × ℤ) := (S ×ˢ S).filter fun p ↦ p.1 = p.2
      have hPQ : Q.card = P.card := by
        refine card_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        · intro p hp; simp only [Q, P, mem_coe, mem_filter, mem_product] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
        · intro p hp; simp only [Q, P, mem_coe, mem_filter, mem_product] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      have hD0 : D0.card = k := by
        refine card_nbij' Prod.fst (fun a ↦ (a, a)) ?_ ?_ (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
        · intro p hp; exact mem_coe.mpr (mem_product.mp (mem_filter.mp (mem_coe.mp hp)).1).1
        · intro a ha; exact mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨ha, ha⟩, rfl⟩)
        · have heq := (mem_filter.mp (mem_coe.mp hp)).2; exact Prod.ext rfl heq
      have hd1 : Disjoint P Q := disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
      have hd2 : Disjoint (P ∪ Q) D0 := by
        rw [disjoint_union_left]
        exact ⟨disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega,
          disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega⟩
      have hun : (P ∪ Q) ∪ D0 = S ×ˢ S := by
        ext p; simp only [P, Q, D0, mem_union, mem_filter, mem_product]
        exact ⟨fun h ↦ h.elim (fun h' ↦ h'.elim And.left And.left) And.left,
          fun hp ↦ by
            rcases lt_trichotomy p.2 p.1 with h | h | h
            · exact Or.inl (Or.inl ⟨hp, h⟩)
            · exact Or.inr ⟨hp, h.symm⟩
            · exact Or.inl (Or.inr ⟨hp, h⟩)⟩
      have hc := congr_arg Finset.card hun
      rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, hPQ, hD0, card_product] at hc
      change P.card + P.card + k = k * k at hc
      omega
    have hIcard : (Icc (1 : ℤ) ((M : ℤ) - 1)).card = M - 1 := by rw [Int.card_Icc]; omega
    rw [hIcard] at hinj
    have hkk : (k : ℝ) * ((k : ℝ) - 1) < 2 * (M : ℝ) := by
      have hnat : k * k - k < 2 * M := by omega
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · rw [hk0, Nat.cast_zero, zero_mul]; positivity
      · have hle : k ≤ k * k := Nat.le_mul_self k
        have hr : ((k * k - k : ℕ) : ℝ) < 2 * (M : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_sub hle, Nat.cast_mul] at hr
        linarith
    have hsqM : Real.sqrt M * Real.sqrt M = (M : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg M)
    have hsq4 : (4 : ℝ) ≤ Real.sqrt M :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast (show 16 ≤ M by omega))
    by_contra! hgt
    nlinarith
  set q : ℝ := (M : ℝ) ^ (1 / 4 : ℝ)
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hq_pos : 0 < q := Real.rpow_pos_of_pos hMpos _
  have hq2 : q ^ 2 = Real.sqrt M := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]; norm_num
  have hq3 : q ^ 3 = (M : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]; norm_num
  have hq4 : q ^ 4 = (M : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]; norm_num
  let w : ℕ := ⌊q ^ 3⌋₊ + 1
  have hw1 : 1 ≤ w := Nat.succ_pos _
  have hw_gt : q ^ 3 < (w : ℝ) := by
    simp only [w, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
  have hw_le : (w : ℝ) - 1 ≤ q ^ 3 := by
    simp only [w, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact Nat.floor_le (by positivity)
  have hcs : ((w : ℝ) * (k : ℝ)) ^ 2 < ((M + w - 1 : ℕ) : ℝ) * ((w : ℝ) ^ 2 + (w : ℝ) * k) := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := Icc (2 - (w : ℤ)) (M : ℤ))
      (f := fun t ↦ (winCount S w t : ℝ))
    rw [sum_winCount hw1 hS_sub, card_window_range hM1 hw1] at h1
    have h2 := sum_winCount_sq_lt hw1 hS_sub hS
    have hcard_pos : (0 : ℝ) < ((M + w - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < M + w - 1 by omega)
    exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_left h2 hcard_pos)
  have hMw : ((M + w - 1 : ℕ) : ℝ) = (M : ℝ) + (w : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  rw [hMw] at hcs
  have hw_pos : (0 : ℝ) < (w : ℝ) := by positivity
  have hk_sq : (k : ℝ) ^ 2 < ((M : ℝ) + (w : ℝ) - 1) * (1 + (k : ℝ) / (w : ℝ)) := by
    have hmul : (w : ℝ) ^ 2 * (k : ℝ) ^ 2 <
        (w : ℝ) ^ 2 * (((M : ℝ) + (w : ℝ) - 1) * (1 + (k : ℝ) / (w : ℝ))) := by
      calc
        (w : ℝ) ^ 2 * (k : ℝ) ^ 2 = ((w : ℝ) * (k : ℝ)) ^ 2 := by ring
        _ < ((M : ℝ) + (w : ℝ) - 1) * ((w : ℝ) ^ 2 + (w : ℝ) * k) := hcs
        _ = (w : ℝ) ^ 2 * (((M : ℝ) + (w : ℝ) - 1) * (1 + (k : ℝ) / (w : ℝ))) := by
          field
    exact lt_of_mul_lt_mul_left hmul (by positivity)
  have hkM : (k : ℝ) * (M : ℝ) / (w : ℝ) ≤ 2 * q ^ 3 := by
    rw [div_le_iff₀ hw_pos, ← hq4]
    calc
      (k : ℝ) * q ^ 4 ≤ (2 * q ^ 2) * q ^ 4 :=
        mul_le_mul_of_nonneg_right (hq2.symm ▸ hcoarse) (by positivity)
      _ = 2 * q ^ 3 * q ^ 3 := by ring
      _ ≤ 2 * q ^ 3 * (w : ℝ) := mul_le_mul_of_nonneg_left hw_gt.le (by positivity)
  have hkw : (k : ℝ) * ((w : ℝ) - 1) / (w : ℝ) ≤ 2 * q ^ 2 := by
    rw [div_le_iff₀ hw_pos]
    calc
      (k : ℝ) * ((w : ℝ) - 1) ≤ (k : ℝ) * (w : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg k)
      _ ≤ 2 * q ^ 2 * (w : ℝ) :=
        mul_le_mul_of_nonneg_right (hq2.symm ▸ hcoarse) hw_pos.le
  have hexp : ((M : ℝ) + (w : ℝ) - 1) * (1 + (k : ℝ) / (w : ℝ)) =
      (M : ℝ) + ((w : ℝ) - 1) + (k : ℝ) * (M : ℝ) / (w : ℝ) +
        (k : ℝ) * ((w : ℝ) - 1) / (w : ℝ) := by field
  have hlt_sq : (k : ℝ) ^ 2 < (q ^ 2 + 2 * q) ^ 2 := by
    have hq3_pos : 0 < q ^ 3 := by positivity
    have hq2_pos : 0 < q ^ 2 := by positivity
    have hexpand : (q ^ 2 + 2 * q) ^ 2 = q ^ 4 + 4 * q ^ 3 + 4 * q ^ 2 := by ring
    linarith only [hk_sq, hexp, hq4, hw_le, hkM, hkw, hq3_pos, hq2_pos, hexpand]
  rw [← hq2]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hlt_sq

private lemma fourth_root_bound {M : ℕ} (hM : BigM M) :
    2 * (M : ℝ) ^ (1 / 4 : ℝ) ≤ (1 / 32 : ℝ) * δ₀ * Real.sqrt M := by
  have hδ : 0 < δ₀ := δ₀_pos
  have hτ : 0 < τ₀ := τ₀_pos
  have hη : 0 < η₀ := η₀_pos
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (nat_ge_of_N0 hM))
  have hge : (2 : ℝ) ^ (24 : ℤ) * δ₀ ^ (-4 : ℤ) ≤ (M : ℝ) :=
    cast_ge_pow_δ₀ hM (by norm_num) (by norm_num)
  have h4 : (2 * (M : ℝ) ^ (1 / 4 : ℝ)) ^ 4 ≤ ((1 / 32 : ℝ) * δ₀ * Real.sqrt M) ^ 4 := by
    have hr1 : ((M : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (M : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]; norm_num
    have hr2 : (Real.sqrt M) ^ 4 = (M : ℝ) ^ 2 := by
      rw [show (Real.sqrt M) ^ 4 = (Real.sqrt M ^ 2) ^ 2 by ring, Real.sq_sqrt hMpos.le]
    have hmul : (16 : ℝ) ≤ (1 / 32 : ℝ) ^ 4 * δ₀ ^ 4 * (M : ℝ) := by
      calc
        (16 : ℝ) = (1 / 32 : ℝ) ^ 4 * δ₀ ^ 4 * ((2 : ℝ) ^ (24 : ℤ) * δ₀ ^ (-4 : ℤ)) := by
          have hδ : δ₀ ^ (4 : ℕ) * δ₀ ^ (-4 : ℤ) = 1 := by
            rw [← zpow_natCast, ← zpow_add₀ δ₀_pos.ne']; simp
          calc
            (16 : ℝ) = (1 / 32 : ℝ) ^ 4 * (2 : ℝ) ^ (24 : ℤ) * 1 := by norm_num
            _ = (1 / 32 : ℝ) ^ 4 * (2 : ℝ) ^ (24 : ℤ) * (δ₀ ^ (4 : ℕ) * δ₀ ^ (-4 : ℤ)) := by
              rw [hδ]
            _ = (1 / 32 : ℝ) ^ 4 * δ₀ ^ 4 * ((2 : ℝ) ^ (24 : ℤ) * δ₀ ^ (-4 : ℤ)) := by ring
        _ ≤ (1 / 32 : ℝ) ^ 4 * δ₀ ^ 4 * (M : ℝ) :=
          mul_le_mul_of_nonneg_left hge (by positivity)
    rw [mul_pow, hr1, mul_pow, mul_pow, hr2]
    nlinarith [mul_le_mul_of_nonneg_right hmul hMpos.le]
  exact le_of_pow_le_pow_left₀ (by decide) (by positivity) h4

private lemma transcript_base_le_half :
    (4 : ℝ) * ((mε : ℝ) * Real.exp 1 * δ₀) ^ (1 / (mε : ℝ)) ≤ 1 / 2 := by
  have hδ : 0 < δ₀ := δ₀_pos
  have hτ : 0 < τ₀ := τ₀_pos
  have hη : 0 < η₀ := η₀_pos
  have hpos : 0 < (mε : ℝ) * Real.exp 1 * δ₀ := by unfold mε; positivity
  suffices h1 : (8 : ℝ) * ((mε : ℝ) * Real.exp 1 * δ₀) ^ (1 / (mε : ℝ)) ≤ 1 by linarith
  have hpow : ((8 : ℝ) * ((mε : ℝ) * Real.exp 1 * δ₀) ^ (1 / (mε : ℝ))) ^ mε ≤ 1 := by
    rw [mul_pow, ← Real.rpow_natCast (((mε : ℝ) * Real.exp 1 * δ₀) ^ _),
      ← Real.rpow_mul hpos.le, one_div_mul_cancel (by unfold mε; norm_num), Real.rpow_one]
    have h8δ : (8 : ℝ) ^ mε * δ₀ ≤ (2 : ℝ) ^ (-25 : ℤ) := by
      have heq : (8 : ℝ) ^ mε * δ₀ = (2 : ℝ) ^ (-42000 : ℤ) := by
        have h8 : (8 : ℝ) ^ mε = (2 : ℝ) ^ (3 * 336000 : ℤ) := by
          rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℤ) by norm_num, ← zpow_natCast, ← zpow_mul, mε]
          exact congr_arg ((2 : ℝ) ^ ·) (by norm_num)
        rw [h8, δ₀, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        exact congr_arg ((2 : ℝ) ^ ·) (by norm_num)
      rw [heq]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    calc
      (8 : ℝ) ^ mε * ((mε : ℝ) * Real.exp 1 * δ₀)
        = ((mε : ℝ) * Real.exp 1) * ((8 : ℝ) ^ mε * δ₀) := by ring
      _ ≤ (336000 * 3) * (2 : ℝ) ^ (-25 : ℤ) := by
        refine mul_le_mul ?_ h8δ (by positivity) (by norm_num)
        rw [mε]; push_cast; linarith [exp_one_lt_three]
      _ ≤ 1 := by norm_num
  have hmε_ne : mε ≠ 0 := by unfold mε; norm_num
  exact le_of_pow_le_pow_left₀ hmε_ne (by positivity) (by simpa using hpow)

private def hasLargeSidon (C : Finset ℤ) (k₀ : ℕ) (A : Finset ℤ) : Prop :=
  ∃ S ⊆ A ∩ C, k₀ ≤ S.card ∧ IsSidonInt S

set_option maxHeartbeats 400000 in
-- Two-regime case analysis combining exponential binomial tails and the transcript lemma.
/-- **Corollary 4 (Single-container percolation bound)**: for any `M ≥ 2^{29400300}` and any
`C ⊆ [1, M]` with `|C| ≤ (1 + K₀ δ₀) √M`, retaining elements of `[1, M]` independently with
probability `1 - δ₀` leaves a Sidon subset of `A ∩ C` of size `≥ ⌈(1 - τ₀) √M⌉` with probability
at most `2 exp(-(δ₀² / 2048) √M)`. -/
private lemma single_container_percolation {M : ℕ} (hM : BigM M)
    {C : Finset ℤ} (hC_sub : C ⊆ Icc (1 : ℤ) (M : ℤ))
    (hC_card : (C.card : ℝ) ≤ (1 + (K₀ : ℝ) * δ₀) * Real.sqrt M) :
    finProb (Icc (1 : ℤ) (M : ℤ)) (1 - δ₀)
        (hasLargeSidon C ⌈(1 - τ₀) * Real.sqrt M⌉₊) ≤
      2 * Real.exp (-(δ₀ ^ 2 / 2048) * Real.sqrt M) := by
  have hM16 : 16 ≤ M := le_trans (by decide) (nat_ge_of_N0 hM)
  have hδpos : 0 < δ₀ := δ₀_pos
  have hδlt : δ₀ < 1 / 1000000 := δ₀_lt_inv_million
  have hp0 : 0 ≤ 1 - δ₀ := by linarith
  have hp1 : 1 - δ₀ ≤ 1 := by linarith
  set sM : ℝ := Real.sqrt M
  have hsM_pos : 0 < sM := Real.sqrt_pos.mpr (by positivity)
  set k₀ : ℕ := ⌈(1 - τ₀) * sM⌉₊
  have hk₀_ge : (1 - (5 / 8 : ℝ) * δ₀) * sM ≤ (k₀ : ℝ) := by
    have h1 : (1 - τ₀) * sM ≤ (k₀ : ℝ) := Nat.le_ceil _
    rwa [τ₀] at h1
  let Q : Finset ℤ → Prop := fun A₁ ↦ ∃ S ⊆ A₁, k₀ ≤ S.card ∧ IsSidonInt S
  have hinter : finProb (Icc (1 : ℤ) (M : ℤ)) (1 - δ₀) (hasLargeSidon C k₀) =
      finProb C (1 - δ₀) Q := finProb_inter hC_sub (1 - δ₀) Q
  rw [hinter]
  set n : ℕ := C.card
  by_cases hcase : (n : ℝ) ≤ (1 + (1 / 4 : ℝ) * δ₀) * sM
  · by_cases hnk : n < k₀
    · rw [finProb_eq_zero fun A₁ hA₁ ⟨S, hSA, hkS, _⟩ ↦ by
        have := (card_le_card hSA).trans (card_le_card hA₁); omega]
      positivity
    · push Not at hnk
      have hn_ge : sM / 2 ≤ (n : ℝ) := by
        have : (k₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnk
        nlinarith
      have hthr : ((1 - δ₀) + δ₀ / 16) * (n : ℝ) ≤ (k₀ : ℝ) := by
        have h1 : (1 - (15 / 16 : ℝ) * δ₀) * (n : ℝ) ≤
            (1 - (15 / 16 : ℝ) * δ₀) * ((1 + (1 / 4 : ℝ) * δ₀) * sM) :=
          mul_le_mul_of_nonneg_left hcase (by linarith)
        have h2 : (1 - (15 / 16 : ℝ) * δ₀) * ((1 + (1 / 4 : ℝ) * δ₀) * sM) ≤
            (1 - (5 / 8 : ℝ) * δ₀) * sM := by
          have : 0 ≤ δ₀ * sM := by positivity
          have : 0 ≤ δ₀ ^ 2 * sM := by positivity
          nlinarith
        linarith
      have hmono : finProb C (1 - δ₀) Q ≤
          finProb C (1 - δ₀) (fun A₁ ↦ ((1 - δ₀) + δ₀ / 16) * (n : ℝ) ≤ (A₁.card : ℝ)) :=
        finProb_mono hp0 hp1 fun A₁ _ ⟨S, hSA, hkS, _⟩ ↦
          hthr.trans (Nat.cast_le.mpr (hkS.trans (card_le_card hSA)))
      have htail := finProb_upper_tail (Ω := C) hp0 hp1
        (show 0 < δ₀ / 16 by positivity) (show δ₀ / 16 ≤ 1 by linarith)
      have hexp : Real.exp (-((δ₀ / 16) ^ 2 / 4) * (n : ℝ)) ≤
          Real.exp (-(δ₀ ^ 2 / 2048) * sM) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg δ₀])
      linarith [hmono.trans (htail.trans hexp), Real.exp_pos (-(δ₀ ^ 2 / 2048) * sM)]
  · push Not at hcase
    rw [← finProb_sdiff C δ₀ Q]
    have hsplit : finProb C δ₀ (fun D ↦ Q (C \ D)) ≤
        finProb C δ₀ (fun D ↦ (D.card : ℝ) ≤ (15 / 16 : ℝ) * δ₀ * (n : ℝ)) +
        finProb C δ₀ (fun D ↦ (15 / 16 : ℝ) * δ₀ * (n : ℝ) < (D.card : ℝ) ∧ Q (C \ D)) := by
      let B : Fin 2 → Finset ℤ → Prop := fun i D ↦
        if i = 0 then (D.card : ℝ) ≤ (15 / 16 : ℝ) * δ₀ * (n : ℝ)
        else (15 / 16 : ℝ) * δ₀ * (n : ℝ) < (D.card : ℝ) ∧ Q (C \ D)
      have h1 : finProb C δ₀ (fun D ↦ Q (C \ D)) ≤
          finProb C δ₀ (fun D ↦ ∃ i ∈ (univ : Finset (Fin 2)), B i D) := by
        refine finProb_mono hδpos.le (by linarith) fun D _ hQ ↦ ?_
        by_cases hle : (D.card : ℝ) ≤ (15 / 16 : ℝ) * δ₀ * (n : ℝ)
        · exact ⟨0, mem_univ _, by simp [B, hle]⟩
        · exact ⟨1, mem_univ _, by simp [B, lt_of_not_ge hle, hQ]⟩
      refine h1.trans ?_
      simpa [Fin.sum_univ_two, B] using
        finProb_exists_le hδpos.le (by linarith) (univ : Finset (Fin 2)) B
    have hB1 : finProb C δ₀ (fun D ↦ (D.card : ℝ) ≤ (15 / 16 : ℝ) * δ₀ * (n : ℝ)) ≤
        Real.exp (-(δ₀ ^ 2 / 2048) * sM) := by
      have heq : (15 / 16 : ℝ) * δ₀ = δ₀ - δ₀ / 16 := by ring
      rw [heq]
      have htail := finProb_lower_tail (Ω := C) hδpos.le (by linarith)
        (show 0 < δ₀ / 16 by positivity) (show δ₀ / 16 ≤ 1 by linarith)
      have hn_gt : sM < (n : ℝ) := by nlinarith
      exact htail.trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg δ₀]))
    have hB2 : finProb C δ₀ (fun D ↦ (15 / 16 : ℝ) * δ₀ * (n : ℝ) < (D.card : ℝ) ∧ Q (C \ D)) ≤
        Real.exp (-(δ₀ ^ 2 / 2048) * sM) := by
      set u : ℝ := ((n : ℝ) - sM) / (δ₀ * sM)
      have hδsM_pos : 0 < δ₀ * sM := by positivity
      have hn_eq : (n : ℝ) = (1 + u * δ₀) * sM := by
        simp only [u]; field
      have hu_gt : 1 / 4 < u := by
        rw [lt_div_iff₀ hδsM_pos]; linarith
      have hu_le : u ≤ (K₀ : ℝ) := by
        rw [div_le_iff₀ hδsM_pos]; linarith
      have hδsM_big : (32 : ℝ) ≤ δ₀ * sM := by
        have h1 := sqrt_ge_pow_δ₀ hM (a := 5) (b := 1) (by norm_num) (by norm_num)
        calc
          (32 : ℝ) = δ₀ * ((2 : ℝ) ^ (5 : ℤ) * δ₀ ^ (-1 : ℤ)) := by
            rw [mul_left_comm, zpow_neg_one, mul_inv_cancel₀ hδpos.ne']; norm_num
          _ ≤ δ₀ * sM := mul_le_mul_of_nonneg_left h1 hδpos.le
      by_cases hu5 : u ≤ 5 / 16
      · rw [finProb_eq_zero]
        · positivity
        · intro D hDC ⟨hDgt, S, hSCD, hkS, _⟩
          have hcard : (S.card : ℝ) + (D.card : ℝ) ≤ (n : ℝ) := by
            have hd : Disjoint S D := disjoint_sdiff_self_left.mono_left hSCD
            have hu_sub : S ∪ D ⊆ C := union_subset (hSCD.trans sdiff_subset) hDC
            exact_mod_cast (card_union_of_disjoint hd ▸ card_le_card hu_sub)
          have hSge : (1 - (5 / 8 : ℝ) * δ₀) * sM ≤ (S.card : ℝ) :=
            hk₀_ge.trans (Nat.cast_le.mpr hkS)
          rw [hn_eq] at hDgt hcard
          have huδ_pos : 0 < u * δ₀ ^ 2 * sM := by
            have : 0 < u := by linarith
            positivity
          nlinarith
      · push Not at hu5
        let E : Finset (Finset ℤ) :=
          (((C ×ˢ C) ×ˢ (C ×ˢ C)).filter fun q ↦
            q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧
              ¬ ((q.1.1 = q.2.1 ∧ q.1.2 = q.2.2) ∨ (q.1.1 = q.2.2 ∧ q.1.2 = q.2.1))).image
            fun q ↦ ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset ℤ)
        have hE_sub : ∀ e ∈ E, e ⊆ C := by
          intro e he
          obtain ⟨q, hq, rfl⟩ := mem_image.mp he
          have hmem := (mem_filter.mp hq).1
          simp only [mem_product] at hmem
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact hmem.1.1
          · exact hmem.1.2
          · exact hmem.2.1
          · exact hmem.2.2
        have hE_card : ∀ e ∈ E, e.card ≤ 4 := by
          intro e he
          obtain ⟨q, _, rfl⟩ := mem_image.mp he
          exact (card_insert_le _ _).trans (Nat.succ_le_succ
            ((card_insert_le _ _).trans (Nat.succ_le_succ
              ((card_insert_le _ _).trans (by simp)))))
        set mM : ℕ := ⌊sM + 2 * (M : ℝ) ^ (1 / 4 : ℝ)⌋₊
        have h4rt : 2 * (M : ℝ) ^ (1 / 4 : ℝ) ≤ (1 / 32 : ℝ) * δ₀ * sM :=
          fourth_root_bound hM
        have hmM_le : (mM : ℝ) ≤ sM + (1 / 32 : ℝ) * δ₀ * sM :=
          (Nat.floor_le (by positivity)).trans (by linarith)
        have hmM_gt : sM < (mM : ℝ) := by
          have h1 : (1 : ℝ) ≤ (M : ℝ) ^ (1 / 4 : ℝ) :=
            Real.one_le_rpow (by exact_mod_cast (show 1 ≤ M by omega)) (by norm_num)
          have hfl := Nat.lt_floor_add_one (sM + 2 * (M : ℝ) ^ (1 / 4 : ℝ))
          linarith
        have hmM_lt_n : mM < n := by
          have : (mM : ℝ) < (n : ℝ) := by rw [hn_eq]; nlinarith
          exact_mod_cast this
        set τC : ℕ := n - mM
        have hτC_cast : (τC : ℝ) = (n : ℝ) - (mM : ℝ) := Nat.cast_sub hmM_lt_n.le
        have hτC_ge : (u - 1 / 32) * (δ₀ * sM) ≤ (τC : ℝ) := by
          rw [hτC_cast, hn_eq]; linarith
        have hτC_gt7 : (7 / 32 : ℝ) * (δ₀ * sM) < (τC : ℝ) := by
          linarith [mul_lt_mul_of_pos_right hu_gt hδsM_pos]
        have hτC_lt : (τC : ℝ) < (K₀ : ℝ) * (δ₀ * sM) := by
          rw [hτC_cast, hn_eq]
          linarith [mul_le_mul_of_nonneg_right hu_le hδsM_pos.le]
        have hE_hit : ∀ H ⊆ C, (∀ e ∈ E, (e ∩ H).Nonempty) → τC ≤ H.card := by
          intro H hHC hhit
          have hsid : IsSidonInt (C \ H) := by
            intro a ha b hb c hc d hd hadd
            rw [mem_sdiff] at ha hb hc hd
            by_contra hnot
            have he : ({a, b, c, d} : Finset ℤ) ∈ E := by
              refine mem_image.mpr ⟨((a, b), (c, d)), ?_, rfl⟩
              exact mem_filter.mpr
                ⟨mem_product.mpr ⟨mem_product.mpr ⟨ha.1, hb.1⟩, mem_product.mpr ⟨hc.1, hd.1⟩⟩,
                  hadd, hnot⟩
            obtain ⟨z, hz⟩ := hhit _ he
            rw [mem_inter] at hz
            simp only [mem_insert, mem_singleton] at hz
            rcases hz.1 with rfl | rfl | rfl | rfl
            · exact ha.2 hz.2
            · exact hb.2 hz.2
            · exact hc.2 hz.2
            · exact hd.2 hz.2
          have hlt := sidon_card_lt_erdos_turan hM16 (sdiff_subset.trans hC_sub) hsid
          have hle_mM : (C \ H).card ≤ mM :=
            Nat.le_floor (le_of_lt hlt)
          have hcs : (C \ H).card = n - H.card := card_sdiff_of_subset hHC
          have hHn : H.card ≤ n := card_le_card hHC
          omega
        set s : ℕ := ⌊(u - 5 / 16) * (δ₀ * sM)⌋₊
        have hs_le : (s : ℝ) ≤ (u - 5 / 16) * (δ₀ * sM) := Nat.floor_le (by positivity)
        have hdrop : (1 / (mε : ℝ)) * (τC : ℝ) ≤ (τC : ℝ) - (s : ℝ) := by
          have h1 : (9 / 32 : ℝ) * (δ₀ * sM) ≤ (τC : ℝ) - (s : ℝ) := by linarith
          have h2 : (1 / (mε : ℝ)) * (τC : ℝ) ≤ (1 / 4 : ℝ) * (δ₀ * sM) := by
            have hmε_eq : (1 / (mε : ℝ)) * (K₀ : ℝ) = 1 / 4 := by
              unfold mε K₀; norm_num
            calc
              (1 / (mε : ℝ)) * (τC : ℝ) ≤ (1 / (mε : ℝ)) * ((K₀ : ℝ) * (δ₀ * sM)) :=
                mul_le_mul_of_nonneg_left hτC_lt.le (by unfold mε; positivity)
              _ = ((1 / (mε : ℝ)) * (K₀ : ℝ)) * (δ₀ * sM) := by ring
              _ = (1 / 4 : ℝ) * (δ₀ * sM) := by rw [hmε_eq]
          linarith
        have hmono : finProb C δ₀
            (fun D ↦ (15 / 16 : ℝ) * δ₀ * (n : ℝ) < (D.card : ℝ) ∧ Q (C \ D)) ≤
            finProb C δ₀
              (fun D ↦ ∃ T ⊆ C \ D, T.card ≤ s ∧ ∀ e ∈ E, (e ∩ (T ∪ D)).Nonempty) := by
          refine finProb_mono hδpos.le (by linarith) fun D hDC ⟨hDgt, S, hSCD, hkS, hSsid⟩ ↦ ?_
          refine ⟨(C \ D) \ S, sdiff_subset, ?_, ?_⟩
          · refine Nat.le_floor ?_
            have hTcard : (((C \ D) \ S).card : ℝ) = (n : ℝ) - (D.card : ℝ) - (S.card : ℝ) := by
              rw [card_sdiff_of_subset hSCD, card_sdiff_of_subset hDC,
                Nat.cast_sub ((card_le_card hSCD).trans (by rw [card_sdiff_of_subset hDC])),
                Nat.cast_sub (card_le_card hDC)]
            have hSge : (1 - (5 / 8 : ℝ) * δ₀) * sM ≤ (S.card : ℝ) :=
              hk₀_ge.trans (Nat.cast_le.mpr hkS)
            have huδ_pos : 0 < u * (δ₀ ^ 2 * sM) := by positivity
            have hident : (1 + u * δ₀) * sM - (15 / 16 : ℝ) * δ₀ * ((1 + u * δ₀) * sM) -
                (1 - (5 / 8 : ℝ) * δ₀) * sM =
                (u - 5 / 16) * (δ₀ * sM) - (15 / 16 : ℝ) * (u * (δ₀ ^ 2 * sM)) := by ring
            rw [hTcard]; rw [hn_eq] at hDgt ⊢
            linarith only [hDgt, hSge, huδ_pos, hident]
          · intro e he
            obtain ⟨q, hq, rfl⟩ := mem_image.mp he
            obtain ⟨hmem, hadd, hnot⟩ := mem_filter.mp hq
            simp only [mem_product] at hmem
            by_contra! hempty
            have hinS {z : ℤ} (hzC : z ∈ C)
                (hze : z ∈ ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset ℤ)) : z ∈ S := by
              by_contra hzS
              have hzTD : z ∈ ((C \ D) \ S) ∪ D := by
                by_cases hzD : z ∈ D
                · exact mem_union_right _ hzD
                · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hzC, hzD⟩, hzS⟩)
              exact Finset.notMem_empty z (hempty ▸ mem_inter.mpr ⟨hze, hzTD⟩)
            exact hnot (hSsid q.1.1 (hinS hmem.1.1 (by simp))
              q.1.2 (hinS hmem.1.2 (by simp))
              q.2.1 (hinS hmem.2.1 (by simp))
              q.2.2 (hinS hmem.2.2 (by simp)) hadd)
        have hδε : δ₀ < 1 / (mε : ℝ) := by
          unfold mε; linarith
        have hlem2 := hitting_set_drop_prob (r := 4) (by decide) hδpos hδε
          (by unfold mε; norm_num) hE_sub hE_card hE_hit hdrop
        have hrew_base : Real.exp 1 * δ₀ / (1 / (mε : ℝ)) = (mε : ℝ) * Real.exp 1 * δ₀ := by
          rw [one_div, div_inv_eq_mul]; ring
        rw [hrew_base] at hlem2
        have hpow_le : ((4 : ℝ) * ((mε : ℝ) * Real.exp 1 * δ₀) ^ (1 / (mε : ℝ))) ^ τC ≤
            (1 / 2 : ℝ) ^ τC :=
          pow_le_pow_left₀ (by positivity) transcript_base_le_half τC
        have hhalf_exp : (1 / 2 : ℝ) ^ τC ≤ Real.exp (-(δ₀ ^ 2 / 2048) * sM) := by
          rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_pow,
            Real.log_exp, one_div, Real.log_inv]
          have h1 : (7 / 64 : ℝ) * (δ₀ * sM) ≤ (τC : ℝ) * Real.log 2 := by
            calc
              (7 / 64 : ℝ) * (δ₀ * sM) = ((7 / 32 : ℝ) * (δ₀ * sM)) * (1 / 2) := by ring
              _ ≤ (τC : ℝ) * Real.log 2 :=
                mul_le_mul hτC_gt7.le half_lt_log_two.le (by norm_num) (Nat.cast_nonneg _)
          nlinarith
        exact hmono.trans (hlem2.trans (hpow_le.trans hhalf_exp))
    linarith

end WindowAndPercolation

/-! ### Section 5: Sub-Exponential Degree-1 Containers for Near-Extremal Sidon Sets -/

section Containers

private lemma range_bounds {M : ℕ} (hM : BigM M) :
    (10 ^ 10 : ℝ) ≤ τ₀ * (M : ℝ) ∧
    (10 ^ 5 : ℝ) ≤ τ₀ ^ 2 * Real.sqrt M ∧
    (1 : ℝ) < τ₀ * Real.sqrt M ∧
    2 / (M : ℝ) < (1 / 10 ^ 10 : ℝ) * η₀ := by
  have hδ : 0 < δ₀ := δ₀_pos
  have hτ : 0 < τ₀ := τ₀_pos
  have hη : 0 < η₀ := η₀_pos
  have h1 : (10 ^ 10 : ℝ) ≤ τ₀ * (M : ℝ) := by
    have hm := cast_ge_pow_δ₀ hM (a := 35) (b := 1) (by norm_num) (by norm_num)
    calc
      (10 ^ 10 : ℝ) ≤ (5 / 8 : ℝ) * (2 : ℝ) ^ (35 : ℤ) := by norm_num
      _ = τ₀ * ((2 : ℝ) ^ (35 : ℤ) * δ₀ ^ (-1 : ℤ)) := by
        unfold τ₀
        rw [zpow_neg_one, show (5 / 8 : ℝ) * δ₀ * ((2 : ℝ) ^ (35 : ℤ) * δ₀⁻¹) =
          (5 / 8 : ℝ) * (2 : ℝ) ^ (35 : ℤ) * (δ₀ * δ₀⁻¹) by ring,
          mul_inv_cancel₀ hδ.ne', mul_one]
      _ ≤ τ₀ * (M : ℝ) := mul_le_mul_of_nonneg_left hm τ₀_pos.le
  have h2 : (10 ^ 5 : ℝ) ≤ τ₀ ^ 2 * Real.sqrt M := by
    have hs := sqrt_ge_pow_δ₀ hM (a := 20) (b := 2) (by norm_num) (by norm_num)
    calc
      (10 ^ 5 : ℝ) ≤ (5 / 8 : ℝ) ^ 2 * (2 : ℝ) ^ (20 : ℤ) := by norm_num
      _ = τ₀ ^ 2 * ((2 : ℝ) ^ (20 : ℤ) * δ₀ ^ (-2 : ℤ)) := by
        unfold τ₀
        have hcancel : δ₀ ^ (2 : ℕ) * δ₀ ^ (-2 : ℤ) = 1 := by
          rw [← zpow_natCast, ← zpow_add₀ hδ.ne']; simp
        calc
          (5 / 8 : ℝ) ^ 2 * (2 : ℝ) ^ (20 : ℤ) =
              (5 / 8 : ℝ) ^ 2 * (2 : ℝ) ^ (20 : ℤ) * (δ₀ ^ (2 : ℕ) * δ₀ ^ (-2 : ℤ)) := by
            rw [hcancel, mul_one]
          _ = ((5 / 8 : ℝ) * δ₀) ^ 2 * ((2 : ℝ) ^ (20 : ℤ) * δ₀ ^ (-2 : ℤ)) := by ring
      _ ≤ τ₀ ^ 2 * Real.sqrt M := mul_le_mul_of_nonneg_left hs (by positivity)
  have h3 : (1 : ℝ) < τ₀ * Real.sqrt M := by
    have hτ1 := τ₀_lt
    nlinarith
  have h4 : 2 / (M : ℝ) < (1 / 10 ^ 10 : ℝ) * η₀ := by
    have hMpos : (0 : ℝ) < (M : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (nat_ge_of_N0 hM))
    rw [div_lt_iff₀ hMpos]
    have hm := cast_ge_pow_δ₀ hM (a := 35) (b := 1) (by norm_num) (by norm_num)
    calc
      (2 : ℝ) < (1 / 10 ^ 10 : ℝ) * 2250 * (2 : ℝ) ^ (35 : ℤ) := by norm_num
      _ = (1 / 10 ^ 10 : ℝ) * η₀ * ((2 : ℝ) ^ (35 : ℤ) * δ₀ ^ (-1 : ℤ)) := by
        unfold η₀
        rw [zpow_neg_one,
          show (1 / 10 ^ 10 : ℝ) * (2250 * δ₀) * ((2 : ℝ) ^ (35 : ℤ) * δ₀⁻¹) =
            (1 / 10 ^ 10 : ℝ) * 2250 * (2 : ℝ) ^ (35 : ℤ) * (δ₀ * δ₀⁻¹) by ring,
          mul_inv_cancel₀ hδ.ne', mul_one]
      _ ≤ (1 / 10 ^ 10 : ℝ) * η₀ * (M : ℝ) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
  exact ⟨h1, h2, h3, h4⟩

private lemma k₀_bounds {M : ℕ} (hM : BigM M) :
    (1 - τ₀) * Real.sqrt M ≤ (⌈(1 - τ₀) * Real.sqrt M⌉₊ : ℝ) ∧
    (⌈(1 - τ₀) * Real.sqrt M⌉₊ : ℝ) < Real.sqrt M := by
  refine ⟨Nat.le_ceil _, ?_⟩
  have h1 := Nat.ceil_lt_add_one (show 0 ≤ (1 - τ₀) * Real.sqrt M from
    mul_nonneg (by linarith [τ₀_lt]) (Real.sqrt_nonneg M))
  have h2 := (range_bounds hM).2.2.1
  linarith

/-- **Lemma 5 (Sub-interval uniformity of `S`)**: for any Sidon set `S ⊆ [1, M]` of size
`k₀ = ⌈(1 - τ₀) √M⌉` and any sub-interval `[x₀, x₀ + r - 1] ⊆ [1, M]` of length `r ≥ 1`,
`|S ∩ [x₀, x₀ + r - 1]|` is concentrated around `(r / M) k₀` up to `O(h₀ k₀ / M + √(τ₀ r))`. -/
private lemma sidon_interval_uniform {M : ℕ} (hM : BigM M) {S : Finset ℤ}
    (hS_sub : S ⊆ Icc (1 : ℤ) (M : ℤ)) (hS : IsSidonInt S)
    (hS_card : S.card = ⌈(1 - τ₀) * Real.sqrt M⌉₊)
    {r : ℕ} (hr : 1 ≤ r) {x₀ : ℤ} (hx1 : 1 ≤ x₀) (hx2 : x₀ + (r : ℤ) - 1 ≤ (M : ℤ)) :
    let h₀ : ℕ := ⌊τ₀ * (M : ℝ)⌋₊
    let k₀ : ℕ := ⌈(1 - τ₀) * Real.sqrt M⌉₊
    ((r : ℝ) - (h₀ : ℝ) + 1) / ((M : ℝ) + (h₀ : ℝ) - 1) * (k₀ : ℝ) -
        (7 / 4 : ℝ) * Real.sqrt (τ₀ * (r : ℝ)) ≤
      ((S ∩ Icc x₀ (x₀ + (r : ℤ) - 1)).card : ℝ) ∧
    ((S ∩ Icc x₀ (x₀ + (r : ℤ) - 1)).card : ℝ) ≤
      ((r : ℝ) + (h₀ : ℝ) - 1) / ((M : ℝ) + (h₀ : ℝ) - 1) * (k₀ : ℝ) +
        (7 / 4 : ℝ) * Real.sqrt (τ₀ * ((r : ℝ) + (h₀ : ℝ) - 1)) := by
  obtain ⟨hτM, hτ2sM, _, _⟩ := range_bounds hM
  obtain ⟨hk₀_ge, hk₀_lt⟩ := k₀_bounds hM
  have hM1 : 1 ≤ M := le_trans (by decide) (nat_ge_of_N0 hM)
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hτ_pos : 0 < τ₀ := τ₀_pos
  set h₀ : ℕ := ⌊τ₀ * (M : ℝ)⌋₊
  set k₀ : ℕ := ⌈(1 - τ₀) * Real.sqrt M⌉₊
  have hh₀_le : (h₀ : ℝ) ≤ τ₀ * (M : ℝ) := Nat.floor_le (by positivity)
  have hh₀_gt : τ₀ * (M : ℝ) - 1 < (h₀ : ℝ) := by linarith [Nat.lt_floor_add_one (τ₀ * (M : ℝ))]
  have hh₀_half : τ₀ * (M : ℝ) / 2 ≤ (h₀ : ℝ) := by linarith
  have hh₀_1 : 1 ≤ h₀ := Nat.le_floor (by exact_mod_cast (show (1 : ℝ) ≤ τ₀ * (M : ℝ) by linarith))
  have hh₀_pos : (0 : ℝ) < (h₀ : ℝ) := by positivity
  set I : Finset ℤ := Icc (2 - (h₀ : ℤ)) (M : ℤ)
  set D : ℝ := (M : ℝ) + (h₀ : ℝ) - 1
  have hD_pos : 0 < D := by simp only [D]; linarith
  have hI_card : (I.card : ℝ) = D := by
    rw [card_window_range hM1 hh₀_1, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  set ubar : ℝ := (h₀ : ℝ) * (k₀ : ℝ) / D
  have hsum_u : ∑ t ∈ I, (winCount S h₀ t : ℝ) = (h₀ : ℝ) * (k₀ : ℝ) := by
    rw [sum_winCount hh₀_1 hS_sub, hS_card]
  set V₀ : ℝ := ∑ t ∈ I, ((winCount S h₀ t : ℝ) - ubar) ^ 2
  have hV₀_nonneg : 0 ≤ V₀ := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hV₀_le : V₀ ≤ (7 / 4 : ℝ) ^ 2 * τ₀ * (h₀ : ℝ) ^ 2 := by
    have hexp : V₀ = (∑ t ∈ I, (winCount S h₀ t : ℝ) ^ 2) - ((h₀ : ℝ) * (k₀ : ℝ)) ^ 2 / D := by
      have : ∀ t : ℤ, ((winCount S h₀ t : ℝ) - ubar) ^ 2 =
          (winCount S h₀ t : ℝ) ^ 2 - 2 * ubar * (winCount S h₀ t : ℝ) + ubar ^ 2 :=
        fun _ ↦ by ring
      simp_rw [V₀, this]
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum_u, sum_const, nsmul_eq_mul, hI_card]
      simp only [ubar]; field
    have hsq_lt := sum_winCount_sq_lt (w := h₀) hh₀_1 hS_sub hS
    rw [hS_card] at hsq_lt
    have hrat : 1 - (k₀ : ℝ) ^ 2 / D ≤ 3 * τ₀ := by
      have hk2 : (1 - τ₀) ^ 2 * (M : ℝ) ≤ (k₀ : ℝ) ^ 2 := by
        have h1 : 0 ≤ (1 - τ₀) * Real.sqrt M :=
          mul_nonneg (by linarith [τ₀_lt]) (Real.sqrt_nonneg M)
        calc
          (1 - τ₀) ^ 2 * (M : ℝ) = ((1 - τ₀) * Real.sqrt M) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hMpos.le]
          _ ≤ (k₀ : ℝ) ^ 2 := pow_le_pow_left₀ h1 hk₀_ge 2
      have hD_le : D ≤ (1 + τ₀) * (M : ℝ) := by simp only [D]; linarith
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hD_pos]
      calc
        (1 - 3 * τ₀) * D ≤ (1 - 3 * τ₀) * ((1 + τ₀) * (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hD_le (by linarith [τ₀_lt])
        _ ≤ (1 - τ₀) ^ 2 * (M : ℝ) := by
          have : 0 ≤ τ₀ ^ 2 * (M : ℝ) := by positivity
          nlinarith
        _ ≤ (k₀ : ℝ) ^ 2 := hk2
    have hk_small : (k₀ : ℝ) ≤ (1 / 100 : ℝ) * τ₀ * (h₀ : ℝ) := by
      have h1 : Real.sqrt M ≤ (1 / 200 : ℝ) * τ₀ ^ 2 * (M : ℝ) := by
        have := mul_le_mul_of_nonneg_right hτ2sM (Real.sqrt_nonneg M)
        rw [mul_assoc, Real.mul_self_sqrt hMpos.le] at this
        linarith
      have h2 : (1 / 200 : ℝ) * τ₀ ^ 2 * (M : ℝ) ≤ (1 / 100 : ℝ) * τ₀ * (h₀ : ℝ) := by
        have := mul_le_mul_of_nonneg_left hh₀_half τ₀_pos.le
        linarith
      linarith
    have hV1 : V₀ ≤ (h₀ : ℝ) ^ 2 * (1 - (k₀ : ℝ) ^ 2 / D) + (h₀ : ℝ) * (k₀ : ℝ) := by
      have : (h₀ : ℝ) ^ 2 - ((h₀ : ℝ) * (k₀ : ℝ)) ^ 2 / D =
          (h₀ : ℝ) ^ 2 * (1 - (k₀ : ℝ) ^ 2 / D) := by ring
      linarith
    calc
      V₀ ≤ (h₀ : ℝ) ^ 2 * (3 * τ₀) + (h₀ : ℝ) * ((1 / 100 : ℝ) * τ₀ * (h₀ : ℝ)) := by
        linarith [mul_le_mul_of_nonneg_left hrat (sq_nonneg (h₀ : ℝ)),
          mul_le_mul_of_nonneg_left hk_small hh₀_pos.le]
      _ = (301 / 100 : ℝ) * τ₀ * (h₀ : ℝ) ^ 2 := by ring
      _ ≤ (7 / 4 : ℝ) ^ 2 * τ₀ * (h₀ : ℝ) ^ 2 := by
        have : 0 ≤ τ₀ * (h₀ : ℝ) ^ 2 := by positivity
        nlinarith
  have hdev {J' : Finset ℤ} (hJ' : J' ⊆ I) :
      |∑ t ∈ J', ((winCount S h₀ t : ℝ) - ubar)| ≤
        (7 / 4 : ℝ) * (h₀ : ℝ) * Real.sqrt (τ₀ * J'.card) := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := J') (f := fun t ↦ (winCount S h₀ t : ℝ) - ubar)
    have h2 : ∑ t ∈ J', ((winCount S h₀ t : ℝ) - ubar) ^ 2 ≤ V₀ :=
      sum_le_sum_of_subset_of_nonneg hJ' fun _ _ _ ↦ sq_nonneg _
    have hsq : (∑ t ∈ J', ((winCount S h₀ t : ℝ) - ubar)) ^ 2 ≤
        ((7 / 4 : ℝ) * (h₀ : ℝ) * Real.sqrt (τ₀ * J'.card)) ^ 2 := by
      calc
        (∑ t ∈ J', ((winCount S h₀ t : ℝ) - ubar)) ^ 2
          ≤ (J'.card : ℝ) * V₀ := h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
        _ ≤ (J'.card : ℝ) * ((7 / 4 : ℝ) ^ 2 * τ₀ * (h₀ : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hV₀_le (Nat.cast_nonneg _)
        _ = ((7 / 4 : ℝ) * (h₀ : ℝ) * Real.sqrt (τ₀ * J'.card)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    exact abs_le_of_sq_le_sq hsq (by positivity)
  set J : Finset ℤ := Icc x₀ (x₀ + (r : ℤ) - 1)
  refine ⟨?_, ?_⟩
  · by_cases hrh : r < h₀
    · have hrle : (r : ℝ) + 1 ≤ (h₀ : ℝ) := by exact_mod_cast hrh
      have hneg : ((r : ℝ) - (h₀ : ℝ) + 1) / D * (k₀ : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) hD_pos.le)
          (Nat.cast_nonneg _)
      have hsr : 0 ≤ (7 / 4 : ℝ) * Real.sqrt (τ₀ * (r : ℝ)) := by positivity
      linarith [show (0 : ℝ) ≤ ((S ∩ J).card : ℝ) from Nat.cast_nonneg _]
    · push Not at hrh
      let Im : Finset ℤ := Icc x₀ (x₀ + (r : ℤ) - (h₀ : ℤ))
      have hIm_sub : Im ⊆ I := fun t ht ↦ by
        simp only [Im, I, mem_Icc] at ht ⊢; omega
      have hIm_card : (Im.card : ℝ) = (r : ℝ) - (h₀ : ℝ) + 1 := by
        rw [Int.card_Icc]
        have : (x₀ + (r : ℤ) - (h₀ : ℤ) + 1 - x₀).toNat = r - h₀ + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_sub hrh, Nat.cast_one]
      have hIm_le_r : (Im.card : ℝ) ≤ (r : ℝ) := by linarith
      have hsum_le : ∑ t ∈ Im, (winCount S h₀ t : ℝ) ≤ (h₀ : ℝ) * ((S ∩ J).card : ℝ) := by
        have hsub_t {t : ℤ} (ht : t ∈ Im) : S ∩ Icc t (t + (h₀ : ℤ) - 1) ⊆ S ∩ J := by
          intro a ha
          simp only [Im, J, mem_inter, mem_Icc] at ht ha ⊢
          exact ⟨ha.1, by omega, by omega⟩
        have hpw (t : ℤ) (ht : t ∈ Im) : (winCount S h₀ t : ℝ) =
            ∑ a ∈ S ∩ J, if a ∈ Icc t (t + (h₀ : ℤ) - 1) then (1 : ℝ) else 0 := by
          have hint : (S ∩ J) ∩ Icc t (t + (h₀ : ℤ) - 1) = S ∩ Icc t (t + (h₀ : ℤ) - 1) := by
            ext a; simp only [mem_inter]
            exact ⟨fun ⟨⟨haS, _⟩, haI⟩ ↦ ⟨haS, haI⟩,
              fun ⟨haS, haI⟩ ↦ ⟨mem_inter.mp (hsub_t ht (mem_inter.mpr ⟨haS, haI⟩)), haI⟩⟩
          rw [← sum_filter, filter_mem_eq_inter, hint, sum_const, nsmul_eq_mul, mul_one, winCount]
        rw [sum_congr rfl hpw, sum_comm]
        calc
          ∑ a ∈ S ∩ J, ∑ t ∈ Im, (if a ∈ Icc t (t + (h₀ : ℤ) - 1) then (1 : ℝ) else 0)
            ≤ ∑ _a ∈ S ∩ J, (h₀ : ℝ) := by
              refine sum_le_sum fun a _ ↦ ?_
              rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
              have hsub2 : {t ∈ Im | a ∈ Icc t (t + (h₀ : ℤ) - 1)} ⊆
                  Icc (a - (h₀ : ℤ) + 1) a := fun t ht ↦ by
                simp only [mem_filter, mem_Icc] at ht ⊢; omega
              have hle := card_le_card hsub2
              rw [Int.card_Icc] at hle
              have : (a + 1 - (a - (h₀ : ℤ) + 1)).toNat = h₀ := by omega
              rw [this] at hle
              exact_mod_cast hle
          _ = (h₀ : ℝ) * ((S ∩ J).card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
      have hd := (abs_le.mp (hdev hIm_sub)).1
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hd
      have hsr : Real.sqrt (τ₀ * (Im.card : ℝ)) ≤ Real.sqrt (τ₀ * (r : ℝ)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hIm_le_r τ₀_pos.le)
      have hcomb : (h₀ : ℝ) *
          (((r : ℝ) - (h₀ : ℝ) + 1) / D * (k₀ : ℝ) -
            (7 / 4 : ℝ) * Real.sqrt (τ₀ * (r : ℝ))) ≤
          (h₀ : ℝ) * ((S ∩ J).card : ℝ) := by
        have heq : (Im.card : ℝ) * ubar =
            (h₀ : ℝ) * (((r : ℝ) - (h₀ : ℝ) + 1) / D * (k₀ : ℝ)) := by
          rw [hIm_card]; simp only [ubar]; ring
        nlinarith [mul_le_mul_of_nonneg_left hsr hh₀_pos.le]
      exact le_of_mul_le_mul_left hcomb hh₀_pos
  · let Ip : Finset ℤ := Icc (x₀ - (h₀ : ℤ) + 1) (x₀ + (r : ℤ) - 1)
    have hIp_sub : Ip ⊆ I := fun t ht ↦ by
      simp only [Ip, I, mem_Icc] at ht ⊢; omega
    have hIp_card : (Ip.card : ℝ) = (r : ℝ) + (h₀ : ℝ) - 1 := by
      rw [Int.card_Icc]
      have : (x₀ + (r : ℤ) - 1 + 1 - (x₀ - (h₀ : ℤ) + 1)).toNat = r + h₀ - 1 := by omega
      rw [this, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    have hsum_ge : (h₀ : ℝ) * ((S ∩ J).card : ℝ) ≤ ∑ t ∈ Ip, (winCount S h₀ t : ℝ) := by
      have hpw (t : ℤ) :
          ∑ a ∈ S ∩ J, (if a ∈ Icc t (t + (h₀ : ℤ) - 1) then (1 : ℝ) else 0) ≤
            (winCount S h₀ t : ℝ) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast card_le_card fun a ha ↦ by
          simp only [mem_filter, mem_inter] at ha ⊢
          exact ⟨ha.1.1, ha.2⟩
      calc
        (h₀ : ℝ) * ((S ∩ J).card : ℝ)
          = ∑ a ∈ S ∩ J, ∑ t ∈ Ip,
              (if a ∈ Icc t (t + (h₀ : ℤ) - 1) then (1 : ℝ) else 0) := by
            have hin {a : ℤ} (ha : a ∈ S ∩ J) :
                ∑ t ∈ Ip, (if a ∈ Icc t (t + (h₀ : ℤ) - 1) then (1 : ℝ) else 0) = (h₀ : ℝ) := by
              have haJ := mem_Icc.mp (mem_inter.mp ha).2
              rw [← sum_filter]
              have hflt : {t ∈ Ip | a ∈ Icc t (t + (h₀ : ℤ) - 1)} =
                  Icc (a - (h₀ : ℤ) + 1) a := by
                ext t; simp only [Ip, mem_filter, mem_Icc]; omega
              rw [hflt, sum_const, nsmul_eq_mul, mul_one, Int.card_Icc]
              have : (a + 1 - (a - (h₀ : ℤ) + 1)).toNat = h₀ := by omega
              rw [this]
            rw [sum_congr rfl fun a ha ↦ hin ha, sum_const, nsmul_eq_mul, mul_comm]
        _ = ∑ t ∈ Ip, ∑ a ∈ S ∩ J,
              (if a ∈ Icc t (t + (h₀ : ℤ) - 1) then (1 : ℝ) else 0) := sum_comm
        _ ≤ ∑ t ∈ Ip, (winCount S h₀ t : ℝ) := sum_le_sum fun t _ ↦ hpw t
    have hd := (abs_le.mp (hdev hIp_sub)).2
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hd
    have hcomb : (h₀ : ℝ) * ((S ∩ J).card : ℝ) ≤
        (h₀ : ℝ) * (((r : ℝ) + (h₀ : ℝ) - 1) / D * (k₀ : ℝ) +
          (7 / 4 : ℝ) * Real.sqrt (τ₀ * ((r : ℝ) + (h₀ : ℝ) - 1))) := by
      have heq : ((r : ℝ) + (h₀ : ℝ) - 1) * ubar =
          (h₀ : ℝ) * (((r : ℝ) + (h₀ : ℝ) - 1) / D * (k₀ : ℝ)) := by
        simp only [ubar]; ring
      rw [hIp_card] at hd
      linarith
    exact le_of_mul_le_mul_left hcomb hh₀_pos

private lemma sum_Icc_sq (h : ℕ) (hh : 1 ≤ h) :
    6 * ∑ u ∈ Icc (1 : ℤ) ((h : ℤ) - 1), (u : ℝ) ^ 2 =
      ((h : ℝ) - 1) * (h : ℝ) * (2 * (h : ℝ) - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  clear hh
  induction m with
  | zero => simp
  | succ n ih =>
    have hsp : Icc (1 : ℤ) (((n + 1 + 1 : ℕ) : ℤ) - 1) =
        insert ((n : ℤ) + 1) (Icc (1 : ℤ) (((n + 1 : ℕ) : ℤ) - 1)) := by
      ext u; simp only [mem_Icc, mem_insert, Nat.cast_add, Nat.cast_one]; omega
    have hnot : ((n : ℤ) + 1) ∉ Icc (1 : ℤ) (((n + 1 : ℕ) : ℤ) - 1) := by
      simp only [mem_Icc, Nat.cast_add, Nat.cast_one]; omega
    rw [hsp, sum_insert hnot, mul_add, ih]
    push_cast; ring

private lemma sum_Icc_h_sub_mul (h : ℕ) (hh : 1 ≤ h) :
    6 * ∑ u ∈ Icc (1 : ℤ) ((h : ℤ) - 1), ((h : ℝ) - u) * (u : ℝ) =
      (h : ℝ) * ((h : ℝ) ^ 2 - 1) := by
  have hexp : ∑ u ∈ Icc (1 : ℤ) ((h : ℤ) - 1), ((h : ℝ) - u) * (u : ℝ) =
      (h : ℝ) * (∑ u ∈ Icc (1 : ℤ) ((h : ℤ) - 1), (u : ℝ)) -
        ∑ u ∈ Icc (1 : ℤ) ((h : ℤ) - 1), (u : ℝ) ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  have hlin : 2 * ∑ u ∈ Icc (1 : ℤ) ((h : ℤ) - 1), (u : ℝ) = (h : ℝ) * ((h : ℝ) - 1) := by
    have h1 := two_mul_sum_w_sub h hh
    have hcard : ((Icc (1 : ℤ) ((h : ℤ) - 1)).card : ℝ) = (h : ℝ) - 1 := by
      rw [Int.card_Icc]
      have : ((h : ℤ) - 1 + 1 - 1).toNat = h - 1 := by omega
      rw [this, Nat.cast_sub hh, Nat.cast_one]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hcard] at h1
    linarith
  have hsq := sum_Icc_sq h hh
  rw [hexp]
  have hmul : 6 * ((h : ℝ) * ∑ u ∈ Icc (1 : ℤ) ((h : ℤ) - 1), (u : ℝ)) =
      3 * (h : ℝ) * (2 * ∑ u ∈ Icc (1 : ℤ) ((h : ℤ) - 1), (u : ℝ)) := by ring
  linarith [hmul, congr_arg ((3 * (h : ℝ)) * ·) hlin]

set_option maxHeartbeats 400000 in
-- Three-part window decomposition with boundary-ramp summation and Cauchy–Schwarz.
/-- **Lemma 6 (Sharp one-sided missing-difference bound)**: with `h = ⌊η₀ M⌋₊`, the tent-weighted
count of missing positive differences in `[1, h - 1]` is at most `(1 / 5) η₀² M`. -/
private lemma missing_diff_weighted_le {M : ℕ} (hM : BigM M) {S : Finset ℤ}
    (hS_sub : S ⊆ Icc (1 : ℤ) (M : ℤ)) (hS : IsSidonInt S)
    (hS_card : S.card = ⌈(1 - τ₀) * Real.sqrt M⌉₊) :
    let h : ℕ := ⌊η₀ * (M : ℝ)⌋₊
    ∑ d ∈ Icc (1 : ℤ) ((h : ℤ) - 1) with d ∉ diffSet S, (1 - (d : ℝ) / (h : ℝ)) ≤
      (1 / 5 : ℝ) * η₀ ^ 2 * (M : ℝ) := by
  obtain ⟨hτM, hτ2sM, _, h2M_lt⟩ := range_bounds hM
  obtain ⟨hk₀_ge, hk₀_lt⟩ := k₀_bounds hM
  have hMpos : (0 : ℝ) < (M : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (nat_ge_of_N0 hM))
  have hη_lt : η₀ < 1 / 4 := η₀_lt_quarter
  have hη_pos : 0 < η₀ := η₀_pos
  have hτ_lt : τ₀ < 1 / 1000000 := τ₀_lt
  set h₀ : ℕ := ⌊τ₀ * (M : ℝ)⌋₊
  set h : ℕ := ⌊η₀ * (M : ℝ)⌋₊
  set k₀ : ℕ := ⌈(1 - τ₀) * Real.sqrt M⌉₊
  have hτ_pos : 0 < τ₀ := τ₀_pos
  have hh₀_le : (h₀ : ℝ) ≤ τ₀ * (M : ℝ) := Nat.floor_le (by positivity)
  have hh₀_1 : 1 ≤ h₀ := Nat.le_floor (by exact_mod_cast (show (1 : ℝ) ≤ τ₀ * (M : ℝ) by linarith))
  have hh_le : (h : ℝ) ≤ η₀ * (M : ℝ) := Nat.floor_le (by positivity)
  have hh_gt : η₀ * (M : ℝ) - 1 < (h : ℝ) := by linarith [Nat.lt_floor_add_one (η₀ * (M : ℝ))]
  have hηM_big : (10 ^ 13 : ℝ) ≤ η₀ * (M : ℝ) := by rw [η₀_eq]; linarith
  have hh_ge2 : 2 ≤ h := Nat.le_floor (by exact_mod_cast (show (2 : ℝ) ≤ η₀ * (M : ℝ) by linarith))
  have hh_1 : 1 ≤ h := by omega
  have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
  have hh_lt_M4 : 4 * h < M := by
    have : 4 * (h : ℝ) < (M : ℝ) := by nlinarith
    exact_mod_cast this
  set I : Finset ℤ := Icc (2 - (h : ℤ)) (M : ℤ)
  let g : ℤ → ℝ := fun t ↦ ((Icc t (t + (h : ℤ) - 1) ∩ Icc (1 : ℤ) (M : ℤ)).card : ℝ) / (h : ℝ)
  let IL : Finset ℤ := Icc (2 - (h : ℤ)) 0
  let IM : Finset ℤ := Icc 1 ((M : ℤ) - (h : ℤ) + 1)
  let IR : Finset ℤ := Icc ((M : ℤ) - (h : ℤ) + 2) (M : ℤ)
  have hpart {fn : ℤ → ℝ} : ∑ t ∈ I, fn t =
      (∑ t ∈ IL, fn t) + (∑ t ∈ IM, fn t) + (∑ t ∈ IR, fn t) := by
    have hd1 : Disjoint IL IM := disjoint_iff_ne.mpr fun a ha b hb ↦ by
      simp only [IL, IM, mem_Icc] at ha hb; omega
    have hd2 : Disjoint (IL ∪ IM) IR := by
      rw [disjoint_union_left]
      exact ⟨disjoint_iff_ne.mpr fun a ha b hb ↦ by simp only [IL, IR, mem_Icc] at ha hb; omega,
        disjoint_iff_ne.mpr fun a ha b hb ↦ by simp only [IM, IR, mem_Icc] at ha hb; omega⟩
    have hun : I = (IL ∪ IM) ∪ IR := by
      ext t; simp only [I, IL, IM, IR, mem_union, mem_Icc]; omega
    rw [hun, sum_union hd2, sum_union hd1]
  have hgL {t : ℤ} (ht : t ∈ IL) :
      Icc t (t + (h : ℤ) - 1) ∩ Icc (1 : ℤ) (M : ℤ) = Icc 1 (t + (h : ℤ) - 1) ∧
      g t = ((t + (h : ℤ) - 1 : ℤ) : ℝ) / (h : ℝ) := by
    have htI := mem_Icc.mp ht
    have heq : Icc t (t + (h : ℤ) - 1) ∩ Icc (1 : ℤ) (M : ℤ) = Icc 1 (t + (h : ℤ) - 1) := by
      ext z; simp only [mem_inter, mem_Icc]; omega
    refine ⟨heq, ?_⟩
    simp only [g, heq, Int.card_Icc]
    have hnn : 0 ≤ t + (h : ℤ) - 1 := by omega
    have hc : ((t + (h : ℤ) - 1 + 1 - 1).toNat : ℤ) = t + (h : ℤ) - 1 := by omega
    congr 1; exact_mod_cast hc
  have hgM {t : ℤ} (ht : t ∈ IM) : g t = 1 := by
    have htI := mem_Icc.mp ht
    have heq : Icc t (t + (h : ℤ) - 1) ∩ Icc (1 : ℤ) (M : ℤ) = Icc t (t + (h : ℤ) - 1) := by
      ext z; simp only [mem_inter, mem_Icc]; omega
    simp only [g, heq, Int.card_Icc]
    have : (t + (h : ℤ) - 1 + 1 - t).toNat = h := by omega
    rw [this, div_self hh_pos.ne']
  have hgR {t : ℤ} (ht : t ∈ IR) :
      Icc t (t + (h : ℤ) - 1) ∩ Icc (1 : ℤ) (M : ℤ) = Icc t (M : ℤ) ∧
      g t = (((M : ℤ) - t + 1 : ℤ) : ℝ) / (h : ℝ) := by
    have htI := mem_Icc.mp ht
    have heq : Icc t (t + (h : ℤ) - 1) ∩ Icc (1 : ℤ) (M : ℤ) = Icc t (M : ℤ) := by
      ext z; simp only [mem_inter, mem_Icc]; omega
    refine ⟨heq, ?_⟩
    simp only [g, heq, Int.card_Icc]
    have hc : (((M : ℤ) + 1 - t).toNat : ℤ) = (M : ℤ) - t + 1 := by omega
    congr 1; exact_mod_cast hc
  let U : Finset ℤ := Icc (1 : ℤ) ((h : ℤ) - 1)
  have hbijL {fn : ℤ → ℝ} : ∑ t ∈ IL, fn (t + (h : ℤ) - 1) = ∑ u ∈ U, fn u :=
    sum_nbij' (fun t ↦ t + (h : ℤ) - 1) (fun u ↦ u - (h : ℤ) + 1)
      (fun t ht ↦ by simp only [IL, U, mem_Icc] at ht ⊢; omega)
      (fun u hu ↦ by simp only [IL, U, mem_Icc] at hu ⊢; omega)
      (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) (fun _ _ ↦ rfl)
  have hbijR {fn : ℤ → ℝ} : ∑ t ∈ IR, fn ((M : ℤ) - t + 1) = ∑ u ∈ U, fn u :=
    sum_nbij' (fun t ↦ (M : ℤ) - t + 1) (fun u ↦ (M : ℤ) - u + 1)
      (fun t ht ↦ by simp only [IR, U, mem_Icc] at ht ⊢; omega)
      (fun u hu ↦ by simp only [IR, U, mem_Icc] at hu ⊢; omega)
      (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) (fun _ _ ↦ rfl)
  -- Step 6.1: upper bound on ∑ g_t^2
  have hsum_g2 : ∑ t ∈ I, (g t) ^ 2 < (M : ℝ) * (1 - η₀ / 3) * (1 + 2 / (M : ℝ)) := by
    have heq : ∑ t ∈ I, (g t) ^ 2 = (M : ℝ) - (h : ℝ) / 3 + 1 / (3 * (h : ℝ)) := by
      rw [hpart]
      have hL : ∑ t ∈ IL, (g t) ^ 2 = (∑ u ∈ U, (u : ℝ) ^ 2) / (h : ℝ) ^ 2 := by
        rw [sum_congr rfl fun t ht ↦ by rw [(hgL ht).2, div_pow],
          hbijL (fn := fun u ↦ (u : ℝ) ^ 2 / (h : ℝ) ^ 2)]
        simp_rw [div_eq_mul_inv]; rw [← sum_mul]
      have hR : ∑ t ∈ IR, (g t) ^ 2 = (∑ u ∈ U, (u : ℝ) ^ 2) / (h : ℝ) ^ 2 := by
        rw [sum_congr rfl fun t ht ↦ by rw [(hgR ht).2, div_pow],
          hbijR (fn := fun u ↦ (u : ℝ) ^ 2 / (h : ℝ) ^ 2)]
        simp_rw [div_eq_mul_inv]; rw [← sum_mul]
      have hMid : ∑ t ∈ IM, (g t) ^ 2 = (M : ℝ) - (h : ℝ) + 1 := by
        rw [sum_congr rfl fun t ht ↦ by rw [hgM ht, one_pow], sum_const, nsmul_eq_mul, mul_one,
          Int.card_Icc]
        have : ((M : ℤ) - (h : ℤ) + 1 + 1 - 1).toNat = M - h + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
      have hU2 : ∑ u ∈ U, (u : ℝ) ^ 2 = ((h : ℝ) - 1) * (h : ℝ) * (2 * (h : ℝ) - 1) / 6 := by
        linarith [sum_Icc_sq h hh_1]
      rw [hL, hMid, hR, hU2]; field
    rw [heq]
    have hinv : 1 / (3 * (h : ℝ)) ≤ 1 / 6 :=
      one_div_le_one_div_of_le (by norm_num) (by
        have : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_ge2
        linarith)
    have hstep1 : (M : ℝ) - (h : ℝ) / 3 + 1 / (3 * (h : ℝ)) < (M : ℝ) * (1 - η₀ / 3) + 1 := by
      linarith
    have hstep2 : (M : ℝ) * (1 - η₀ / 3) + 1 < (M : ℝ) * (1 - η₀ / 3) * (1 + 2 / (M : ℝ)) := by
      have : (M : ℝ) * (1 - η₀ / 3) * (1 + 2 / (M : ℝ)) =
          (M : ℝ) * (1 - η₀ / 3) + 2 * (1 - η₀ / 3) := by field
      linarith
    exact hstep1.trans hstep2
  have hsum_g2_pos : 0 < ∑ t ∈ I, (g t) ^ 2 := by
    have h1 : (1 : ℤ) ∈ I := mem_Icc.mpr ⟨by omega, by omega⟩
    have hg1 : g 1 = 1 := hgM (mem_Icc.mpr ⟨le_rfl, by omega⟩)
    exact lt_of_lt_of_le (by rw [hg1]; norm_num)
      (single_le_sum (fun _ _ ↦ sq_nonneg _) h1)
  -- Step 6.2: lower bound on ∑ g_t s_t
  have hsum_gs : (h : ℝ) * (k₀ : ℝ) * (1 - (1 / 3 + 3 / 100) * η₀) ≤
      ∑ t ∈ I, g t * (winCount S h t : ℝ) := by
    have htot : ∑ t ∈ I, (winCount S h t : ℝ) = (h : ℝ) * (k₀ : ℝ) := by
      rw [sum_winCount hh_1 hS_sub, hS_card]
    have hrem : ∑ t ∈ I, (1 - g t) * (winCount S h t : ℝ) =
        ∑ u ∈ U, (((h : ℝ) - (u : ℝ)) / (h : ℝ)) *
          (((S ∩ Icc 1 u).card : ℝ) + ((S ∩ Icc ((M : ℤ) - u + 1) (M : ℤ)).card : ℝ)) := by
      rw [hpart]
      have hMid : ∑ t ∈ IM, (1 - g t) * (winCount S h t : ℝ) = 0 :=
        sum_eq_zero fun t ht ↦ by rw [hgM ht, sub_self, zero_mul]
      have hsI (t : ℤ) : S ∩ Icc t (t + (h : ℤ) - 1) =
          S ∩ (Icc t (t + (h : ℤ) - 1) ∩ Icc (1 : ℤ) (M : ℤ)) := by
        ext a; simp only [mem_inter]
        exact ⟨fun ⟨ha, ht'⟩ ↦ ⟨ha, ht', hS_sub ha⟩, fun ⟨ha, ht', _⟩ ↦ ⟨ha, ht'⟩⟩
      have hL : ∑ t ∈ IL, (1 - g t) * (winCount S h t : ℝ) =
          ∑ u ∈ U, (((h : ℝ) - (u : ℝ)) / (h : ℝ)) * ((S ∩ Icc 1 u).card : ℝ) := by
        have h1 : ∀ t ∈ IL, (1 - g t) * (winCount S h t : ℝ) =
            (((h : ℝ) - ((t + (h : ℤ) - 1 : ℤ) : ℝ)) / (h : ℝ)) *
              ((S ∩ Icc 1 (t + (h : ℤ) - 1)).card : ℝ) := by
          intro t ht
          obtain ⟨hset, hgt⟩ := hgL ht
          have hwc : winCount S h t = (S ∩ Icc 1 (t + (h : ℤ) - 1)).card := by
            simp only [winCount, hsI, hset]
          rw [hwc, hgt, one_sub_div hh_pos.ne']
        rw [sum_congr rfl h1]
        exact hbijL (fn := fun u ↦ (((h : ℝ) - (u : ℝ)) / (h : ℝ)) * ((S ∩ Icc 1 u).card : ℝ))
      have hR : ∑ t ∈ IR, (1 - g t) * (winCount S h t : ℝ) =
          ∑ u ∈ U, (((h : ℝ) - (u : ℝ)) / (h : ℝ)) *
            ((S ∩ Icc ((M : ℤ) - u + 1) (M : ℤ)).card : ℝ) := by
        have h1 : ∀ t ∈ IR, (1 - g t) * (winCount S h t : ℝ) =
            (((h : ℝ) - (((M : ℤ) - t + 1 : ℤ) : ℝ)) / (h : ℝ)) *
              ((S ∩ Icc ((M : ℤ) - ((M : ℤ) - t + 1) + 1) (M : ℤ)).card : ℝ) := by
          intro t ht
          obtain ⟨hset, hgt⟩ := hgR ht
          have hts : (M : ℤ) - ((M : ℤ) - t + 1) + 1 = t := by omega
          have hwc : winCount S h t = (S ∩ Icc t (M : ℤ)).card := by
            simp only [winCount, hsI, hset]
          rw [hts, hwc, hgt, one_sub_div hh_pos.ne']
        rw [sum_congr rfl h1]
        exact hbijR (fn := fun u ↦
          (((h : ℝ) - (u : ℝ)) / (h : ℝ)) * ((S ∩ Icc ((M : ℤ) - u + 1) (M : ℤ)).card : ℝ))
      rw [hL, hMid, add_zero, hR, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ ↦ (mul_add _ _ _).symm
    have hsub_u {u : ℤ} (hu : u ∈ U) :
        ((S ∩ Icc 1 u).card : ℝ) + ((S ∩ Icc ((M : ℤ) - u + 1) (M : ℤ)).card : ℝ) ≤
          2 * (((u : ℝ) + (h₀ : ℝ)) / (M : ℝ) * (k₀ : ℝ)) +
            (7 / 2 : ℝ) * Real.sqrt (τ₀ * ((h : ℝ) + (h₀ : ℝ))) := by
      have huI := mem_Icc.mp hu
      set r : ℕ := u.toNat
      have hr1 : 1 ≤ r := by omega
      have hru : (r : ℤ) = u := Int.toNat_of_nonneg (by omega)
      have hruR : (r : ℝ) = (u : ℝ) := by exact_mod_cast hru
      have hL1 := (sidon_interval_uniform hM hS_sub hS hS_card hr1 (x₀ := 1)
        le_rfl (by omega)).2
      have hR1 := (sidon_interval_uniform hM hS_sub hS hS_card hr1 (x₀ := (M : ℤ) - u + 1)
        (by omega) (by omega)).2
      have hi1 : (1 : ℤ) + (r : ℤ) - 1 = u := by omega
      have hi2 : (M : ℤ) - u + 1 + (r : ℤ) - 1 = (M : ℤ) := by omega
      rw [hi1] at hL1; rw [hi2] at hR1
      have hM_le : (M : ℝ) ≤ (M : ℝ) + (h₀ : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (h₀ : ℝ) := Nat.one_le_cast.mpr hh₀_1; linarith
      have hfrac : ((r : ℝ) + (h₀ : ℝ) - 1) / ((M : ℝ) + (h₀ : ℝ) - 1) ≤
          ((u : ℝ) + (h₀ : ℝ)) / (M : ℝ) := by
        rw [hruR]
        have h1 : ((u : ℝ) + (h₀ : ℝ) - 1) / ((M : ℝ) + (h₀ : ℝ) - 1) ≤
            ((u : ℝ) + (h₀ : ℝ)) / ((M : ℝ) + (h₀ : ℝ) - 1) :=
          div_le_div_of_nonneg_right (by linarith) (by linarith)
        have h2 : ((u : ℝ) + (h₀ : ℝ)) / ((M : ℝ) + (h₀ : ℝ) - 1) ≤
            ((u : ℝ) + (h₀ : ℝ)) / (M : ℝ) :=
          div_le_div_of_nonneg_left (by
            have : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast huI.1
            positivity) hMpos hM_le
        exact h1.trans h2
      have hsr : Real.sqrt (τ₀ * ((r : ℝ) + (h₀ : ℝ) - 1)) ≤
          Real.sqrt (τ₀ * ((h : ℝ) + (h₀ : ℝ))) := by
        refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ τ₀_pos.le)
        have : (u : ℝ) ≤ (h : ℝ) - 1 := by exact_mod_cast huI.2
        linarith
      linarith [mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg k₀)]
    have hrem_le : ∑ t ∈ I, (1 - g t) * (winCount S h t : ℝ) ≤
        (1 / 3 + 3 / 100) * η₀ * (h : ℝ) * (k₀ : ℝ) := by
      rw [hrem]
      have hstep : ∑ u ∈ U, (((h : ℝ) - (u : ℝ)) / (h : ℝ)) *
            (((S ∩ Icc 1 u).card : ℝ) + ((S ∩ Icc ((M : ℤ) - u + 1) (M : ℤ)).card : ℝ)) ≤
          (2 * (k₀ : ℝ) / ((h : ℝ) * (M : ℝ))) * (∑ u ∈ U, ((h : ℝ) - u) * (u : ℝ)) +
          ((2 * (h₀ : ℝ) * (k₀ : ℝ) / ((h : ℝ) * (M : ℝ)) +
            (7 / (2 * (h : ℝ))) * Real.sqrt (τ₀ * ((h : ℝ) + (h₀ : ℝ)))) *
            ∑ u ∈ U, ((h : ℝ) - u)) := by
        calc
          _ ≤ ∑ u ∈ U, (((h : ℝ) - (u : ℝ)) / (h : ℝ)) *
              (2 * (((u : ℝ) + (h₀ : ℝ)) / (M : ℝ) * (k₀ : ℝ)) +
                (7 / 2 : ℝ) * Real.sqrt (τ₀ * ((h : ℝ) + (h₀ : ℝ)))) := by
            refine sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left (hsub_u hu) ?_
            have : (u : ℝ) ≤ (h : ℝ) - 1 := by exact_mod_cast (mem_Icc.mp hu).2
            exact div_nonneg (by linarith) hh_pos.le
          _ = _ := by
            rw [mul_sum, mul_sum, ← sum_add_distrib]
            refine sum_congr rfl fun u _ ↦ ?_; field
      have hs1 : ∑ u ∈ U, ((h : ℝ) - u) * (u : ℝ) ≤ (h : ℝ) ^ 3 / 6 := by
        have := sum_Icc_h_sub_mul h hh_1; nlinarith [hh_pos]
      have hs2 : ∑ u ∈ U, ((h : ℝ) - u) ≤ (h : ℝ) ^ 2 / 2 := by
        have := two_mul_sum_w_sub h hh_1; nlinarith [hh_pos]
      have ht1 : (2 * (k₀ : ℝ) / ((h : ℝ) * (M : ℝ))) * (∑ u ∈ U, ((h : ℝ) - u) * (u : ℝ)) ≤
          (1 / 3 : ℝ) * η₀ * (h : ℝ) * (k₀ : ℝ) := by
        calc
          _ ≤ (2 * (k₀ : ℝ) / ((h : ℝ) * (M : ℝ))) * ((h : ℝ) ^ 3 / 6) :=
            mul_le_mul_of_nonneg_left hs1 (by positivity)
          _ = (h : ℝ) / (3 * (M : ℝ)) * ((h : ℝ) * (k₀ : ℝ)) := by field
          _ ≤ (η₀ / 3) * ((h : ℝ) * (k₀ : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_iff₀ (by positivity)]; linarith
          _ = (1 / 3 : ℝ) * η₀ * (h : ℝ) * (k₀ : ℝ) := by ring
      have ht2 : (2 * (h₀ : ℝ) * (k₀ : ℝ) / ((h : ℝ) * (M : ℝ))) * (∑ u ∈ U, ((h : ℝ) - u)) ≤
          (1 / 3600 : ℝ) * η₀ * (h : ℝ) * (k₀ : ℝ) := by
        calc
          _ ≤ (2 * (h₀ : ℝ) * (k₀ : ℝ) / ((h : ℝ) * (M : ℝ))) * ((h : ℝ) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hs2 (by positivity)
          _ = ((h₀ : ℝ) / (M : ℝ)) * ((h : ℝ) * (k₀ : ℝ)) := by field
          _ ≤ (η₀ / 3600) * ((h : ℝ) * (k₀ : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_iff₀ hMpos, η₀_eq]; linarith
          _ = (1 / 3600 : ℝ) * η₀ * (h : ℝ) * (k₀ : ℝ) := by ring
      have hsr_bound : Real.sqrt (τ₀ * ((h : ℝ) + (h₀ : ℝ))) ≤
          (3601 / (3600 * 60) : ℝ) * (1000000 / 999999 : ℝ) * η₀ * (k₀ : ℝ) := by
        have h1 : Real.sqrt (τ₀ * ((h : ℝ) + (h₀ : ℝ))) ≤
            (3601 / (3600 * 60) : ℝ) * η₀ * Real.sqrt M := by
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          calc
            τ₀ * ((h : ℝ) + (h₀ : ℝ)) ≤ τ₀ * ((η₀ + τ₀) * (M : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) τ₀_pos.le
            _ = (3601 / 3600 : ℝ) * ((1 / 60 : ℝ) ^ 2 * η₀ ^ 2 * (M : ℝ)) := by
              rw [η₀_eq]; ring
            _ ≤ (3601 / 3600 : ℝ) ^ 2 * ((1 / 60 : ℝ) ^ 2 * η₀ ^ 2 * (M : ℝ)) :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            _ = ((3601 / (3600 * 60) : ℝ) * η₀ * Real.sqrt M) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hMpos.le]; ring
        have h2 : Real.sqrt M ≤ (1000000 / 999999 : ℝ) * (k₀ : ℝ) := by
          have h9 : (999999 / 1000000 : ℝ) * Real.sqrt M ≤ (k₀ : ℝ) :=
            le_trans (mul_le_mul_of_nonneg_right (by linarith only [hτ_lt]) (Real.sqrt_nonneg M))
              hk₀_ge
          linarith only [h9]
        calc
          Real.sqrt (τ₀ * ((h : ℝ) + (h₀ : ℝ)))
            ≤ (3601 / (3600 * 60) : ℝ) * η₀ * ((1000000 / 999999 : ℝ) * (k₀ : ℝ)) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
          _ = _ := by ring
      have ht3 : ((7 / (2 * (h : ℝ))) * Real.sqrt (τ₀ * ((h : ℝ) + (h₀ : ℝ)))) *
            (∑ u ∈ U, ((h : ℝ) - u)) ≤
          ((7 / 4 : ℝ) * (3601 / (3600 * 60)) * (1000000 / 999999)) * η₀ * (h : ℝ) * (k₀ : ℝ) := by
        calc
          _ ≤ ((7 / (2 * (h : ℝ))) * Real.sqrt (τ₀ * ((h : ℝ) + (h₀ : ℝ)))) * ((h : ℝ) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hs2 (by positivity)
          _ = (7 / 4 : ℝ) * (h : ℝ) * Real.sqrt (τ₀ * ((h : ℝ) + (h₀ : ℝ))) := by field
          _ ≤ (7 / 4 : ℝ) * (h : ℝ) *
              ((3601 / (3600 * 60) : ℝ) * (1000000 / 999999 : ℝ) * η₀ * (k₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left hsr_bound (by positivity)
          _ = _ := by ring
      have hnum : (1 / 3600 : ℝ) + (7 / 4) * (3601 / (3600 * 60)) * (1000000 / 999999) ≤
          3 / 100 := by norm_num
      have hprod_nn : 0 ≤ η₀ * (h : ℝ) * (k₀ : ℝ) := by positivity
      have hnum_m := mul_le_mul_of_nonneg_right hnum hprod_nn
      linarith only [hstep, ht1, ht2, ht3, hnum_m]
    have hsplit_gs : ∑ t ∈ I, g t * (winCount S h t : ℝ) =
        (∑ t ∈ I, (winCount S h t : ℝ)) - ∑ t ∈ I, (1 - g t) * (winCount S h t : ℝ) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit_gs, htot]
    linarith
  -- Step 6.3: Cauchy–Schwarz and substitution into Lemma 3(2)
  have hsum_s2 : (h : ℝ) ^ 2 * (1 - (395 / 1000 : ℝ) * η₀) ≤
      ∑ t ∈ I, (winCount S h t : ℝ) ^ 2 := by
    have hcs := sum_mul_sq_le_sq_mul_sq I g (fun t ↦ (winCount S h t : ℝ))
    have hgs_pos : 0 ≤ (h : ℝ) * (k₀ : ℝ) * (1 - (1 / 3 + 3 / 100) * η₀) := by
      have : 0 ≤ (h : ℝ) * (k₀ : ℝ) := by positivity
      have : 0 < 1 - (1 / 3 + 3 / 100) * η₀ := by linarith
      positivity
    have hsq_ge : ((h : ℝ) * (k₀ : ℝ) * (1 - (1 / 3 + 3 / 100) * η₀)) ^ 2 ≤
        ((M : ℝ) * (1 - η₀ / 3) * (1 + 2 / (M : ℝ))) * ∑ t ∈ I, (winCount S h t : ℝ) ^ 2 := by
      calc
        _ ≤ (∑ t ∈ I, g t * (winCount S h t : ℝ)) ^ 2 := pow_le_pow_left₀ hgs_pos hsum_gs 2
        _ ≤ (∑ t ∈ I, (g t) ^ 2) * ∑ t ∈ I, (winCount S h t : ℝ) ^ 2 := hcs
        _ ≤ _ := mul_le_mul_of_nonneg_right hsum_g2.le (sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hpoly : (1 - η₀ / 3) * (1 - (1 / 3 + 6 / 100) * η₀) ≤
        (1 - (1 / 3 + 3 / 100) * η₀) ^ 2 := by
      have : (1 - (1 / 3 + 3 / 100) * η₀) ^ 2 -
          (1 - η₀ / 3) * (1 - (1 / 3 + 6 / 100) * η₀) = (3 / 100 : ℝ) ^ 2 * η₀ ^ 2 := by ring
      linarith only [this, sq_nonneg η₀]
    have hk2 : (1 - (2 / 3600 : ℝ) * η₀) * (M : ℝ) ≤ (k₀ : ℝ) ^ 2 := by
      calc
        (1 - (2 / 3600 : ℝ) * η₀) * (M : ℝ) = (1 - 2 * τ₀) * (M : ℝ) := by rw [η₀_eq]; ring
        _ ≤ (1 - τ₀) ^ 2 * (M : ℝ) :=
          mul_le_mul_of_nonneg_right (by
            have : (1 - τ₀) ^ 2 - (1 - 2 * τ₀) = τ₀ ^ 2 := by ring
            linarith only [this, sq_nonneg τ₀]) hMpos.le
        _ = ((1 - τ₀) * Real.sqrt M) ^ 2 := by rw [mul_pow, Real.sq_sqrt hMpos.le]
        _ ≤ (k₀ : ℝ) ^ 2 := pow_le_pow_left₀
          (mul_nonneg (by linarith only [hτ_lt]) (Real.sqrt_nonneg M)) hk₀_ge 2
    have hinvM : (1 + 2 / (M : ℝ)) * (1 - 2 / (M : ℝ)) ≤ 1 := by
      have : 1 - (1 + 2 / (M : ℝ)) * (1 - 2 / (M : ℝ)) = (2 / (M : ℝ)) ^ 2 := by ring
      linarith only [this, sq_nonneg (2 / (M : ℝ))]
    have h3prod : 1 - (395 / 1000 : ℝ) * η₀ ≤
        (1 - (2 / 3600 : ℝ) * η₀) * (1 - (1 / 3 + 6 / 100) * η₀) * (1 - 2 / (M : ℝ)) := by
      set a : ℝ := (2 / 3600 : ℝ) * η₀
      set b : ℝ := (1 / 3 + 6 / 100 : ℝ) * η₀
      set cm : ℝ := 2 / (M : ℝ)
      have h1 : 1 - a - b - cm ≤ (1 - a) * (1 - b) * (1 - cm) := by
        have : 0 ≤ a * b * (1 - cm) := mul_nonneg (mul_nonneg (by positivity) (by positivity))
          (by linarith)
        have : 0 ≤ (a + b) * cm := by positivity
        linarith
      simp only [a, b] at h1 ⊢
      linarith only [h1, h2M_lt, hη_pos]
    have hden_pos : 0 < (M : ℝ) * (1 - η₀ / 3) * (1 + 2 / (M : ℝ)) := by
      have : 0 < 1 - η₀ / 3 := by linarith
      positivity
    refine le_of_mul_le_mul_left ?_ hden_pos
    calc
      ((M : ℝ) * (1 - η₀ / 3) * (1 + 2 / (M : ℝ))) *
          ((h : ℝ) ^ 2 * (1 - (395 / 1000 : ℝ) * η₀))
        ≤ ((M : ℝ) * (1 - η₀ / 3) * (1 + 2 / (M : ℝ))) * ((h : ℝ) ^ 2 *
            ((1 - (2 / 3600 : ℝ) * η₀) * (1 - (1 / 3 + 6 / 100) * η₀) * (1 - 2 / (M : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3prod (sq_nonneg _)) hden_pos.le
      _ = (h : ℝ) ^ 2 * ((1 - (2 / 3600 : ℝ) * η₀) * (M : ℝ)) *
            ((1 - η₀ / 3) * (1 - (1 / 3 + 6 / 100) * η₀)) *
            ((1 + 2 / (M : ℝ)) * (1 - 2 / (M : ℝ))) := by ring
      _ ≤ (h : ℝ) ^ 2 * (k₀ : ℝ) ^ 2 * ((1 - (1 / 3 + 3 / 100) * η₀) ^ 2) * 1 := by
          have ha : 0 ≤ (1 - η₀ / 3) * (1 - (1 / 3 + 6 / 100) * η₀) :=
            mul_nonneg (by linarith) (by linarith)
          have hb : 0 ≤ (1 + 2 / (M : ℝ)) * (1 - 2 / (M : ℝ)) :=
            mul_nonneg (by positivity) (by linarith)
          have hstepA : (h : ℝ) ^ 2 * ((1 - (2 / 3600 : ℝ) * η₀) * (M : ℝ)) ≤
              (h : ℝ) ^ 2 * (k₀ : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hk2 (sq_nonneg _)
          have hstepB := mul_le_mul hstepA hpoly ha (by positivity)
          exact mul_le_mul hstepB hinvM hb (by positivity)
      _ = ((h : ℝ) * (k₀ : ℝ) * (1 - (1 / 3 + 3 / 100) * η₀)) ^ 2 := by ring
      _ ≤ ((M : ℝ) * (1 - η₀ / 3) * (1 + 2 / (M : ℝ))) *
          ∑ t ∈ I, (winCount S h t : ℝ) ^ 2 := hsq_ge
  have hid := sum_winCount_sq (w := h) hh_1 hS_sub hS
  rw [hS_card] at hid
  have hsum_w : 2 * (h : ℝ) * ∑ d ∈ U with d ∉ diffSet S, (1 - (d : ℝ) / (h : ℝ)) =
      2 * ∑ d ∈ U with d ∉ diffSet S, ((h : ℝ) - d) := by
    rw [mul_assoc, mul_sum]; congr 1
    refine sum_congr rfl fun d _ ↦ ?_; field
  have hk₀_tiny : (k₀ : ℝ) / 2 ≤ (1 / 1000 : ℝ) * η₀ ^ 2 * (M : ℝ) := by
    have h1 : (500 : ℝ) ≤ η₀ ^ 2 * Real.sqrt M := by
      rw [η₀_eq]; linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg M)
    rw [mul_assoc, Real.mul_self_sqrt hMpos.le] at h2
    linarith
  have hbound1 : ∑ d ∈ U with d ∉ diffSet S, (1 - (d : ℝ) / (h : ℝ)) ≤
      (395 / 2000 : ℝ) * η₀ * (h : ℝ) + (k₀ : ℝ) / 2 := by
    have h2h : 2 * (h : ℝ) * ∑ d ∈ U with d ∉ diffSet S, (1 - (d : ℝ) / (h : ℝ)) ≤
        2 * (h : ℝ) * ((395 / 2000 : ℝ) * η₀ * (h : ℝ) + (k₀ : ℝ) / 2) := by
      have hexp1 : 2 * (h : ℝ) * ((395 / 2000 : ℝ) * η₀ * (h : ℝ) + (k₀ : ℝ) / 2) =
          (h : ℝ) * (k₀ : ℝ) + (h : ℝ) ^ 2 - (h : ℝ) ^ 2 * (1 - (395 / 1000 : ℝ) * η₀) := by ring
      have hh2 : (h : ℝ) * ((h : ℝ) - 1) ≤ (h : ℝ) ^ 2 := by
        have : (h : ℝ) ^ 2 - (h : ℝ) * ((h : ℝ) - 1) = (h : ℝ) := by ring
        linarith only [this, hh_pos]
      linarith only [hid, hsum_s2, hsum_w, hexp1, hh2]
    exact le_of_mul_le_mul_left h2h (by positivity)
  calc
    ∑ d ∈ U with d ∉ diffSet S, (1 - (d : ℝ) / (h : ℝ))
      ≤ (395 / 2000 : ℝ) * η₀ * (η₀ * (M : ℝ)) + (1 / 1000 : ℝ) * η₀ ^ 2 * (M : ℝ) :=
        hbound1.trans (add_le_add (mul_le_mul_of_nonneg_left hh_le (by positivity)) hk₀_tiny)
    _ = (397 / 2000 : ℝ) * η₀ ^ 2 * (M : ℝ) := by ring
    _ ≤ (1 / 5 : ℝ) * η₀ ^ 2 * (M : ℝ) := by
        have : 0 ≤ η₀ ^ 2 * (M : ℝ) := by positivity
        linarith

private def repCount (S : Finset ℤ) (x : ℤ) : ℕ :=
  (((S ×ˢ S) ×ˢ S).filter fun t ↦ t.1.1 + t.1.2 - t.2 = x).card

private noncomputable def badSet (M : ℕ) (S : Finset ℤ) : Finset ℤ :=
  (Icc (1 : ℤ) (M : ℤ) \ S).filter fun x ↦ (repCount S x : ℝ) < ε₀ * Real.sqrt M

private lemma badSet_left_card_le {M : ℕ} (hM : BigM M) {S : Finset ℤ}
    (hS_sub : S ⊆ Icc (1 : ℤ) (M : ℤ)) (hS : IsSidonInt S)
    (hS_card : S.card = ⌈(1 - τ₀) * Real.sqrt M⌉₊) :
    ((badSet M S ∩ Icc (1 : ℤ) (((M : ℤ) + 1) / 2)).card : ℝ) ≤
      (525 / 29 : ℝ) * η₀ * Real.sqrt M := by
  set BL : Finset ℤ := badSet M S ∩ Icc (1 : ℤ) (((M : ℤ) + 1) / 2)
  set bL : ℝ := (BL.card : ℝ)
  have hη_pos : 0 < η₀ := η₀_pos
  have hMge : 1024 ≤ M := nat_ge_of_N0 hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hsM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hMpos
  by_cases hb0 : BL.card = 0
  · simp only [bL, hb0, Nat.cast_zero]; positivity
  have hbL_pos : 0 < bL := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb0)
  obtain ⟨hτM, _, _, _⟩ := range_bounds hM
  obtain ⟨hk₀_ge, hk₀_lt⟩ := k₀_bounds hM
  have hτ_lt : τ₀ < 1 / 1000000 := τ₀_lt
  have hη_lt : η₀ < 1 / 4 := η₀_lt_quarter
  set h₀ : ℕ := ⌊τ₀ * (M : ℝ)⌋₊
  set h : ℕ := ⌊η₀ * (M : ℝ)⌋₊
  set k₀ : ℕ := ⌈(1 - τ₀) * Real.sqrt M⌉₊
  have hτ_pos : 0 < τ₀ := τ₀_pos
  have hh₀_le : (h₀ : ℝ) ≤ τ₀ * (M : ℝ) := Nat.floor_le (by positivity)
  have hh₀_1 : 1 ≤ h₀ := Nat.le_floor (by exact_mod_cast (show (1 : ℝ) ≤ τ₀ * (M : ℝ) by linarith))
  have hh_le : (h : ℝ) ≤ η₀ * (M : ℝ) := Nat.floor_le (by positivity)
  have hh_gt : η₀ * (M : ℝ) - 1 < (h : ℝ) := by linarith [Nat.lt_floor_add_one (η₀ * (M : ℝ))]
  have hηM_big : (10 ^ 13 : ℝ) ≤ η₀ * (M : ℝ) := by rw [η₀_eq]; linarith
  have hh_ge2 : 2 ≤ h := Nat.le_floor (by exact_mod_cast (show (2 : ℝ) ≤ η₀ * (M : ℝ) by linarith))
  have hh_1 : 1 ≤ h := by omega
  have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
  have hh_lt_M4 : 4 * h < M := by
    have : 4 * (h : ℝ) < (M : ℝ) := by nlinarith
    exact_mod_cast this
  let U : Finset ℤ := Icc (1 : ℤ) ((h : ℤ) - 1)
  let wt : ℤ → ℝ := fun d ↦ 1 - (d : ℝ) / (h : ℝ)
  let f : ℤ → ℝ := fun d ↦ (((BL ×ˢ S).filter fun p ↦ p.2 - p.1 = d).card : ℝ)
  have hwt_bounds {d : ℤ} (hd : d ∈ U) : 0 < wt d ∧ wt d < 1 := by
    have hdI := mem_Icc.mp hd
    have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdI.1
    have h2 : (d : ℝ) ≤ (h : ℝ) - 1 := by exact_mod_cast hdI.2
    refine ⟨?_, ?_⟩
    · simp only [wt]; rw [sub_pos, div_lt_one hh_pos]; linarith
    · simp only [wt]; linarith [div_pos (show (0 : ℝ) < (d : ℝ) by linarith) hh_pos]
  -- Step 7.1: lower bound on ∑_{d ∈ U} wt(d) f(d)
  have hstep1 : (465 / 1000 : ℝ) * η₀ * bL * Real.sqrt M ≤ ∑ d ∈ U, wt d * f d := by
    have hid : ∑ d ∈ U, wt d * f d =
        ∑ x ∈ BL, (1 / (h : ℝ)) * ∑ r ∈ U, ((S ∩ Icc (x + 1) (x + r)).card : ℝ) := by
      have hlhs : ∑ d ∈ U, wt d * f d =
          ∑ x ∈ BL, ∑ a ∈ S, if a - x ∈ U then wt (a - x) else 0 := by
        have hfd (d : ℤ) : wt d * f d =
            ∑ p ∈ BL ×ˢ S, if p.2 - p.1 = d then wt d else 0 := by
          simp [f, ← sum_filter, mul_comm]
        simp_rw [hfd]
        rw [sum_comm, sum_product]
        refine sum_congr rfl fun x _ ↦ sum_congr rfl fun a _ ↦ ?_
        by_cases hax : a - x ∈ U
        · rw [sum_eq_single (a - x) (fun d _ hd ↦ if_neg (Ne.symm hd))
            (fun h ↦ (h hax).elim), if_pos rfl, if_pos hax]
        · rw [if_neg hax]; exact sum_eq_zero fun d hd ↦ if_neg fun he ↦ hax (by rwa [he])
      rw [hlhs]
      refine sum_congr rfl fun x _ ↦ ?_
      have hrhs : (1 / (h : ℝ)) * ∑ r ∈ U, ((S ∩ Icc (x + 1) (x + r)).card : ℝ) =
          ∑ a ∈ S, (1 / (h : ℝ)) * ∑ r ∈ U, (if a ∈ Icc (x + 1) (x + r) then (1 : ℝ) else 0) := by
        have hc (r : ℤ) : ((S ∩ Icc (x + 1) (x + r)).card : ℝ) =
            ∑ a ∈ S, if a ∈ Icc (x + 1) (x + r) then (1 : ℝ) else 0 := by
          rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, mul_one]
        simp_rw [hc]; rw [sum_comm, mul_sum]
      rw [hrhs]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      by_cases hax : a - x ∈ U
      · rw [if_pos hax]
        have haxI := mem_Icc.mp hax
        have hflt : {r ∈ U | a ∈ Icc (x + 1) (x + r)} = Icc (a - x) ((h : ℤ) - 1) := by
          ext r; simp only [U, mem_filter, mem_Icc]; omega
        rw [hflt, Int.card_Icc]
        have hc : (((h : ℤ) - 1 + 1 - (a - x)).toNat : ℤ) = (h : ℤ) - (a - x) := by omega
        have hcR : (((h : ℤ) - 1 + 1 - (a - x)).toNat : ℝ) = (h : ℝ) - ((a - x : ℤ) : ℝ) := by
          exact_mod_cast hc
        rw [hcR]; simp only [wt]; push_cast; field
      · rw [if_neg hax]
        have hempty : {r ∈ U | a ∈ Icc (x + 1) (x + r)} = ∅ := by
          ext r; simp only [U, mem_filter, mem_Icc, notMem_empty, iff_false]
          intro ⟨hrI, haI⟩; exact hax (mem_Icc.mpr ⟨by omega, by omega⟩)
        rw [hempty, card_empty, Nat.cast_zero, mul_zero]
    rw [hid]
    have hper_x {x : ℤ} (hx : x ∈ BL) :
        (465 / 1000 : ℝ) * η₀ * Real.sqrt M ≤
          (1 / (h : ℝ)) * ∑ r ∈ U, ((S ∩ Icc (x + 1) (x + r)).card : ℝ) := by
      have hxI := mem_Icc.mp (mem_inter.mp hx).2
      have hterm {r : ℤ} (hr : r ∈ U) :
          ((r : ℝ) - (h₀ : ℝ) + 1) / ((M : ℝ) + (h₀ : ℝ) - 1) * (k₀ : ℝ) -
              (7 / 4 : ℝ) * Real.sqrt (τ₀ * η₀ * (M : ℝ)) ≤
            ((S ∩ Icc (x + 1) (x + r)).card : ℝ) := by
        have hrI := mem_Icc.mp hr
        set rn : ℕ := r.toNat
        have hrn1 : 1 ≤ rn := by omega
        have hrnZ : (rn : ℤ) = r := Int.toNat_of_nonneg (by omega)
        have hrnR : (rn : ℝ) = (r : ℝ) := by exact_mod_cast hrnZ
        have hlow := (sidon_interval_uniform hM hS_sub hS hS_card hrn1 (x₀ := x + 1)
          (by omega) (by omega)).1
        have hend : x + 1 + (rn : ℤ) - 1 = x + r := by omega
        rw [hend, hrnR] at hlow
        have hsr : Real.sqrt (τ₀ * (r : ℝ)) ≤ Real.sqrt (τ₀ * η₀ * (M : ℝ)) := by
          refine Real.sqrt_le_sqrt ?_
          have : (r : ℝ) ≤ (h : ℝ) := by
            have : (r : ℝ) ≤ (h : ℝ) - 1 := by exact_mod_cast hrI.2
            linarith
          have : (r : ℝ) ≤ η₀ * (M : ℝ) := this.trans hh_le
          have := mul_le_mul_of_nonneg_left this τ₀_pos.le
          linarith
        linarith
      have hUcard : (U.card : ℝ) = (h : ℝ) - 1 := by
        rw [Int.card_Icc]
        have : ((h : ℤ) - 1 + 1 - 1).toNat = h - 1 := by omega
        rw [this, Nat.cast_sub hh_1, Nat.cast_one]
      have hsum_r : (1 / (h : ℝ)) * ∑ r ∈ U, ((r : ℝ) - (h₀ : ℝ) + 1) ≥
          (1 / 2 - 1 / 3600 - 1 / 10 ^ 10 : ℝ) * η₀ * (M : ℝ) := by
        have hlin : 2 * ∑ r ∈ U, (r : ℝ) = (h : ℝ) * ((h : ℝ) - 1) := by
          have h1 := two_mul_sum_w_sub h hh_1
          rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hUcard] at h1; linarith
        have heval : (1 / (h : ℝ)) * ∑ r ∈ U, ((r : ℝ) - (h₀ : ℝ) + 1) =
            ((h : ℝ) - 1) / 2 - (((h : ℝ) - 1) / (h : ℝ)) * ((h₀ : ℝ) - 1) := by
          rw [show (∑ r ∈ U, ((r : ℝ) - (h₀ : ℝ) + 1)) =
            (∑ r ∈ U, (r : ℝ)) - ∑ _r ∈ U, ((h₀ : ℝ) - 1) by
              rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring,
            sum_const, nsmul_eq_mul, hUcard,
            show ∑ r ∈ U, (r : ℝ) = (h : ℝ) * ((h : ℝ) - 1) / 2 by linarith]
          field
        have hsub_le : (((h : ℝ) - 1) / (h : ℝ)) * ((h₀ : ℝ) - 1) ≤ (h₀ : ℝ) := by
          have h01 : ((h : ℝ) - 1) / (h : ℝ) ≤ 1 := (div_le_one hh_pos).mpr (by linarith)
          have hh₀_nn : 0 ≤ (h₀ : ℝ) - 1 := by
            have : (1 : ℝ) ≤ (h₀ : ℝ) := Nat.one_le_cast.mpr hh₀_1; linarith
          calc
            (((h : ℝ) - 1) / (h : ℝ)) * ((h₀ : ℝ) - 1) ≤ 1 * ((h₀ : ℝ) - 1) :=
              mul_le_mul_of_nonneg_right h01 hh₀_nn
            _ ≤ (h₀ : ℝ) := by linarith
        rw [heval]
        have hh₀_η : (h₀ : ℝ) ≤ (1 / 3600 : ℝ) * η₀ * (M : ℝ) := by rw [η₀_eq]; linarith
        linarith
      have hkD : (1 - 2 / 1000000 : ℝ) / Real.sqrt M ≤
          (k₀ : ℝ) / ((M : ℝ) + (h₀ : ℝ) - 1) := by
        have hh₀_ge1 : (1 : ℝ) ≤ (h₀ : ℝ) := Nat.one_le_cast.mpr hh₀_1
        have hDpos : 0 < (M : ℝ) + (h₀ : ℝ) - 1 := by linarith only [hMpos, hh₀_ge1]
        have hDle : (M : ℝ) + (h₀ : ℝ) - 1 ≤ (1 + τ₀) * (M : ℝ) := by linarith only [hh₀_le]
        rw [div_le_div_iff₀ hsM_pos hDpos]
        calc
          (1 - 2 / 1000000 : ℝ) * ((M : ℝ) + (h₀ : ℝ) - 1)
            ≤ (1 - 2 * τ₀) * ((1 + τ₀) * (M : ℝ)) :=
              mul_le_mul (by linarith) hDle hDpos.le (by linarith)
          _ ≤ (1 - τ₀) * (M : ℝ) := by
              have : 0 ≤ τ₀ ^ 2 * (M : ℝ) := by positivity
              nlinarith
          _ = ((1 - τ₀) * Real.sqrt M) * Real.sqrt M := by
              rw [mul_assoc, Real.mul_self_sqrt hMpos.le]
          _ ≤ (k₀ : ℝ) * Real.sqrt M := mul_le_mul_of_nonneg_right hk₀_ge hsM_pos.le
      have hsr_eq : (7 / 4 : ℝ) * Real.sqrt (τ₀ * η₀ * (M : ℝ)) =
          (7 / 240 : ℝ) * η₀ * Real.sqrt M := by
        have hsq : τ₀ * η₀ * (M : ℝ) = ((1 / 60 : ℝ) * η₀ * Real.sqrt M) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hMpos.le, η₀_eq]; ring
        rw [hsq, Real.sqrt_sq (by positivity)]; ring
      have havg : (1 / (h : ℝ)) * ∑ r ∈ U,
            (((r : ℝ) - (h₀ : ℝ) + 1) / ((M : ℝ) + (h₀ : ℝ) - 1) * (k₀ : ℝ) -
              (7 / 4 : ℝ) * Real.sqrt (τ₀ * η₀ * (M : ℝ))) ≥
          ((1 / 2 - 1 / 3600 - 1 / 10 ^ 10 : ℝ) * (1 - 2 / 1000000) - 7 / 240) *
            η₀ * Real.sqrt M := by
        have hrew : (1 / (h : ℝ)) * ∑ r ∈ U,
              (((r : ℝ) - (h₀ : ℝ) + 1) / ((M : ℝ) + (h₀ : ℝ) - 1) * (k₀ : ℝ) -
                (7 / 4 : ℝ) * Real.sqrt (τ₀ * η₀ * (M : ℝ))) =
            ((1 / (h : ℝ)) * ∑ r ∈ U, ((r : ℝ) - (h₀ : ℝ) + 1)) *
              ((k₀ : ℝ) / ((M : ℝ) + (h₀ : ℝ) - 1)) -
            (((h : ℝ) - 1) / (h : ℝ)) * ((7 / 240 : ℝ) * η₀ * Real.sqrt M) := by
          rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hUcard, hsr_eq]
          have : ∑ r ∈ U, ((r : ℝ) - (h₀ : ℝ) + 1) / ((M : ℝ) + (h₀ : ℝ) - 1) * (k₀ : ℝ) =
              (∑ r ∈ U, ((r : ℝ) - (h₀ : ℝ) + 1)) * ((k₀ : ℝ) / ((M : ℝ) + (h₀ : ℝ) - 1)) := by
            rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring
          rw [this]; ring
        rw [hrew]
        have hprod : ((1 / 2 - 1 / 3600 - 1 / 10 ^ 10 : ℝ) * η₀ * (M : ℝ)) *
              ((1 - 2 / 1000000 : ℝ) / Real.sqrt M) ≤
            ((1 / (h : ℝ)) * ∑ r ∈ U, ((r : ℝ) - (h₀ : ℝ) + 1)) *
              ((k₀ : ℝ) / ((M : ℝ) + (h₀ : ℝ) - 1)) :=
          mul_le_mul hsum_r hkD (by positivity)
            (le_trans (by positivity) hsum_r)
        have hsimp : ((1 / 2 - 1 / 3600 - 1 / 10 ^ 10 : ℝ) * η₀ * (M : ℝ)) *
            ((1 - 2 / 1000000 : ℝ) / Real.sqrt M) =
            (1 / 2 - 1 / 3600 - 1 / 10 ^ 10 : ℝ) * (1 - 2 / 1000000) * η₀ * Real.sqrt M := by
          have : (M : ℝ) / Real.sqrt M = Real.sqrt M := by
            rw [div_eq_iff hsM_pos.ne', Real.mul_self_sqrt hMpos.le]
          calc
            _ = (1 / 2 - 1 / 3600 - 1 / 10 ^ 10 : ℝ) * (1 - 2 / 1000000) * η₀ *
                ((M : ℝ) / Real.sqrt M) := by ring
            _ = _ := by rw [this]
        have hsub2 : (((h : ℝ) - 1) / (h : ℝ)) * ((7 / 240 : ℝ) * η₀ * Real.sqrt M) ≤
            (7 / 240 : ℝ) * η₀ * Real.sqrt M :=
          mul_le_of_le_one_left (by positivity)
            ((div_le_one hh_pos).mpr (sub_le_self _ zero_le_one))
        linarith only [hprod, hsimp, hsub2]
      have hnum : (465 / 1000 : ℝ) ≤
          (1 / 2 - 1 / 3600 - 1 / 10 ^ 10 : ℝ) * (1 - 2 / 1000000) - 7 / 240 := by norm_num
      calc
        (465 / 1000 : ℝ) * η₀ * Real.sqrt M
          ≤ ((1 / 2 - 1 / 3600 - 1 / 10 ^ 10 : ℝ) * (1 - 2 / 1000000) - 7 / 240) *
              η₀ * Real.sqrt M := by
            have hmul := mul_le_mul_of_nonneg_right hnum (show 0 ≤ η₀ * Real.sqrt M by positivity)
            linarith only [hmul]
        _ ≤ (1 / (h : ℝ)) * ∑ r ∈ U, _ := havg
        _ ≤ (1 / (h : ℝ)) * ∑ r ∈ U, ((S ∩ Icc (x + 1) (x + r)).card : ℝ) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun r hr ↦ hterm hr) (by positivity)
    calc
      (465 / 1000 : ℝ) * η₀ * bL * Real.sqrt M
        = ∑ _x ∈ BL, (465 / 1000 : ℝ) * η₀ * Real.sqrt M := by
          rw [sum_const, nsmul_eq_mul]; simp only [bL]; ring
      _ ≤ ∑ x ∈ BL, (1 / (h : ℝ)) * ∑ r ∈ U, ((S ∩ Icc (x + 1) (x + r)).card : ℝ) :=
          sum_le_sum fun x hx ↦ hper_x hx
  -- Step 7.2: upper bound on ∑_{d ∈ U, d ∈ D} wt(d) f(d)
  have hstep2 : ∑ d ∈ U with d ∈ diffSet S, wt d * f d ≤
      (5 / 1000 : ℝ) * η₀ * bL * Real.sqrt M := by
    have hwle : ∑ d ∈ U with d ∈ diffSet S, wt d * f d ≤
        ∑ d ∈ U with d ∈ diffSet S, f d := by
      refine sum_le_sum fun d hd ↦ ?_
      have h1 := (hwt_bounds (mem_filter.mp hd).1).2.le
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) h1
    have hnat : ∑ d ∈ U with d ∈ diffSet S, ((BL ×ˢ S).filter fun p ↦ p.2 - p.1 = d).card ≤
        ∑ x ∈ BL, repCount S x := by
      let Qall : Finset (ℤ × ((ℤ × ℤ) × ℤ)) :=
        (BL ×ˢ ((S ×ˢ S) ×ˢ S)).filter fun q ↦ q.2.1.1 + q.2.1.2 - q.2.2 = q.1
      have hQcard : Qall.card = ∑ x ∈ BL, repCount S x := by
        have hfib : Qall = BL.biUnion fun x ↦
            (((S ×ˢ S) ×ˢ S).filter fun t ↦ t.1.1 + t.1.2 - t.2 = x).image fun t ↦ (x, t) := by
          ext ⟨x, t⟩
          simp only [Qall, mem_filter, mem_product, mem_biUnion, mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hx, ht⟩, heq⟩; exact ⟨x, hx, t, ⟨ht, heq⟩, rfl, rfl⟩
          · rintro ⟨x', hx', t', ⟨ht', heq⟩, rfl, rfl⟩; exact ⟨⟨hx', ht'⟩, heq⟩
        rw [hfib, card_biUnion]
        · refine sum_congr rfl fun x _ ↦ ?_
          rw [card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2]; rfl
        · intro x₁ _ x₂ _ hne
          refine disjoint_left.mpr fun q h1 h2 ↦ ?_
          obtain ⟨_, _, rfl⟩ := mem_image.mp h1
          obtain ⟨_, _, heq⟩ := mem_image.mp h2
          exact hne (Prod.mk.inj heq).1.symm
      rw [← hQcard, ← card_biUnion]
      · refine card_le_card_of_injOn
          (fun p ↦
            if h : p.2 - p.1 ∈ diffSet S then
              let pair := Classical.choose (mem_image.mp h)
              (p.1, ((p.2, pair.2), pair.1))
            else (0, ((0, 0), 0)))
          (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
        · rw [mem_coe, mem_biUnion] at hp
          obtain ⟨d, hd, hp⟩ := hp
          obtain ⟨_, hdD⟩ := mem_filter.mp hd
          obtain ⟨hpBS, hpd⟩ := mem_filter.mp hp
          rw [mem_product] at hpBS
          have hmem : p.2 - p.1 ∈ diffSet S := hpd ▸ hdD
          dsimp only
          rw [dif_pos hmem]
          have hspec := Classical.choose_spec (mem_image.mp hmem)
          have hpairS := mem_product.mp (mem_filter.mp hspec.1).1
          exact mem_coe.mpr (mem_filter.mpr
            ⟨mem_product.mpr ⟨hpBS.1, mem_product.mpr ⟨mem_product.mpr ⟨hpBS.2, hpairS.2⟩,
              hpairS.1⟩⟩, by dsimp only; omega⟩)
        · rw [mem_coe, mem_biUnion] at hp₁ hp₂
          obtain ⟨d₁, hd₁, hp₁⟩ := hp₁
          obtain ⟨d₂, hd₂, hp₂⟩ := hp₂
          have hm1 : p₁.2 - p₁.1 ∈ diffSet S := (mem_filter.mp hp₁).2 ▸ (mem_filter.mp hd₁).2
          have hm2 : p₂.2 - p₂.1 ∈ diffSet S := (mem_filter.mp hp₂).2 ▸ (mem_filter.mp hd₂).2
          dsimp only at heq
          rw [dif_pos hm1, dif_pos hm2] at heq
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext heq.1 heq.2.1.1
      · intro d₁ _ d₂ _ hne
        exact disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
    have hnatR : ∑ d ∈ U with d ∈ diffSet S, f d ≤ ∑ x ∈ BL, (repCount S x : ℝ) := by
      simpa only [f, Nat.cast_sum] using (Nat.cast_le (α := ℝ)).mpr hnat
    have hrep : ∑ x ∈ BL, (repCount S x : ℝ) ≤ bL * (ε₀ * Real.sqrt M) := by
      calc
        ∑ x ∈ BL, (repCount S x : ℝ) ≤ ∑ _x ∈ BL, ε₀ * Real.sqrt M :=
          sum_le_sum fun x hx ↦ (mem_filter.mp (mem_inter.mp hx).1).2.le
        _ = bL * (ε₀ * Real.sqrt M) := by rw [sum_const, nsmul_eq_mul]
    calc
      ∑ d ∈ U with d ∈ diffSet S, wt d * f d
        ≤ bL * (ε₀ * Real.sqrt M) := hwle.trans (hnatR.trans hrep)
      _ = (5 / 1000 : ℝ) * η₀ * bL * Real.sqrt M := by rw [ε₀_eq]; ring
  -- Step 7.3: Cauchy–Schwarz on d ∉ D
  have hnotD : (23 / 50 : ℝ) * η₀ * bL * Real.sqrt M ≤
      ∑ d ∈ U with d ∉ diffSet S, wt d * f d := by
    have hsp := sum_filter_add_sum_filter_not U (fun d ↦ d ∈ diffSet S) (fun d ↦ wt d * f d)
    linarith
  have hcs : ((23 / 50 : ℝ) * η₀ * bL * Real.sqrt M) ^ 2 ≤
      ((1 / 5 : ℝ) * η₀ ^ 2 * (M : ℝ)) * ∑ d ∈ U, (f d) ^ 2 := by
    let Un : Finset ℤ := U.filter fun d ↦ d ∉ diffSet S
    have hrew : ∑ d ∈ Un, wt d * f d =
        ∑ d ∈ Un, Real.sqrt (wt d) * (Real.sqrt (wt d) * f d) := by
      refine sum_congr rfl fun d hd ↦ ?_
      have hw0 := (hwt_bounds (mem_filter.mp hd).1).1.le
      rw [← mul_assoc, Real.mul_self_sqrt hw0]
    have h1 := sum_mul_sq_le_sq_mul_sq Un (fun d ↦ Real.sqrt (wt d))
      (fun d ↦ Real.sqrt (wt d) * f d)
    rw [← hrew] at h1
    have hA : ∑ d ∈ Un, (Real.sqrt (wt d)) ^ 2 ≤ (1 / 5 : ℝ) * η₀ ^ 2 * (M : ℝ) := by
      have : ∑ d ∈ Un, (Real.sqrt (wt d)) ^ 2 = ∑ d ∈ Un, wt d :=
        sum_congr rfl fun d hd ↦ Real.sq_sqrt (hwt_bounds (mem_filter.mp hd).1).1.le
      rw [this]
      exact missing_diff_weighted_le hM hS_sub hS hS_card
    have hB : ∑ d ∈ Un, (Real.sqrt (wt d) * f d) ^ 2 ≤ ∑ d ∈ U, (f d) ^ 2 := by
      calc
        ∑ d ∈ Un, (Real.sqrt (wt d) * f d) ^ 2
          ≤ ∑ d ∈ Un, (f d) ^ 2 := by
            refine sum_le_sum fun d hd ↦ ?_
            obtain ⟨hw0, hw1⟩ := hwt_bounds (mem_filter.mp hd).1
            rw [mul_pow, Real.sq_sqrt hw0.le]
            exact mul_le_of_le_one_left (sq_nonneg _) hw1.le
        _ ≤ ∑ d ∈ U, (f d) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
    calc
      ((23 / 50 : ℝ) * η₀ * bL * Real.sqrt M) ^ 2
        ≤ (∑ d ∈ Un, wt d * f d) ^ 2 := pow_le_pow_left₀ (by positivity) hnotD 2
      _ ≤ (∑ d ∈ Un, (Real.sqrt (wt d)) ^ 2) * ∑ d ∈ Un, (Real.sqrt (wt d) * f d) ^ 2 := h1
      _ ≤ ((1 / 5 : ℝ) * η₀ ^ 2 * (M : ℝ)) * ∑ d ∈ U, (f d) ^ 2 :=
          mul_le_mul hA hB (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  have hf2 : ∑ d ∈ U, (f d) ^ 2 ≤ (21 / 20 : ℝ) * η₀ * bL * Real.sqrt M + bL ^ 2 := by
    let P2 : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
      ((BL ×ˢ S) ×ˢ (BL ×ˢ S)).filter fun q ↦ q.1.2 - q.1.1 ∈ U ∧ q.1.2 - q.1.1 = q.2.2 - q.2.1
    have hP2_eq : ∑ d ∈ U, (f d) ^ 2 = (P2.card : ℝ) := by
      have hnat : ∑ d ∈ U, (((BL ×ˢ S).filter fun p ↦ p.2 - p.1 = d).card) ^ 2 = P2.card := by
        have hpartP : P2 = U.biUnion fun d ↦
            ((BL ×ˢ S).filter fun p ↦ p.2 - p.1 = d) ×ˢ
              ((BL ×ˢ S).filter fun p ↦ p.2 - p.1 = d) := by
          ext ⟨p₁, p₂⟩
          simp only [P2, mem_filter, mem_product, mem_biUnion]
          constructor
          · rintro ⟨⟨h1, h2⟩, hU, heq⟩; exact ⟨p₁.2 - p₁.1, hU, ⟨h1, rfl⟩, ⟨h2, heq.symm⟩⟩
          · rintro ⟨d, hd, ⟨h1, hd1⟩, ⟨h2, hd2⟩⟩
            exact ⟨⟨h1, h2⟩, hd1.symm ▸ hd, hd1.trans hd2.symm⟩
        rw [hpartP, card_biUnion]
        · exact sum_congr rfl fun _ _ ↦ by rw [card_product, sq]
        · intro d₁ _ d₂ _ hne
          exact disjoint_left.mpr fun q h1 h2 ↦
            hne ((mem_filter.mp (mem_product.mp h1).1).2.symm.trans
              (mem_filter.mp (mem_product.mp h2).1).2)
      simpa only [f, Nat.cast_sum, Nat.cast_pow] using congr_arg (Nat.cast (R := ℝ)) hnat
    let Pdiag : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := P2.filter fun q ↦ q.1.1 = q.2.1
    let Poff : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := P2.filter fun q ↦ q.1.1 ≠ q.2.1
    have hsplit : (P2.card : ℝ) = (Pdiag.card : ℝ) + (Poff.card : ℝ) := by
      exact_mod_cast (card_filter_add_card_filter_not (s := P2) (p := fun q ↦ q.1.1 = q.2.1)).symm
    have hdiag_le : (Pdiag.card : ℝ) ≤ (21 / 20 : ℝ) * η₀ * bL * Real.sqrt M := by
      let fib : ℤ → Finset (ℤ × ℤ) := fun x ↦
        (S ∩ Icc (x + 1) (x + (h : ℤ) - 1)).image fun a ↦ (x, a)
      have hcard_nat : Pdiag.card ≤ (BL.biUnion fib).card := by
        refine card_le_card_of_injOn (fun q ↦ q.1) (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_)
        · obtain ⟨hqP, _⟩ := mem_filter.mp (mem_coe.mp hq)
          obtain ⟨hmem, hU, _⟩ := mem_filter.mp hqP
          simp only [mem_product] at hmem
          have hUI := mem_Icc.mp hU
          refine mem_coe.mpr (mem_biUnion.mpr ⟨q.1.1, hmem.1.1, mem_image.mpr ⟨q.1.2, ?_,
            Prod.mk.eta⟩⟩)
          exact mem_inter.mpr ⟨hmem.1.2, mem_Icc.mpr ⟨by omega, by omega⟩⟩
        · obtain ⟨hqP1, hx1⟩ := mem_filter.mp (mem_coe.mp hq₁)
          obtain ⟨hqP2, hx2⟩ := mem_filter.mp (mem_coe.mp hq₂)
          have hd1 := (mem_filter.mp hqP1).2.2
          have hd2 := (mem_filter.mp hqP2).2.2
          have h11 : q₁.1.1 = q₂.1.1 := congr_arg Prod.fst heq
          have h12 : q₁.1.2 = q₂.1.2 := congr_arg Prod.snd heq
          exact Prod.ext heq (Prod.ext (by omega) (by omega))
      have hfib_le : (BL.biUnion fib).card ≤
          ∑ x ∈ BL, (S ∩ Icc (x + 1) (x + (h : ℤ) - 1)).card :=
        card_biUnion_le.trans (sum_le_sum fun x _ ↦ card_image_le)
      have hcard_R : (Pdiag.card : ℝ) ≤
          ∑ x ∈ BL, ((S ∩ Icc (x + 1) (x + (h : ℤ) - 1)).card : ℝ) := by
        simpa only [Nat.cast_sum] using (Nat.cast_le (α := ℝ)).mpr (hcard_nat.trans hfib_le)
      refine hcard_R.trans ?_
      have hper {x : ℤ} (hx : x ∈ BL) :
          ((S ∩ Icc (x + 1) (x + (h : ℤ) - 1)).card : ℝ) ≤ (21 / 20 : ℝ) * η₀ * Real.sqrt M := by
        have hxI := mem_Icc.mp (mem_inter.mp hx).2
        have hr1 : 1 ≤ h - 1 := by omega
        have hup := (sidon_interval_uniform hM hS_sub hS hS_card hr1 (x₀ := x + 1)
          (by omega) (by omega)).2
        have hend : x + 1 + ((h - 1 : ℕ) : ℤ) - 1 = x + (h : ℤ) - 1 := by omega
        rw [hend] at hup
        have hrcast : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by rw [Nat.cast_sub hh_1, Nat.cast_one]
        rw [hrcast] at hup
        have hh₀_ge1 : (1 : ℝ) ≤ (h₀ : ℝ) := Nat.one_le_cast.mpr hh₀_1
        have hDge : (M : ℝ) ≤ (M : ℝ) + (h₀ : ℝ) - 1 := by linarith only [hh₀_ge1]
        have ht1 : ((h : ℝ) - 1 + (h₀ : ℝ) - 1) / ((M : ℝ) + (h₀ : ℝ) - 1) * (k₀ : ℝ) ≤
            (1 + 1 / 3600 : ℝ) * η₀ * Real.sqrt M := by
          have h1 : ((h : ℝ) - 1 + (h₀ : ℝ) - 1) / ((M : ℝ) + (h₀ : ℝ) - 1) ≤
              ((h : ℝ) + (h₀ : ℝ)) / (M : ℝ) := by
            have hnum_le : (h : ℝ) - 1 + (h₀ : ℝ) - 1 ≤ (h : ℝ) + (h₀ : ℝ) := by linarith only
            refine le_trans (div_le_div_of_nonneg_right hnum_le (by linarith only [hMpos, hDge])) ?_
            exact div_le_div_of_nonneg_left (by positivity) hMpos hDge
          calc
            _ ≤ ((h : ℝ) + (h₀ : ℝ)) / (M : ℝ) * Real.sqrt M :=
                mul_le_mul h1 hk₀_lt.le (Nat.cast_nonneg _) (by positivity)
            _ ≤ ((1 + 1 / 3600 : ℝ) * η₀ * (M : ℝ)) / (M : ℝ) * Real.sqrt M := by
                refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hMpos.le)
                  hsM_pos.le
                have hh₀_η : (h₀ : ℝ) ≤ (1 / 3600 : ℝ) * η₀ * (M : ℝ) := by
                  rw [η₀_eq]; linarith only [hh₀_le]
                linarith only [hh_le, hh₀_η]
            _ = (1 + 1 / 3600 : ℝ) * η₀ * Real.sqrt M := by field
        have ht2 : Real.sqrt (τ₀ * ((h : ℝ) - 1 + (h₀ : ℝ) - 1)) ≤
            (3601 / (3600 * 60) : ℝ) * η₀ * Real.sqrt M := by
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          calc
            τ₀ * ((h : ℝ) - 1 + (h₀ : ℝ) - 1) ≤ τ₀ * ((η₀ + τ₀) * (M : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith only [hh_le, hh₀_le]) τ₀_pos.le
            _ = (3601 / 3600 : ℝ) * ((1 / 60 : ℝ) ^ 2 * η₀ ^ 2 * (M : ℝ)) := by rw [η₀_eq]; ring
            _ ≤ (3601 / 3600 : ℝ) ^ 2 * ((1 / 60 : ℝ) ^ 2 * η₀ ^ 2 * (M : ℝ)) :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            _ = ((3601 / (3600 * 60) : ℝ) * η₀ * Real.sqrt M) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hMpos.le]; ring
        have hnum : (1 + 1 / 3600 : ℝ) + (7 / 4) * (3601 / (3600 * 60)) ≤ 21 / 20 := by norm_num
        have hnum_m := mul_le_mul_of_nonneg_right hnum (show 0 ≤ η₀ * Real.sqrt M by positivity)
        linarith only [hup, ht1, ht2, hnum_m]
      calc
        ∑ x ∈ BL, ((S ∩ Icc (x + 1) (x + (h : ℤ) - 1)).card : ℝ)
          ≤ ∑ _x ∈ BL, (21 / 20 : ℝ) * η₀ * Real.sqrt M := sum_le_sum fun x hx ↦ hper hx
        _ = (21 / 20 : ℝ) * η₀ * bL * Real.sqrt M := by
          rw [sum_const, nsmul_eq_mul]; simp only [bL]; ring
    have hoff_le : (Poff.card : ℝ) ≤ bL ^ 2 := by
      have hnat : Poff.card ≤ (BL ×ˢ BL).card := by
        refine card_le_card_of_injOn (fun q ↦ (q.1.1, q.2.1)) (fun q hq ↦ ?_)
          (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_)
        · have hmem := (mem_filter.mp (mem_filter.mp hq).1).1
          simp only [mem_product] at hmem
          exact mem_product.mpr ⟨hmem.1.1, hmem.2.1⟩
        · obtain ⟨hqP1, hne1⟩ := mem_filter.mp hq₁
          obtain ⟨hqP2, _⟩ := mem_filter.mp hq₂
          obtain ⟨hm1, _, hd1⟩ := mem_filter.mp hqP1
          obtain ⟨hm2, _, hd2⟩ := mem_filter.mp hqP2
          simp only [mem_product] at hm1 hm2
          simp only [Prod.mk.injEq] at heq
          have ha := hS.diff_eq hm1.1.2 hm1.2.2 hm2.1.2 hm2.2.2 (by omega) (by omega)
          exact Prod.ext (Prod.ext heq.1 ha.1) (Prod.ext heq.2 ha.2)
      rw [card_product, ← sq] at hnat
      simpa only [bL, Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr hnat
    rw [hP2_eq, hsplit]; linarith
  have hcomb : ((23 / 50 : ℝ) * η₀ * bL * Real.sqrt M) ^ 2 ≤
      ((1 / 5 : ℝ) * η₀ ^ 2 * (M : ℝ)) * ((21 / 20 : ℝ) * η₀ * bL * Real.sqrt M + bL ^ 2) :=
    hcs.trans (mul_le_mul_of_nonneg_left hf2 (by positivity))
  have hlin : ((29 / 2500 : ℝ) * η₀ ^ 2 * bL * (M : ℝ)) * bL ≤
      ((29 / 2500 : ℝ) * η₀ ^ 2 * bL * (M : ℝ)) * ((525 / 29 : ℝ) * η₀ * Real.sqrt M) := by
    have hsqM : Real.sqrt M ^ 2 = (M : ℝ) := Real.sq_sqrt hMpos.le
    calc
      ((29 / 2500 : ℝ) * η₀ ^ 2 * bL * (M : ℝ)) * bL
        = ((23 / 50 : ℝ) * η₀ * bL * Real.sqrt M) ^ 2 -
            (500 / 2500 : ℝ) * η₀ ^ 2 * bL ^ 2 * (M : ℝ) := by
          rw [mul_pow, hsqM]; ring
      _ ≤ ((1 / 5 : ℝ) * η₀ ^ 2 * (M : ℝ)) * ((21 / 20 : ℝ) * η₀ * bL * Real.sqrt M + bL ^ 2) -
            (500 / 2500 : ℝ) * η₀ ^ 2 * bL ^ 2 * (M : ℝ) := by linarith
      _ = ((29 / 2500 : ℝ) * η₀ ^ 2 * bL * (M : ℝ)) * ((525 / 29 : ℝ) * η₀ * Real.sqrt M) := by
          ring
  exact le_of_mul_le_mul_left hlin (by positivity)

/-- **Lemma 7**: for every Sidon set `S ⊆ [1, M]` (`M ≥ 2^{29400300}`) of size `⌈(1 - τ₀) √M⌉`,
the low-representation exceptional set `badSet M S` has size `< 83250 δ₀ √M`. -/
private lemma badSet_card_lt {M : ℕ} (hM : BigM M) {S : Finset ℤ}
    (hS_sub : S ⊆ Icc (1 : ℤ) (M : ℤ)) (hS : IsSidonInt S)
    (hS_card : S.card = ⌈(1 - τ₀) * Real.sqrt M⌉₊) :
    ((badSet M S).card : ℝ) < 83250 * δ₀ * Real.sqrt M := by
  let B₁ : Finset ℤ := badSet M S ∩ Icc (1 : ℤ) ((M : ℤ) / 2)
  let B₂ : Finset ℤ := badSet M S ∩ Icc ((M : ℤ) / 2 + 1) (M : ℤ)
  have hpart : (badSet M S).card = B₁.card + B₂.card := by
    have hd : Disjoint B₁ B₂ := disjoint_iff_ne.mpr fun a ha b hb ↦ by
      simp only [B₁, B₂, mem_inter, mem_Icc] at ha hb; omega
    have hun : badSet M S = B₁ ∪ B₂ := by
      ext x; simp only [B₁, B₂, mem_union, mem_inter]
      refine ⟨fun hx ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      have hxI := mem_Icc.mp (mem_sdiff.mp (mem_filter.mp hx).1).1
      by_cases hle : x ≤ (M : ℤ) / 2
      · exact Or.inl ⟨hx, mem_Icc.mpr ⟨hxI.1, hle⟩⟩
      · exact Or.inr ⟨hx, mem_Icc.mpr ⟨by omega, hxI.2⟩⟩
    rw [hun, card_union_of_disjoint hd]
  have hB₁ : (B₁.card : ℝ) ≤ (525 / 29 : ℝ) * η₀ * Real.sqrt M := by
    have hsub : B₁ ⊆ badSet M S ∩ Icc (1 : ℤ) (((M : ℤ) + 1) / 2) := fun x hx ↦ by
      simp only [B₁, mem_inter, mem_Icc] at hx ⊢
      exact ⟨hx.1, hx.2.1, by omega⟩
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans
      (badSet_left_card_le hM hS_sub hS hS_card)
  -- Reflection φ(z) = M + 1 - z for the right half B₂
  let ref : ℤ → ℤ := fun z ↦ (M : ℤ) + 1 - z
  have href_inv (z : ℤ) : ref (ref z) = z := by simp only [ref]; omega
  have href_inj : Function.Injective ref := fun a b h ↦ by
    have := congr_arg ref h; rwa [href_inv, href_inv] at this
  let S' : Finset ℤ := S.image ref
  have hS'_sub : S' ⊆ Icc (1 : ℤ) (M : ℤ) := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    have haI := mem_Icc.mp (hS_sub ha)
    exact mem_Icc.mpr ⟨by simp only [ref]; omega, by simp only [ref]; omega⟩
  have hS'_sid : IsSidonInt S' := by
    intro a ha b hb c hc d hd hadd
    obtain ⟨a₀, ha₀, rfl⟩ := mem_image.mp ha
    obtain ⟨b₀, hb₀, rfl⟩ := mem_image.mp hb
    obtain ⟨c₀, hc₀, rfl⟩ := mem_image.mp hc
    obtain ⟨d₀, hd₀, rfl⟩ := mem_image.mp hd
    rcases hS a₀ ha₀ b₀ hb₀ c₀ hc₀ d₀ hd₀ (by simp only [ref] at hadd; omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have hS'_card : S'.card = ⌈(1 - τ₀) * Real.sqrt M⌉₊ := by
    rw [card_image_of_injective _ href_inj, hS_card]
  have href_rep (x : ℤ) : repCount S' (ref x) = repCount S x := by
    unfold repCount
    refine card_nbij' (fun t ↦ ((ref t.1.1, ref t.1.2), ref t.2))
      (fun t ↦ ((ref t.1.1, ref t.1.2), ref t.2)) ?_ ?_ ?_ ?_
    · intro t ht
      obtain ⟨hm, heq⟩ := mem_filter.mp ht
      simp only [mem_product] at hm
      obtain ⟨a₁, ha₁, ha₁e⟩ := mem_image.mp hm.1.1
      obtain ⟨a₂, ha₂, ha₂e⟩ := mem_image.mp hm.1.2
      obtain ⟨a₃, ha₃, ha₃e⟩ := mem_image.mp hm.2
      dsimp only
      rw [← ha₁e, ← ha₂e, ← ha₃e, href_inv, href_inv, href_inv]
      refine mem_coe.mpr (mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_product.mpr ⟨ha₁, ha₂⟩, ha₃⟩, ?_⟩)
      rw [← ha₁e, ← ha₂e, ← ha₃e] at heq; dsimp only; simp only [ref] at heq; omega
    · intro t ht
      obtain ⟨hm, heq⟩ := mem_filter.mp ht
      simp only [mem_product] at hm
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
        ⟨mem_image_of_mem ref hm.1.1, mem_image_of_mem ref hm.1.2⟩,
        mem_image_of_mem ref hm.2⟩, by simp only [ref]; omega⟩
    · intro t _; simp [href_inv]
    · intro t _; simp [href_inv]
  have hB₂ : (B₂.card : ℝ) ≤ (525 / 29 : ℝ) * η₀ * Real.sqrt M := by
    have hle : B₂.card ≤ (badSet M S' ∩ Icc (1 : ℤ) (((M : ℤ) + 1) / 2)).card := by
      refine card_le_card_of_injOn ref (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ href_inj h)
      obtain ⟨hxB, hxI⟩ := mem_inter.mp hx
      rw [mem_Icc] at hxI
      obtain ⟨hxMS, hxrep⟩ := mem_filter.mp hxB
      obtain ⟨hxM, hxnotS⟩ := mem_sdiff.mp hxMS
      rw [mem_Icc] at hxM
      refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact mem_Icc.mpr ⟨by simp only [ref]; omega, by simp only [ref]; omega⟩
      · intro hmem
        obtain ⟨a, ha, heq⟩ := mem_image.mp hmem
        exact hxnotS (href_inj heq ▸ ha)
      · rwa [href_rep]
      · exact mem_Icc.mpr ⟨by simp only [ref]; omega, by simp only [ref]; omega⟩
    exact (Nat.cast_le.mpr hle).trans (badSet_left_card_le hM hS'_sub hS'_sid hS'_card)
  have hsM_pos : 0 < Real.sqrt M :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (nat_ge_of_N0 hM)))
  have hηsM_pos : 0 < η₀ * Real.sqrt M := mul_pos η₀_pos hsM_pos
  calc
    ((badSet M S).card : ℝ) = (B₁.card : ℝ) + (B₂.card : ℝ) := by exact_mod_cast hpart
    _ ≤ (1050 / 29 : ℝ) * (η₀ * Real.sqrt M) := by linarith
    _ < 37 * (η₀ * Real.sqrt M) := mul_lt_mul_of_pos_right (by norm_num) hηsM_pos
    _ = 83250 * δ₀ * Real.sqrt M := by unfold η₀; ring

private noncomputable def extContainer (M : ℕ) (T : Finset ℤ) : Finset ℤ :=
  open scoped Classical in
  (Icc (1 : ℤ) (M : ℤ)).filter fun x ↦ IsSidonInt (insert x T)

private noncomputable def containerFamily (M : ℕ) : Finset (Finset ℤ) :=
  open scoped Classical in
  let qM : ℝ := (144 * Real.log (M : ℝ) / (5 * δ₀ * Real.sqrt M)) ^ (1 / 3 : ℝ)
  let tM : ℕ := ⌊2 * qM * Real.sqrt M⌋₊
  (((Icc (1 : ℤ) (M : ℤ)).powerset.filter fun T ↦ T.card ≤ tM).image (extContainer M)).filter
    fun C ↦ (C.card : ℝ) ≤ (1 + (K₀ : ℝ) * δ₀) * Real.sqrt M

private lemma choose_le_pow_self (M j : ℕ) : M.choose j ≤ M ^ j := by
  induction j with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos M with rfl | hMpos
    · simp
    · have h1 : M.choose (k + 1) * (k + 1) = M.choose k * (M - k) :=
        Nat.choose_succ_right_eq M k
      have h2 : M.choose k * (M - k) ≤ M ^ k * M :=
        Nat.mul_le_mul ih (Nat.sub_le M k)
      have h3 : M.choose (k + 1) ≤ M.choose (k + 1) * (k + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
      rw [pow_succ]
      omega

/-- **Lemma 8 (Sub-exponential degree-`1` container covering)**: every `C ∈ containerFamily M` lies
in `[1, M]` with `|C| ≤ (1 + K₀ δ₀) √M`, every Sidon set `S ⊆ [1, M]` of cardinality
`⌈(1 - τ₀) √M⌉` is contained in some `C ∈ containerFamily M`, and
`|containerFamily M| ≤ exp(1024 δ₀^{-1/3} M^{5/12})`. -/
private lemma container_covering {M : ℕ} (hM : BigM M) :
    (∀ C ∈ containerFamily M,
      C ⊆ Icc (1 : ℤ) (M : ℤ) ∧ (C.card : ℝ) ≤ (1 + (K₀ : ℝ) * δ₀) * Real.sqrt M) ∧
    (∀ S ⊆ Icc (1 : ℤ) (M : ℤ), IsSidonInt S → S.card = ⌈(1 - τ₀) * Real.sqrt M⌉₊ →
      ∃ C ∈ containerFamily M, S ⊆ C) ∧
    ((containerFamily M).card : ℝ) ≤
      Real.exp (1024 * δ₀ ^ (-1 / 3 : ℝ) * (M : ℝ) ^ (5 / 12 : ℝ)) := by
  classical
  have hMge : 1024 ≤ M := nat_ge_of_N0 hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hsM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hMpos
  have hlogM_pos : 0 < Real.log (M : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < M by omega))
  have hlogM_le : Real.log (M : ℝ) ≤ 16 * (M : ℝ) ^ (1 / 16 : ℝ) :=
    log_le_sixteen_rpow (by exact_mod_cast (show 1 ≤ M by omega))
  have hδ : 0 < δ₀ := δ₀_pos
  have hτ : 0 < τ₀ := τ₀_pos
  have hη : 0 < η₀ := η₀_pos
  have hε : 0 < ε₀ := ε₀_pos
  set qM : ℝ := (144 * Real.log (M : ℝ) / (5 * δ₀ * Real.sqrt M)) ^ (1 / 3 : ℝ)
  set tM : ℕ := ⌊2 * qM * Real.sqrt M⌋₊
  have hqM_pos : 0 < qM := Real.rpow_pos_of_pos (by positivity) _
  have hqM3 : qM ^ 3 = 144 * Real.log (M : ℝ) / (5 * δ₀ * Real.sqrt M) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hqM3_ε : qM ^ 3 = 324 * Real.log (M : ℝ) / (ε₀ * Real.sqrt M) := by
    rw [hqM3]; unfold ε₀; field
  have hqM_lt1 : qM < 1 := by
    have h3 : qM ^ 3 < 1 := by
      rw [hqM3, div_lt_one (by positivity)]
      have h1 : 144 * Real.log (M : ℝ) < 5 * (2 : ℝ) ^ (9 : ℤ) * (M : ℝ) ^ (1 / 16 : ℝ) := by
        have : (0 : ℝ) < (M : ℝ) ^ (1 / 16 : ℝ) := Real.rpow_pos_of_pos hMpos _
        linarith
      suffices h2 : (2 : ℝ) ^ (9 : ℤ) * (M : ℝ) ^ (1 / 16 : ℝ) ≤ δ₀ * Real.sqrt M by linarith
      have h16 : ((2 : ℝ) ^ (9 : ℤ) * (M : ℝ) ^ (1 / 16 : ℝ)) ^ (16 : ℕ) ≤
          (δ₀ * Real.sqrt M) ^ (16 : ℕ) := by
        have hr1 : ((M : ℝ) ^ (1 / 16 : ℝ)) ^ (16 : ℕ) = (M : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]; norm_num
        have hr2 : (Real.sqrt M) ^ (16 : ℕ) = (M : ℝ) * (M : ℝ) ^ (7 : ℕ) := by
          rw [show (Real.sqrt M) ^ (16 : ℕ) = (Real.sqrt M ^ 2) ^ (8 : ℕ) by ring,
            Real.sq_sqrt hMpos.le]; ring
        have hm : (2 : ℝ) ^ (21 : ℤ) * δ₀ ^ (-3 : ℤ) ≤ (M : ℝ) :=
          cast_ge_pow_δ₀ hM (by norm_num) (by norm_num)
        have hm7 : (2 : ℝ) ^ (144 : ℤ) ≤ δ₀ ^ (16 : ℕ) * (M : ℝ) ^ (7 : ℕ) := by
          have hp7 : ((2 : ℝ) ^ (21 : ℤ) * δ₀ ^ (-3 : ℤ)) ^ (7 : ℕ) ≤ (M : ℝ) ^ (7 : ℕ) :=
            pow_le_pow_left₀ (by positivity) hm 7
          have h2 : (2 : ℝ) ^ (144 : ℤ) ≤ (2 : ℝ) ^ (147 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) (by norm_num)
          have hd : (1 : ℝ) ≤ δ₀ ^ (16 : ℕ) * (δ₀ ^ (-3 : ℤ)) ^ (7 : ℕ) := by
            rw [← zpow_natCast, ← zpow_natCast (δ₀ ^ (-3 : ℤ)), ← zpow_mul, ← zpow_add₀ hδ.ne']
            simpa using one_le_δ₀_neg (b := 5) (by norm_num)
          calc
            (2 : ℝ) ^ (144 : ℤ) ≤ (2 : ℝ) ^ (147 : ℤ) *
                (δ₀ ^ (16 : ℕ) * (δ₀ ^ (-3 : ℤ)) ^ (7 : ℕ)) :=
              le_trans h2 (le_mul_of_one_le_right (by positivity) hd)
            _ = δ₀ ^ (16 : ℕ) * ((2 : ℝ) ^ (21 : ℤ) * δ₀ ^ (-3 : ℤ)) ^ (7 : ℕ) := by
              rw [mul_pow, ← zpow_natCast ((2 : ℝ) ^ (21 : ℤ)), ← zpow_mul]
              norm_num; ring
            _ ≤ δ₀ ^ (16 : ℕ) * (M : ℝ) ^ (7 : ℕ) :=
              mul_le_mul_of_nonneg_left hp7 (by positivity)
        rw [mul_pow, hr1, mul_pow, hr2, ← zpow_natCast ((2 : ℝ) ^ (9 : ℤ)), ← zpow_mul]
        have : (9 : ℤ) * (16 : ℕ) = 144 := by norm_num
        rw [this]
        have := mul_le_mul_of_nonneg_right hm7 hMpos.le
        linarith
      exact le_of_pow_le_pow_left₀ (by decide) (by positivity) h16
    by_contra! hge
    have : (1 : ℝ) ≤ qM ^ 3 := one_le_pow₀ hge
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨himg, hcard⟩ := mem_filter.mp hC
    obtain ⟨T, _, rfl⟩ := mem_image.mp himg
    exact ⟨filter_subset _ _, hcard⟩
  · intro S hS_sub hS hS_card
    let X : Finset ℤ := Icc (1 : ℤ) (M : ℤ) \ (S ∪ badSet M S)
    have hX_avoid : ∀ x ∈ X,
        finProb S qM (fun T ↦ x ∈ extContainer M T) ≤ (M : ℝ) ^ (-2 : ℤ) := by
      intro x hx
      obtain ⟨hxI, hxnot⟩ := mem_sdiff.mp hx
      rw [mem_union, not_or] at hxnot
      obtain ⟨hxnotS, hxnotB⟩ := hxnot
      have hrep_ge : ε₀ * Real.sqrt M ≤ (repCount S x : ℝ) := by
        by_contra! hlt
        exact hxnotB (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxI, hxnotS⟩, hlt⟩)
      let Qx : Finset ((ℤ × ℤ) × ℤ) :=
        ((S ×ˢ S) ×ˢ S).filter fun t ↦ t.1.1 + t.1.2 - t.2 = x
      let Fx : Finset (Finset ℤ) := Qx.image fun t ↦ ({t.1.1, t.1.2, t.2} : Finset ℤ)
      have hFx_sub : ∀ e ∈ Fx, e ⊆ S ∧ e.card ≤ 3 := by
        intro e he
        obtain ⟨t, ht, rfl⟩ := mem_image.mp he
        have hm := (mem_filter.mp ht).1
        simp only [mem_product] at hm
        refine ⟨?_, (card_insert_le _ _).trans
          (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))⟩
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hm.1.1
        · exact hm.1.2
        · exact hm.2
      have hFx_nonempty : ∀ e ∈ Fx, e.Nonempty := by
        intro e he
        obtain ⟨t, _, rfl⟩ := mem_image.mp he
        exact ⟨t.1.1, by simp⟩
      have hFx_card : ε₀ / 27 * Real.sqrt M ≤ (Fx.card : ℝ) := by
        have hQsub : Qx ⊆ Fx.biUnion fun e ↦ (e ×ˢ e) ×ˢ e := by
          intro t ht
          refine mem_biUnion.mpr ⟨{t.1.1, t.1.2, t.2}, mem_image_of_mem _ ht, ?_⟩
          simp
        have hnat : Qx.card ≤ 27 * Fx.card := by
          calc
            Qx.card ≤ (Fx.biUnion fun e ↦ (e ×ˢ e) ×ˢ e).card := card_le_card hQsub
            _ ≤ ∑ e ∈ Fx, ((e ×ˢ e) ×ˢ e).card := card_biUnion_le
            _ ≤ ∑ _e ∈ Fx, 27 := by
              refine sum_le_sum fun e he ↦ ?_
              have hc := (hFx_sub e he).2
              simp only [card_product]
              calc
                e.card * e.card * e.card ≤ 3 * 3 * 3 :=
                  Nat.mul_le_mul (Nat.mul_le_mul hc hc) hc
                _ = 27 := by decide
            _ = 27 * Fx.card := by rw [sum_const, smul_eq_mul, mul_comm]
        have hR : (repCount S x : ℝ) ≤ 27 * (Fx.card : ℝ) := by exact_mod_cast hnat
        linarith
      have hFx_viol : ∀ e ∈ Fx, ∀ T : Finset ℤ, e ⊆ T → x ∉ extContainer M T := by
        intro e he T heT hxC
        obtain ⟨t, ht, rfl⟩ := mem_image.mp he
        obtain ⟨hm, heq⟩ := mem_filter.mp ht
        simp only [mem_product] at hm
        have hsid : IsSidonInt (insert x T) := (mem_filter.mp hxC).2
        have ha1 : t.1.1 ∈ insert x T := mem_insert_of_mem (heT (by simp))
        have ha2 : t.1.2 ∈ insert x T := mem_insert_of_mem (heT (by simp))
        have ha3 : t.2 ∈ insert x T := mem_insert_of_mem (heT (by simp))
        have hxx : x ∈ insert x T := mem_insert_self x T
        rcases hsid t.1.1 ha1 t.1.2 ha2 t.2 ha3 x hxx (by omega) with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hxnotS (h2 ▸ hm.1.2)
        · exact hxnotS (h1 ▸ hm.1.1)
      have hFx_deg : ∀ u ∈ S, ({e ∈ Fx | u ∈ e}).card ≤ 2 := by
        intro u hu
        let T1 : Finset (Finset ℤ) :=
          Fx.filter fun e ↦ ∃ a₁ ∈ S, ∃ a₂ ∈ S, a₁ + a₂ - u = x ∧ e = {a₁, a₂, u}
        let T2 : Finset (Finset ℤ) :=
          Fx.filter fun e ↦ ∃ b₂ ∈ S, ∃ b₃ ∈ S, u + b₂ - b₃ = x ∧ e = {u, b₂, b₃}
        have hcov : {e ∈ Fx | u ∈ e} ⊆ T1 ∪ T2 := by
          intro e he
          obtain ⟨heFx, hue⟩ := mem_filter.mp he
          obtain ⟨t, ht, rfl⟩ := mem_image.mp heFx
          obtain ⟨hm, heq⟩ := mem_filter.mp ht
          simp only [mem_product] at hm
          simp only [mem_insert, mem_singleton] at hue
          rcases hue with rfl | rfl | rfl
          · exact mem_union_right _ (mem_filter.mpr ⟨heFx, t.1.2, hm.1.2, t.2, hm.2, heq, rfl⟩)
          · refine mem_union_right _ (mem_filter.mpr ⟨heFx, t.1.1, hm.1.1, t.2, hm.2, by omega, ?_⟩)
            ext z; simp only [mem_insert, mem_singleton]; tauto
          · exact mem_union_left _ (mem_filter.mpr ⟨heFx, t.1.1, hm.1.1, t.1.2, hm.1.2, heq, rfl⟩)
        have hT1 : T1.card ≤ 1 := by
          refine card_le_one.mpr fun e₁ h1 e₂ h2 ↦ ?_
          obtain ⟨_, a₁, ha₁, a₂, ha₂, heq1, rfl⟩ := mem_filter.mp h1
          obtain ⟨_, a₁', ha₁', a₂', ha₂', heq2, rfl⟩ := mem_filter.mp h2
          rcases hS a₁ ha₁ a₂ ha₂ a₁' ha₁' a₂' ha₂' (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · ext z; simp only [mem_insert, mem_singleton]; tauto
        have hT2 : T2.card ≤ 1 := by
          refine card_le_one.mpr fun e₁ h1 e₂ h2 ↦ ?_
          obtain ⟨_, b₂, hb₂, b₃, hb₃, heq1, rfl⟩ := mem_filter.mp h1
          obtain ⟨_, b₂', hb₂', b₃', hb₃', heq2, rfl⟩ := mem_filter.mp h2
          have hne : x ≠ u := fun h ↦ hxnotS (h ▸ hu)
          obtain ⟨rfl, rfl⟩ := hS.diff_eq hb₂ hb₃ hb₂' hb₃' (by omega) (by omega)
          rfl
        exact (card_le_card hcov).trans ((card_union_le T1 T2).trans (by omega))
      -- Choose a maximum-size pairwise-disjoint subfamily Mx ⊆ Fx
      let DisjFams : Finset (Finset (Finset ℤ)) :=
        Fx.powerset.filter fun Mf ↦ (Mf : Set (Finset ℤ)).PairwiseDisjoint id
      have hne_df : DisjFams.Nonempty := ⟨∅, by simp [DisjFams]⟩
      obtain ⟨Mx, hMx_mem, hMx_max⟩ := exists_max_image DisjFams Finset.card hne_df
      obtain ⟨hMx_sub, hMx_pd⟩ := mem_filter.mp hMx_mem
      rw [mem_powerset] at hMx_sub
      let Ux : Finset ℤ := Mx.biUnion id
      have hUx_sub : Ux ⊆ S := by
        intro u hu
        obtain ⟨f, hf, huf⟩ := mem_biUnion.mp hu
        exact (hFx_sub f (hMx_sub hf)).1 huf
      have hUx_card : Ux.card ≤ 3 * Mx.card := by
        calc
          Ux.card ≤ ∑ f ∈ Mx, f.card := card_biUnion_le
          _ ≤ ∑ _f ∈ Mx, 3 := sum_le_sum fun f hf ↦ (hFx_sub f (hMx_sub hf)).2
          _ = 3 * Mx.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hFx_hit : Fx ⊆ Ux.biUnion fun u ↦ {e ∈ Fx | u ∈ e} := by
        intro e he
        by_contra hnot
        have hdisj : ∀ f ∈ Mx, Disjoint e f := by
          intro f hf
          refine disjoint_left.mpr fun u hue huf ↦ hnot ?_
          exact mem_biUnion.mpr ⟨u, mem_biUnion.mpr ⟨f, hf, huf⟩, mem_filter.mpr ⟨he, hue⟩⟩
        have he_notMx : e ∉ Mx := by
          intro heMx
          obtain ⟨u, hu⟩ := hFx_nonempty e he
          exact disjoint_left.mp (hdisj e heMx) hu hu
        have hins_mem : insert e Mx ∈ DisjFams := by
          refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨he, hMx_sub⟩), ?_⟩
          rw [coe_insert]
          exact hMx_pd.insert fun f hf _ ↦ hdisj f hf
        have hle := hMx_max (insert e Mx) hins_mem
        rw [card_insert_of_notMem he_notMx] at hle
        omega
      have hMx_card : ε₀ / 162 * Real.sqrt M ≤ (Mx.card : ℝ) := by
        have hnat : Fx.card ≤ 6 * Mx.card := by
          calc
            Fx.card ≤ (Ux.biUnion fun u ↦ {e ∈ Fx | u ∈ e}).card := card_le_card hFx_hit
            _ ≤ ∑ u ∈ Ux, ({e ∈ Fx | u ∈ e}).card := card_biUnion_le
            _ ≤ ∑ _u ∈ Ux, 2 := sum_le_sum fun u hu ↦ hFx_deg u (hUx_sub hu)
            _ = 2 * Ux.card := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ 6 * Mx.card := by omega
        have hR : (Fx.card : ℝ) ≤ 6 * (Mx.card : ℝ) := by exact_mod_cast hnat
        linarith
      have hMx_S : ∀ f ∈ Mx, f ⊆ S := fun f hf ↦ (hFx_sub f (hMx_sub hf)).1
      have hp1 : finProb S qM (fun T ↦ x ∈ extContainer M T) ≤
          finProb S qM (fun T ↦ ∀ f ∈ Mx, ¬ f ⊆ T) :=
        finProb_mono hqM_pos.le hqM_lt1.le fun T _ hxC f hf hfT ↦
          hFx_viol f (hMx_sub hf) T hfT hxC
      rw [finProb_disjoint_avoid qM hMx_S hMx_pd] at hp1
      have hprod_le : ∏ f ∈ Mx, (1 - qM ^ f.card) ≤ Real.exp (-qM ^ 3 * (Mx.card : ℝ)) := by
        calc
          ∏ f ∈ Mx, (1 - qM ^ f.card)
            ≤ ∏ _f ∈ Mx, Real.exp (-qM ^ 3) := by
              refine prod_le_prod (fun f _ ↦ sub_nonneg.mpr (pow_le_one₀ hqM_pos.le hqM_lt1.le))
                fun f hf ↦ ?_
              have hq3 : qM ^ 3 ≤ qM ^ f.card :=
                pow_le_pow_of_le_one hqM_pos.le hqM_lt1.le (hFx_sub f (hMx_sub hf)).2
              linarith [Real.add_one_le_exp (-qM ^ 3)]
          _ = (Real.exp (-qM ^ 3)) ^ Mx.card := by rw [prod_const]
          _ = Real.exp (-qM ^ 3 * (Mx.card : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hexp_le : Real.exp (-qM ^ 3 * (Mx.card : ℝ)) ≤ (M : ℝ) ^ (-2 : ℤ) := by
        have hge : 2 * Real.log (M : ℝ) ≤ qM ^ 3 * (Mx.card : ℝ) := by
          calc
            2 * Real.log (M : ℝ) =
                (324 * Real.log (M : ℝ) / (ε₀ * Real.sqrt M)) * (ε₀ / 162 * Real.sqrt M) := by
              have := ε₀_pos; field
            _ = qM ^ 3 * (ε₀ / 162 * Real.sqrt M) := by rw [hqM3_ε]
            _ ≤ qM ^ 3 * (Mx.card : ℝ) := mul_le_mul_of_nonneg_left hMx_card (by positivity)
        calc
          Real.exp (-qM ^ 3 * (Mx.card : ℝ)) ≤ Real.exp (-(2 * Real.log (M : ℝ))) :=
            Real.exp_le_exp.mpr (by linarith)
          _ = (M : ℝ) ^ (-2 : ℤ) := by
            rw [show -(2 * Real.log (M : ℝ)) = (-2 : ℤ) * Real.log (M : ℝ) by push_cast; ring,
              ← Real.rpow_intCast, Real.rpow_def_of_pos hMpos, mul_comm]
      exact hp1.trans (hprod_le.trans hexp_le)
    have hP1 : finProb S qM (fun T ↦ ∃ x ∈ X, x ∈ extContainer M T) ≤ 1 / 4 := by
      have hXcard : (X.card : ℝ) ≤ (M : ℝ) := by
        have hle : X.card ≤ (Icc (1 : ℤ) (M : ℤ)).card := card_le_card sdiff_subset
        have hIc : (Icc (1 : ℤ) (M : ℤ)).card = M := by rw [Int.card_Icc]; omega
        exact_mod_cast (hIc ▸ hle)
      calc
        finProb S qM (fun T ↦ ∃ x ∈ X, x ∈ extContainer M T)
          ≤ ∑ x ∈ X, finProb S qM (fun T ↦ x ∈ extContainer M T) :=
            finProb_exists_le hqM_pos.le hqM_lt1.le X _
        _ ≤ ∑ _x ∈ X, (M : ℝ) ^ (-2 : ℤ) := sum_le_sum fun x hx ↦ hX_avoid x hx
        _ = (X.card : ℝ) * (M : ℝ) ^ (-2 : ℤ) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (M : ℝ) * (M : ℝ) ^ (-2 : ℤ) := mul_le_mul_of_nonneg_right hXcard (by positivity)
        _ = 1 / (M : ℝ) := by
          rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast]; field
        _ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num)
          (by exact_mod_cast (show 4 ≤ M by omega))
    have hP2 : finProb S qM (fun T ↦ ((tM + 1 : ℕ) : ℝ) ≤ (T.card : ℝ)) ≤ 1 / 2 := by
      have ht1_gt : 2 * qM * Real.sqrt M < ((tM + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
      have hk_lt : (S.card : ℝ) < Real.sqrt M := hS_card ▸ (k₀_bounds hM).2
      calc
        finProb S qM (fun T ↦ ((tM + 1 : ℕ) : ℝ) ≤ (T.card : ℝ))
          ≤ qM * (S.card : ℝ) / ((tM + 1 : ℕ) : ℝ) :=
            finProb_markov hqM_pos.le hqM_lt1.le (by positivity)
        _ ≤ qM * Real.sqrt M / (2 * qM * Real.sqrt M) := by
            have hnum : qM * (S.card : ℝ) ≤ qM * Real.sqrt M :=
              mul_le_mul_of_nonneg_left hk_lt.le hqM_pos.le
            exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) ht1_gt.le)
        _ = 1 / 2 := by field
    obtain ⟨T, hTS, hnot1, hnot2⟩ :=
      finProb_exists_not_and_not hqM_pos.le hqM_lt1.le
        (P₁ := fun T ↦ ∃ x ∈ X, x ∈ extContainer M T)
        (P₂ := fun T ↦ ((tM + 1 : ℕ) : ℝ) ≤ (T.card : ℝ))
        (by linarith only [hP1, hP2])
    push Not at hnot1 hnot2
    have hT_card : T.card ≤ tM := by
      have : T.card < tM + 1 := by exact_mod_cast hnot2
      omega
    have hS_in_C : S ⊆ extContainer M T := fun a ha ↦
      mem_filter.mpr ⟨hS_sub ha, hS.subset (insert_subset_iff.mpr ⟨ha, hTS⟩)⟩
    have hC_sub_SB : extContainer M T ⊆ S ∪ badSet M S := fun x hx ↦ by
      by_contra hnot
      exact hnot1 x (mem_sdiff.mpr ⟨(mem_filter.mp hx).1, hnot⟩) hx
    have hC_card : ((extContainer M T).card : ℝ) ≤ (1 + (K₀ : ℝ) * δ₀) * Real.sqrt M := by
      have hle_nat : (extContainer M T).card ≤ S.card + (badSet M S).card :=
        (card_le_card hC_sub_SB).trans (card_union_le _ _)
      have hle_R : ((extContainer M T).card : ℝ) ≤ (S.card : ℝ) + ((badSet M S).card : ℝ) := by
        exact_mod_cast hle_nat
      have hk_lt : (S.card : ℝ) < Real.sqrt M := hS_card ▸ (k₀_bounds hM).2
      have hbad := badSet_card_lt hM hS_sub hS hS_card
      unfold K₀; push_cast
      nlinarith [mul_pos hδ hsM_pos]
    refine ⟨extContainer M T, ?_, hS_in_C⟩
    exact mem_filter.mpr
      ⟨mem_image_of_mem _ (mem_filter.mpr ⟨mem_powerset.mpr (hTS.trans hS_sub), hT_card⟩), hC_card⟩
  · -- Part (2): cardinality bound on containerFamily M
    have hcard_nat : (containerFamily M).card ≤ M ^ (2 * tM) := by
      let Small : Finset (Finset ℤ) :=
        (Icc (1 : ℤ) (M : ℤ)).powerset.filter fun T ↦ T.card ≤ tM
      have h1 : (containerFamily M).card ≤ Small.card :=
        (card_le_card (filter_subset _ _)).trans card_image_le
      have hpartS : Small = (range (tM + 1)).biUnion fun j ↦
          (Icc (1 : ℤ) (M : ℤ)).powersetCard j := by
        ext T; simp only [Small, mem_filter, mem_powerset, mem_biUnion, mem_range,
          mem_powersetCard]
        exact ⟨fun ⟨hT, hle⟩ ↦ ⟨T.card, Nat.lt_succ_of_le hle, hT, rfl⟩,
          fun ⟨_, hj, hT, hc⟩ ↦ ⟨hT, by omega⟩⟩
      have hIc : (Icc (1 : ℤ) (M : ℤ)).card = M := by rw [Int.card_Icc]; omega
      have h2 : Small.card ≤ (tM + 1) * M ^ tM := by
        rw [hpartS]
        calc
          ((range (tM + 1)).biUnion fun j ↦ (Icc (1 : ℤ) (M : ℤ)).powersetCard j).card
            ≤ ∑ j ∈ range (tM + 1), ((Icc (1 : ℤ) (M : ℤ)).powersetCard j).card :=
              card_biUnion_le
          _ = ∑ j ∈ range (tM + 1), M.choose j :=
              sum_congr rfl fun j _ ↦ by rw [card_powersetCard, hIc]
          _ ≤ ∑ _j ∈ range (tM + 1), M ^ tM := by
              refine sum_le_sum fun j hj ↦ (choose_le_pow_self M j).trans ?_
              exact Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ (mem_range.mp hj))
          _ = (tM + 1) * M ^ tM := by rw [sum_const, card_range, smul_eq_mul]
      have h3 : tM + 1 ≤ M ^ tM :=
        (Nat.succ_le_of_lt tM.lt_two_pow_self).trans (Nat.pow_le_pow_left (by omega) tM)
      calc
        (containerFamily M).card ≤ (tM + 1) * M ^ tM := h1.trans h2
        _ ≤ M ^ tM * M ^ tM := Nat.mul_le_mul_right _ h3
        _ = M ^ (2 * tM) := by rw [two_mul, pow_add]
    have hcard_exp :
        ((containerFamily M).card : ℝ) ≤ Real.exp (2 * (tM : ℝ) * Real.log (M : ℝ)) := by
      have h1 : ((containerFamily M).card : ℝ) ≤ (M : ℝ) ^ (2 * tM) := by exact_mod_cast hcard_nat
      refine h1.trans (le_of_eq ?_)
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hMpos]
      congr 1; push_cast; ring
    refine hcard_exp.trans (Real.exp_le_exp.mpr ?_)
    have htM_le : (tM : ℝ) ≤ 2 * qM * Real.sqrt M := Nat.floor_le (by positivity)
    have hcube : (2 * (tM : ℝ) * Real.log (M : ℝ)) ^ 3 ≤
        (1024 * δ₀ ^ (-1 / 3 : ℝ) * (M : ℝ) ^ (5 / 12 : ℝ)) ^ 3 := by
      have hlhs : (2 * (tM : ℝ) * Real.log (M : ℝ)) ^ 3 ≤
          (64 * (144 / 5) * 16 ^ 4 : ℝ) * δ₀⁻¹ * (M : ℝ) ^ (5 / 4 : ℝ) := by
        have h1 : 2 * (tM : ℝ) * Real.log (M : ℝ) ≤ 4 * qM * Real.sqrt M * Real.log (M : ℝ) := by
          nlinarith [mul_le_mul_of_nonneg_right htM_le hlogM_pos.le]
        have hlog4 : (Real.log (M : ℝ)) ^ 4 ≤ 16 ^ 4 * (M : ℝ) ^ (1 / 4 : ℝ) := by
          calc
            (Real.log (M : ℝ)) ^ 4 ≤ (16 * (M : ℝ) ^ (1 / 16 : ℝ)) ^ 4 :=
              pow_le_pow_left₀ hlogM_pos.le hlogM_le 4
            _ = 16 ^ 4 * (M : ℝ) ^ (1 / 4 : ℝ) := by
              rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul hMpos.le]; norm_num
        have hMr : (M : ℝ) * (M : ℝ) ^ (1 / 4 : ℝ) = (M : ℝ) ^ (5 / 4 : ℝ) := by
          calc
            (M : ℝ) * (M : ℝ) ^ (1 / 4 : ℝ) = (M : ℝ) ^ (1 : ℝ) * (M : ℝ) ^ (1 / 4 : ℝ) := by
              rw [Real.rpow_one]
            _ = (M : ℝ) ^ (5 / 4 : ℝ) := by rw [← Real.rpow_add hMpos]; norm_num
        calc
          (2 * (tM : ℝ) * Real.log (M : ℝ)) ^ 3
            ≤ (4 * qM * Real.sqrt M * Real.log (M : ℝ)) ^ 3 :=
              pow_le_pow_left₀ (by positivity) h1 3
          _ = 64 * qM ^ 3 * (Real.sqrt M ^ 2 * Real.sqrt M) * (Real.log (M : ℝ)) ^ 3 := by ring
          _ = (64 * (144 / 5) : ℝ) * δ₀⁻¹ * (M : ℝ) * (Real.log (M : ℝ)) ^ 4 := by
              rw [hqM3, Real.sq_sqrt hMpos.le]; field
          _ ≤ (64 * (144 / 5) : ℝ) * δ₀⁻¹ * (M : ℝ) * (16 ^ 4 * (M : ℝ) ^ (1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog4 (by positivity)
          _ = (64 * (144 / 5) * 16 ^ 4 : ℝ) * δ₀⁻¹ * (M : ℝ) ^ (5 / 4 : ℝ) := by
              rw [← hMr]; ring
      have hrhs : (1024 * δ₀ ^ (-1 / 3 : ℝ) * (M : ℝ) ^ (5 / 12 : ℝ)) ^ 3 =
          (1024 ^ 3 : ℝ) * δ₀⁻¹ * (M : ℝ) ^ (5 / 4 : ℝ) := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast (δ₀ ^ _), ← Real.rpow_mul hδ.le,
          ← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul hMpos.le,
          show (-1 / 3 : ℝ) * (3 : ℕ) = (-1 : ℤ) by norm_num, Real.rpow_intCast, zpow_neg_one]
        norm_num
      rw [hrhs]
      refine hlhs.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity))
    exact le_of_pow_le_pow_left₀ (by decide) (by positivity) hcube

end Containers

/-! ### Section 6: Main Theorem and Disproof of Erdős Problem #530 (Part ii) -/

section Main

private lemma container_vs_percolation {M : ℕ} (hM : BigM M) :
    1024 * δ₀ ^ (-1 / 3 : ℝ) * (M : ℝ) ^ (5 / 12 : ℝ) ≤
      (δ₀ ^ 2 / 4096) * Real.sqrt M := by
  have hMpos : (0 : ℝ) < (M : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (nat_ge_of_N0 hM))
  have hδ : 0 < δ₀ := δ₀_pos
  have hτ : 0 < τ₀ := τ₀_pos
  have hη : 0 < η₀ := η₀_pos
  suffices h1 : (2 : ℝ) ^ (22 : ℤ) * δ₀ ^ (-7 / 3 : ℝ) ≤ (M : ℝ) ^ (1 / 12 : ℝ) by
    have hmul := mul_le_mul_of_nonneg_right h1
      (show 0 ≤ (δ₀ ^ 2 / 4096) * (M : ℝ) ^ (5 / 12 : ℝ) by positivity)
    have hlhs : (2 : ℝ) ^ (22 : ℤ) * δ₀ ^ (-7 / 3 : ℝ) *
        ((δ₀ ^ 2 / 4096) * (M : ℝ) ^ (5 / 12 : ℝ)) =
        1024 * δ₀ ^ (-1 / 3 : ℝ) * (M : ℝ) ^ (5 / 12 : ℝ) := by
      have hd : δ₀ ^ (-7 / 3 : ℝ) * δ₀ ^ (2 : ℕ) = δ₀ ^ (-1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hδ]; norm_num
      calc
        _ = ((2 : ℝ) ^ (22 : ℤ) / 4096) * (δ₀ ^ (-7 / 3 : ℝ) * δ₀ ^ (2 : ℕ)) *
            (M : ℝ) ^ (5 / 12 : ℝ) := by ring
        _ = 1024 * δ₀ ^ (-1 / 3 : ℝ) * (M : ℝ) ^ (5 / 12 : ℝ) := by rw [hd]; norm_num
    have hrhs : (M : ℝ) ^ (1 / 12 : ℝ) * ((δ₀ ^ 2 / 4096) * (M : ℝ) ^ (5 / 12 : ℝ)) =
        (δ₀ ^ 2 / 4096) * Real.sqrt M := by
      have hm : (M : ℝ) ^ (1 / 12 : ℝ) * (M : ℝ) ^ (5 / 12 : ℝ) = Real.sqrt M := by
        rw [← Real.rpow_add hMpos, Real.sqrt_eq_rpow]; norm_num
      calc
        _ = (δ₀ ^ 2 / 4096) * ((M : ℝ) ^ (1 / 12 : ℝ) * (M : ℝ) ^ (5 / 12 : ℝ)) := by ring
        _ = (δ₀ ^ 2 / 4096) * Real.sqrt M := by rw [hm]
    rwa [hlhs, hrhs] at hmul
  have h12 : ((2 : ℝ) ^ (22 : ℤ) * δ₀ ^ (-7 / 3 : ℝ)) ^ (12 : ℕ) ≤
      ((M : ℝ) ^ (1 / 12 : ℝ)) ^ (12 : ℕ) := by
    rw [mul_pow, ← zpow_natCast ((2 : ℝ) ^ (22 : ℤ)), ← zpow_mul,
      ← Real.rpow_natCast (δ₀ ^ _), ← Real.rpow_mul hδ.le,
      ← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul hMpos.le,
      show (-7 / 3 : ℝ) * (12 : ℕ) = (-28 : ℤ) by norm_num, Real.rpow_intCast,
      show (1 / 12 : ℝ) * (12 : ℕ) = 1 by norm_num, Real.rpow_one]
    exact cast_ge_pow_δ₀ hM (by norm_num) (by norm_num)
  exact le_of_pow_le_pow_left₀ (by decide) (by positivity) h12

private lemma exists_finset_Icc_int_max_sidon_lt (N : ℕ) (hN : BigM N) :
    ∃ A ⊆ Icc (1 : ℤ) (2 * (N : ℤ)), A.card = N ∧
      ∀ S ⊆ A, IsSidonInt S → (S.card : ℝ) < c₀ * Real.sqrt N := by
  classical
  have hNge : 1024 ≤ N := nat_ge_of_N0 hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hδ : 0 < δ₀ := δ₀_pos
  have hτ : 0 < τ₀ := τ₀_pos
  have hη : 0 < η₀ := η₀_pos
  have hδlt : δ₀ < 1 / 1000000 := δ₀_lt_inv_million
  set denom : ℝ := 1 - δ₀ - δ₀ ^ 2
  have hden_half : 1 / 2 < denom := by simp only [denom]; nlinarith
  have hden_lt1 : denom < 1 := by simp only [denom]; nlinarith
  set M : ℕ := ⌊(N : ℝ) / denom⌋₊
  have hM_le_div : (M : ℝ) ≤ (N : ℝ) / denom := Nat.floor_le (by positivity)
  have hM_gt_div : (N : ℝ) / denom - 1 < (M : ℝ) := by
    linarith [Nat.lt_floor_add_one ((N : ℝ) / denom)]
  have hN_le_M : N ≤ M := Nat.le_floor ((le_div_iff₀ (by linarith)).mpr (by nlinarith))
  have hM_le_2N : M ≤ 2 * N := by
    have : (M : ℝ) < 2 * (N : ℝ) :=
      lt_of_le_of_lt hM_le_div ((div_lt_iff₀ (by linarith)).mpr (by nlinarith))
    exact_mod_cast this.le
  have hM : BigM M := hN.mono hN_le_M
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  set k : ℕ := ⌈c₀ * Real.sqrt N⌉₊
  set k₀ : ℕ := ⌈(1 - τ₀) * Real.sqrt M⌉₊
  -- Step 1: k₀ ≤ k
  have hk₀_le_k : k₀ ≤ k := by
    have hpoly : 0 < (1 - δ₀ / 16) ^ 2 * denom - (1 - (5 / 8 : ℝ) * δ₀) ^ 2 := by
      have heq : (1 - δ₀ / 16) ^ 2 * denom - (1 - (5 / 8 : ℝ) * δ₀) ^ 2 =
          δ₀ * (1 / 8 - (323 / 256) * δ₀) + (δ₀ ^ 3 / 256) * (31 - δ₀) := by
        simp only [denom]; ring
      rw [heq]
      have : 0 < δ₀ ^ 3 := by positivity
      nlinarith
    have hsq : ((1 - τ₀) * Real.sqrt M) ^ 2 ≤ (c₀ * Real.sqrt N) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hMpos.le, Real.sq_sqrt hNpos.le, c₀_eq]
      unfold τ₀
      have hMN : (M : ℝ) * denom ≤ (N : ℝ) := (le_div_iff₀ (by linarith)).mp hM_le_div
      calc
        (1 - (5 / 8 : ℝ) * δ₀) ^ 2 * (M : ℝ)
          ≤ (1 - δ₀ / 16) ^ 2 * denom * (M : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) hMpos.le
        _ = (1 - δ₀ / 16) ^ 2 * ((M : ℝ) * denom) := by ring
        _ ≤ (1 - δ₀ / 16) ^ 2 * (N : ℝ) := mul_le_mul_of_nonneg_left hMN (sq_nonneg _)
    have hc₀_nn : 0 ≤ c₀ * Real.sqrt N :=
      mul_nonneg (by rw [c₀_eq]; linarith) (Real.sqrt_nonneg N)
    have hle : (1 - τ₀) * Real.sqrt M ≤ c₀ * Real.sqrt N :=
      le_of_pow_le_pow_left₀ (by decide) hc₀_nn hsq
    exact Nat.ceil_mono hle
  -- Step 2: percolation on [1, M]
  let Ω : Finset ℤ := Icc (1 : ℤ) (M : ℤ)
  have hΩ_card : Ω.card = M := by simp only [Ω, Int.card_Icc]; omega
  have hp0 : 0 ≤ 1 - δ₀ := by linarith
  have hp1 : 1 - δ₀ ≤ 1 := by linarith
  -- Bad_1: |A| < N
  have hBad1 : finProb Ω (1 - δ₀) (fun A ↦ A.card < N) < 1 / 4 := by
    have hδ2N : (4 : ℝ) ≤ δ₀ ^ 2 * (N : ℝ) := by
      have hn := cast_ge_pow_δ₀ hN (a := 2) (b := 2) (by norm_num) (by norm_num)
      calc
        (4 : ℝ) = δ₀ ^ 2 * ((2 : ℝ) ^ (2 : ℤ) * δ₀ ^ (-2 : ℤ)) := by
          have : δ₀ ^ (2 : ℕ) * δ₀ ^ (-2 : ℤ) = 1 := by
            rw [← zpow_natCast, ← zpow_add₀ hδ.ne']; simp
          calc
            (4 : ℝ) = 4 * (δ₀ ^ (2 : ℕ) * δ₀ ^ (-2 : ℤ)) := by rw [this, mul_one]
            _ = _ := by norm_num; ring
        _ ≤ δ₀ ^ 2 * (N : ℝ) := mul_le_mul_of_nonneg_left hn (by positivity)
    set R : ℝ := δ₀ ^ 2 * (N : ℝ) / 2
    have hR_pos : 0 < R := by positivity
    have hgap : (N : ℝ) ≤ (1 - δ₀) * (Ω.card : ℝ) - R := by
      rw [hΩ_card]
      have h1 : (1 - δ₀) * ((N : ℝ) / denom - 1) ≤ (1 - δ₀) * (M : ℝ) :=
        mul_le_mul_of_nonneg_left hM_gt_div.le hp0
      have h2 : (1 - δ₀) * ((N : ℝ) / denom) - (N : ℝ) = δ₀ ^ 2 / denom * (N : ℝ) := by
        have hne : denom ≠ 0 := by linarith
        field_simp [hne]; simp only [denom]; ring
      have h3 : δ₀ ^ 2 * (N : ℝ) ≤ δ₀ ^ 2 / denom * (N : ℝ) := by
        have : δ₀ ^ 2 ≤ δ₀ ^ 2 / denom :=
          (le_div_iff₀ (by linarith)).mpr (mul_le_of_le_one_right (sq_nonneg _) hden_lt1.le)
        exact mul_le_mul_of_nonneg_right this hNpos.le
      simp only [R]; linarith
    have hmono : finProb Ω (1 - δ₀) (fun A ↦ A.card < N) ≤
        finProb Ω (1 - δ₀) (fun A ↦ (A.card : ℝ) ≤ (1 - δ₀) * (Ω.card : ℝ) - R) :=
      finProb_mono hp0 hp1 fun A _ hlt ↦ (Nat.cast_le.mpr hlt.le).trans hgap
    have hcheb : finProb Ω (1 - δ₀) (fun A ↦ (A.card : ℝ) ≤ (1 - δ₀) * (M : ℝ) - R) ≤
        (M : ℝ) * (1 - δ₀) * δ₀ / R ^ 2 := by
      simpa only [hΩ_card, sub_sub_cancel] using finProb_chebyshev_lower (Ω := Ω) hp0 hp1 hR_pos
    rw [hΩ_card] at hmono
    have hquot : (M : ℝ) * (1 - δ₀) * δ₀ / R ^ 2 < 1 / 4 := by
      rw [div_lt_iff₀ (sq_pos_of_pos hR_pos)]
      have hM2N : (M : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hM_le_2N
      have hnum : (M : ℝ) * (1 - δ₀) * δ₀ < 2 * (N : ℝ) * δ₀ := by
        have h1 : (M : ℝ) * (1 - δ₀) < 2 * (N : ℝ) := by nlinarith
        nlinarith
      suffices hbig : 32 ≤ δ₀ ^ 3 * (N : ℝ) by
        simp only [R]
        have : 2 * (N : ℝ) * δ₀ ≤ (1 / 4 : ℝ) * (δ₀ ^ 2 * (N : ℝ) / 2) ^ 2 := by
          have := mul_le_mul_of_nonneg_right hbig (show 0 ≤ δ₀ * (N : ℝ) / 16 by positivity)
          linarith
        linarith
      have hn := cast_ge_pow_δ₀ hN (a := 5) (b := 3) (by norm_num) (by norm_num)
      calc
        (32 : ℝ) = δ₀ ^ 3 * ((2 : ℝ) ^ (5 : ℤ) * δ₀ ^ (-3 : ℤ)) := by
          have : δ₀ ^ (3 : ℕ) * δ₀ ^ (-3 : ℤ) = 1 := by
            rw [← zpow_natCast, ← zpow_add₀ hδ.ne']; simp
          calc
            (32 : ℝ) = 32 * (δ₀ ^ (3 : ℕ) * δ₀ ^ (-3 : ℤ)) := by rw [this, mul_one]
            _ = _ := by norm_num; ring
        _ ≤ δ₀ ^ 3 * (N : ℝ) := mul_le_mul_of_nonneg_left hn (by positivity)
    exact lt_of_le_of_lt (hmono.trans hcheb) hquot
  -- Bad_2: ∃ S₀ ⊆ A, k ≤ S₀.card ∧ IsSidonInt S₀
  have hBad2 : finProb Ω (1 - δ₀) (fun A ↦ ∃ S₀ ⊆ A, k ≤ S₀.card ∧ IsSidonInt S₀) < 1 / 4 := by
    obtain ⟨hC_props, hC_cov, hC_card⟩ := container_covering hM
    have hcov : finProb Ω (1 - δ₀) (fun A ↦ ∃ S₀ ⊆ A, k ≤ S₀.card ∧ IsSidonInt S₀) ≤
        finProb Ω (1 - δ₀) (fun A ↦ ∃ C ∈ containerFamily M, hasLargeSidon C k₀ A) := by
      refine finProb_mono hp0 hp1 fun A hAΩ ⟨S₀, hS₀A, hkS₀, hS₀sid⟩ ↦ ?_
      obtain ⟨S, hSS₀, hScard⟩ := exists_subset_card_eq (hk₀_le_k.trans hkS₀)
      have hSsid : IsSidonInt S := hS₀sid.subset hSS₀
      obtain ⟨C, hCmem, hSC⟩ := hC_cov S ((hSS₀.trans hS₀A).trans hAΩ) hSsid hScard
      exact ⟨C, hCmem, S, subset_inter (hSS₀.trans hS₀A) hSC, hScard.ge, hSsid⟩
    have hunion : finProb Ω (1 - δ₀) (fun A ↦ ∃ C ∈ containerFamily M, hasLargeSidon C k₀ A) ≤
        2 * Real.exp (-(δ₀ ^ 2 / 4096) * Real.sqrt M) := by
      calc
        _ ≤ ∑ C ∈ containerFamily M, finProb Ω (1 - δ₀) (hasLargeSidon C k₀) :=
            finProb_exists_le hp0 hp1 _ _
        _ ≤ ∑ _C ∈ containerFamily M, 2 * Real.exp (-(δ₀ ^ 2 / 2048) * Real.sqrt M) :=
            sum_le_sum fun C hC ↦
              single_container_percolation hM (hC_props C hC).1 (hC_props C hC).2
        _ = ((containerFamily M).card : ℝ) * (2 * Real.exp (-(δ₀ ^ 2 / 2048) * Real.sqrt M)) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ Real.exp (1024 * δ₀ ^ (-1 / 3 : ℝ) * (M : ℝ) ^ (5 / 12 : ℝ)) *
              (2 * Real.exp (-(δ₀ ^ 2 / 2048) * Real.sqrt M)) :=
            mul_le_mul_of_nonneg_right hC_card (by positivity)
        _ = 2 * Real.exp (1024 * δ₀ ^ (-1 / 3 : ℝ) * (M : ℝ) ^ (5 / 12 : ℝ) -
              (δ₀ ^ 2 / 2048) * Real.sqrt M) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ 2 * Real.exp (-(δ₀ ^ 2 / 4096) * Real.sqrt M) :=
            mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by linarith [container_vs_percolation hM])) (by norm_num)
    have htail_lt : 2 * Real.exp (-(δ₀ ^ 2 / 4096) * Real.sqrt M) < 1 / 4 := by
      have hge4 : (4 : ℝ) ≤ (δ₀ ^ 2 / 4096) * Real.sqrt M := by
        have hs := sqrt_ge_pow_δ₀ hM (a := 14) (b := 2) (by norm_num) (by norm_num)
        calc
          (4 : ℝ) = (δ₀ ^ 2 / 4096) * ((2 : ℝ) ^ (14 : ℤ) * δ₀ ^ (-2 : ℤ)) := by
            have : δ₀ ^ (2 : ℕ) * δ₀ ^ (-2 : ℤ) = 1 := by
              rw [← zpow_natCast, ← zpow_add₀ hδ.ne']; simp
            calc
              (4 : ℝ) = 4 * (δ₀ ^ (2 : ℕ) * δ₀ ^ (-2 : ℤ)) := by rw [this, mul_one]
              _ = _ := by norm_num; ring
          _ ≤ (δ₀ ^ 2 / 4096) * Real.sqrt M := mul_le_mul_of_nonneg_left hs (by positivity)
      have he4 : (16 : ℝ) ≤ Real.exp 4 := by
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc
          (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
          _ ≤ (Real.exp 1) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) he1 4
          _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      have hexp_lt : Real.exp (-4 : ℝ) < 1 / 8 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 4) (by norm_num)]; linarith
      have hexp_le : Real.exp (-(δ₀ ^ 2 / 4096) * Real.sqrt M) ≤ Real.exp (-4) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
    exact lt_of_le_of_lt (hcov.trans hunion) htail_lt
  obtain ⟨A, hAΩ, hnot1, hnot2⟩ :=
    finProb_exists_not_and_not hp0 hp1
      (P₁ := fun A ↦ A.card < N)
      (P₂ := fun A ↦ ∃ S₀ ⊆ A, k ≤ S₀.card ∧ IsSidonInt S₀)
      (by linarith only [hBad1, hBad2])
  push Not at hnot1 hnot2
  obtain ⟨AN, hANA, hANcard⟩ := exists_subset_card_eq hnot1
  refine ⟨AN, fun z hz ↦ ?_, hANcard, fun S hSAN hSsid ↦ ?_⟩
  · have hzI := mem_Icc.mp (hAΩ (hANA hz))
    exact mem_Icc.mpr ⟨hzI.1, by omega⟩
  · by_contra! hge
    have hk_le : k ≤ S.card := Nat.ceil_le.mpr hge
    exact hnot2 S (hSAN.trans hANA) hk_le hSsid

end Main

/-- **Explicit quantitative disproof of Erdős Problem #530 (Part ii)**: for every
`N ≥ 2^{29400300}`, there exists `A ⊆ {1, …, 2N}` of cardinality `N` such that every Sidon subset
`S ⊆ A` has cardinality strictly less than `(1 - 2^{-1050004}) √N`. -/
theorem exists_finset_Icc_max_sidon_lt (N : ℕ) (hN : 2 ^ 29400300 ≤ N) :
    ∃ A ⊆ Icc 1 (2 * N), A.card = N ∧
      ∀ S ⊆ A, IsSidon (S : Set ℕ) →
        (S.card : ℝ) < (1 - (2 : ℝ) ^ (-1050004 : ℤ)) * Real.sqrt N := by
  have hNb : BigM N := bigM_of_ge hN
  clear hN
  obtain ⟨AZ, hAZ_sub, hAZ_card, hAZ_sid⟩ := exists_finset_Icc_int_max_sidon_lt N hNb
  let A : Finset ℕ := AZ.image Int.toNat
  have hinj : Set.InjOn Int.toNat (AZ : Set ℤ) := by
    intro x hx y hy heq
    have hx1 := (mem_Icc.mp (hAZ_sub hx)).1
    have hy1 := (mem_Icc.mp (hAZ_sub hy)).1
    have := congr_arg (Nat.cast (R := ℤ)) heq
    rwa [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at this
  refine ⟨A, ?_, by rw [card_image_of_injOn hinj, hAZ_card], ?_⟩
  · intro m hm
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hm
    have hzI := mem_Icc.mp (hAZ_sub hz)
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro S hSA hSsid
    let SZ : Finset ℤ := S.image Nat.cast
    have hSZ_sub : SZ ⊆ AZ := by
      intro z hz
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hz
      obtain ⟨w, hw, hwm⟩ := mem_image.mp (hSA hm)
      have hw1 := (mem_Icc.mp (hAZ_sub hw)).1
      have hmw : (m : ℤ) = w := by rw [← hwm, Int.toNat_of_nonneg (by omega)]
      rwa [hmw]
    have hSZ_sid : IsSidonInt SZ := by
      intro a ha b hb c hc d hd hadd
      obtain ⟨a₀, ha₀, rfl⟩ := mem_image.mp ha
      obtain ⟨b₀, hb₀, rfl⟩ := mem_image.mp hb
      obtain ⟨c₀, hc₀, rfl⟩ := mem_image.mp hc
      obtain ⟨d₀, hd₀, rfl⟩ := mem_image.mp hd
      rcases hSsid a₀ ha₀ c₀ hc₀ b₀ hb₀ d₀ hd₀ (by exact_mod_cast hadd) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    have hSZ_card : SZ.card = S.card := card_image_of_injective _ Nat.cast_injective
    simpa only [hSZ_card, c₀] using hAZ_sid SZ hSZ_sub hSZ_sid

/-- Real-valued version of `exists_finset_Icc_max_sidon_lt`: for every `N ≥ 2^{29400300}`, there
exists an `N`-element `A : Finset ℝ` every Sidon subset of which has cardinality strictly less than
`(1 - 2^{-1050004}) √N`. -/
private lemma exists_finset_real_max_sidon_lt (N : ℕ) (hN : 2 ^ 29400300 ≤ N) :
    ∃ A : Finset ℝ, A.card = N ∧
      ∀ S ⊆ A, IsSidon (S : Set ℝ) →
        (S.card : ℝ) < (1 - (2 : ℝ) ^ (-1050004 : ℤ)) * Real.sqrt N := by
  obtain ⟨AN, _, hAN_card, hAN_sid⟩ := exists_finset_Icc_max_sidon_lt N hN
  refine ⟨AN.image Nat.cast, ?_, ?_⟩
  · rw [card_image_of_injective _ Nat.cast_injective, hAN_card]
  · intro SR hSR_sub hSR_sid
    let S : Finset ℕ := AN.filter fun m ↦ (m : ℝ) ∈ SR
    have hS_img : S.image (Nat.cast (R := ℝ)) = SR := by
      ext x; simp only [S, mem_image, mem_filter]
      refine ⟨fun ⟨m, ⟨_, hm⟩, heq⟩ ↦ heq ▸ hm, fun hx ↦ ?_⟩
      obtain ⟨m, hm, rfl⟩ := mem_image.mp (hSR_sub hx)
      exact ⟨m, ⟨hm, hx⟩, rfl⟩
    have hS_card : S.card = SR.card := by
      rw [← hS_img, card_image_of_injective _ Nat.cast_injective]
    have hS_sid : IsSidon (S : Set ℕ) := by
      intro a ha c' hc' b hb d hd hadd
      have haR : (a : ℝ) ∈ SR := (mem_filter.mp ha).2
      have hbR : (b : ℝ) ∈ SR := (mem_filter.mp hb).2
      have hcR : (c' : ℝ) ∈ SR := (mem_filter.mp hc').2
      have hdR : (d : ℝ) ∈ SR := (mem_filter.mp hd).2
      rcases hSR_sid a haR c' hcR b hbR d hdR (by exact_mod_cast hadd) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Nat.cast_injective h1, Nat.cast_injective h2⟩
      · exact Or.inr ⟨Nat.cast_injective h1, Nat.cast_injective h2⟩
    simpa only [hS_card] using hAN_sid S (filter_subset _ _) hS_sid

/-- Equivalence of `ell N` (`Nat.findGreatest`) and `sidonMinMax N` (`sSup`) for every `N : ℕ`. -/
theorem ell_eq_sidonMinMax (N : ℕ) : ell N = sidonMinMax N := by
  classical
  have hiff (S : Finset ℝ) : IsSidon (S : Set ℝ) ↔ IsSidonFinset S :=
    ⟨fun h a ha b hb c hc d hd heq ↦ h a ha c hc b hb d hd heq,
     fun h i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ heq ↦ h i₁ hi₁ i₂ hi₂ j₁ hj₁ j₂ hj₂ heq⟩
  have huiff (k : ℕ) : UniformSidonSubsetSize N k ↔
      (∀ A : Finset ℝ, A.card = N → ∃ S ⊆ A, S.card = k ∧ IsSidonFinset S) := by
    refine forall₂_congr fun A _ ↦
      ⟨fun ⟨S, hSA, hsid, hc⟩ ↦ ⟨S, hSA, hc, (hiff S).mp hsid⟩,
       fun ⟨S, hSA, hc, hsid⟩ ↦ ⟨S, hSA, (hiff S).mpr hsid, hc⟩⟩
  have h0 : UniformSidonSubsetSize N 0 := fun A _ ↦
    ⟨∅, empty_subset A, fun _ h ↦ by simp at h, card_empty⟩
  have hub : ∀ k, UniformSidonSubsetSize N k → k ≤ N := by
    intro k hk
    obtain ⟨S, hSA, _, hc⟩ := hk ((range N).image Nat.cast)
      (by rw [card_image_of_injective _ Nat.cast_injective, card_range])
    calc
      k = S.card := hc.symm
      _ ≤ ((range N).image (Nat.cast (R := ℝ))).card := card_le_card hSA
      _ = N := by rw [card_image_of_injective _ Nat.cast_injective, card_range]
  have hspec : UniformSidonSubsetSize N (ell N) := by
    simpa only [ell] using Nat.findGreatest_spec (Nat.zero_le N) h0
  have hmax : ∀ k, UniformSidonSubsetSize N k → k ≤ ell N := fun k hk ↦ by
    simpa only [ell] using Nat.le_findGreatest (hub k hk) hk
  unfold sidonMinMax
  refine le_antisymm ?_ ?_
  · exact le_csSup ⟨N, fun k hk ↦ hub k ((huiff k).mpr hk)⟩ ((huiff (ell N)).mp hspec)
  · exact csSup_le ⟨0, (huiff 0).mp h0⟩ fun k hk ↦ hmax k ((huiff k).mpr hk)

/-- For every `N ≥ 2^{29400300}`, `ell N < (1 - 2^{-1050004}) √N`. -/
theorem ell_lt (N : ℕ) (hN : 2 ^ 29400300 ≤ N) :
    (ell N : ℝ) < (1 - (2 : ℝ) ^ (-1050004 : ℤ)) * Real.sqrt N := by
  classical
  obtain ⟨AR, hAR_card, hAR_sid⟩ := exists_finset_real_max_sidon_lt N hN
  have h0 : UniformSidonSubsetSize N 0 := fun A _ ↦
    ⟨∅, empty_subset A, fun _ h ↦ by simp at h, card_empty⟩
  have hspec : UniformSidonSubsetSize N (ell N) := by
    simpa only [ell] using Nat.findGreatest_spec (Nat.zero_le N) h0
  obtain ⟨S, hSA, hSsid, hScard⟩ := hspec AR hAR_card
  simpa only [hScard] using hAR_sid S hSA hSsid

/-- For every `N ≥ 2^{29400300}`, `sidonMinMax N < (1 - 2^{-1050004}) √N`. -/
theorem sidonMinMax_lt (N : ℕ) (hN : 2 ^ 29400300 ≤ N) :
    (sidonMinMax N : ℝ) < (1 - (2 : ℝ) ^ (-1050004 : ℤ)) * Real.sqrt N := by
  rw [← ell_eq_sidonMinMax]
  exact ell_lt N hN

/-- **Disproof of Erdős Problem #530 (Part ii)**: `sidonMinMax N / √N` does not tend to `1` as
`N → ∞`. -/
theorem erdos_530_part2_false : ¬ Erdos530Part2 := by
  intro htend
  set c : ℝ := 1 - (2 : ℝ) ^ (-1050004 : ℤ)
  have hc_lt1 : c < 1 := by
    simp only [c]; linarith [show (0 : ℝ) < (2 : ℝ) ^ (-1050004 : ℤ) by positivity]
  have hev : ∀ᶠ N : ℕ in Filter.atTop, c < (sidonMinMax N : ℝ) / Real.sqrt N :=
    htend.eventually (Ioi_mem_nhds hc_lt1)
  obtain ⟨N, hN, hgt⟩ := (Filter.eventually_ge_atTop (2 ^ 29400300)).and hev |>.exists
  have hN1 : 1 ≤ N := le_trans (by decide) (bigM_of_ge hN).1
  have hsN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN1)
  have hlt : (sidonMinMax N : ℝ) / Real.sqrt N < c :=
    (div_lt_iff₀ hsN_pos).mpr (sidonMinMax_lt N hN)
  linarith

open scoped Asymptotics in
/-- **Disproof of `Erdos530.erdos_530.parts.ii`** (Riddell 1969; Erdős 1973, p. 120; Erdős 1980,
p. 109; Formal Conjectures `ErdosProblems/530.lean`): `ℓ(N)` is not asymptotically equivalent to
`√N` as `N → ∞`. -/
theorem erdos_530.parts.ii.false :
    ¬ ((fun N : ℕ => (ell N : ℝ)) ~[Filter.atTop] (fun N : ℕ => Real.sqrt N)) := by
  intro heq
  have hnz : ∀ᶠ N : ℕ in Filter.atTop, Real.sqrt N ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  have htend := (Asymptotics.isEquivalent_iff_tendsto_one hnz).mp heq
  simp_rw [ell_eq_sidonMinMax] at htend
  exact erdos_530_part2_false htend

/-- **Disproof of `Erdos530.erdos_530.variants.alon_erdos`** (Alon–Erdős 1985; Formal Conjectures
`ErdosProblems/530.lean`): one cannot cover every `N`-element subset of `ℝ` by `(1 + o(1)) √N`
Sidon subsets. -/
theorem erdos_530.variants.alon_erdos.false :
    ¬ (∃ K : ℕ → ℕ,
        (∀ N, UniformSidonCoverBound N (K N)) ∧
        ∀ ε > 0, ∀ᶠ N in Filter.atTop, (K N : ℝ) ≤ (1 + ε) * (N : ℝ).sqrt) := by
  rintro ⟨K, hcov, hasymp⟩
  set c : ℝ := 1 - (2 : ℝ) ^ (-1050004 : ℤ)
  have hc_pos : 0 < c := by
    have : c = c₀ := rfl
    rw [this, c₀_eq]; linarith [δ₀_lt_inv_million]
  have hc_lt1 : c < 1 := by
    simp only [c]; linarith [show (0 : ℝ) < (2 : ℝ) ^ (-1050004 : ℤ) by positivity]
  let ε : ℝ := (1 - c) / (2 * c)
  have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
  have hprod_lt1 : (1 + ε) * c < 1 := by
    have : (1 + ε) * c = (1 + c) / 2 := by simp only [ε]; field_simp; ring
    linarith
  obtain ⟨N, hN, hKN⟩ :=
    (Filter.eventually_ge_atTop (2 ^ 29400300)).and (hasymp ε hε_pos) |>.exists
  have hN1 : 1 ≤ N := le_trans (by decide) (bigM_of_ge hN).1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  obtain ⟨AR, hAR_card, hAR_sid⟩ := exists_finset_real_max_sidon_lt N hN
  obtain ⟨C, hC_le, hC_sid, hC_union⟩ := hcov N AR hAR_card
  have hN_le_sum : (N : ℝ) ≤ ∑ S ∈ C, (S.card : ℝ) := by
    have hnat : N ≤ ∑ S ∈ C, S.card := by
      rw [← hAR_card, ← hC_union]
      exact card_biUnion_le
    exact_mod_cast hnat
  have hsum_le : ∑ S ∈ C, (S.card : ℝ) ≤ (C.card : ℝ) * (c * Real.sqrt N) := by
    calc
      ∑ S ∈ C, (S.card : ℝ) ≤ ∑ _S ∈ C, c * Real.sqrt N :=
        sum_le_sum fun S hS ↦ (hAR_sid S (hC_sid S hS).1 (hC_sid S hS).2).le
      _ = (C.card : ℝ) * (c * Real.sqrt N) := by rw [sum_const, nsmul_eq_mul]
  have hCK : (C.card : ℝ) * (c * Real.sqrt N) < (N : ℝ) := by
    calc
      (C.card : ℝ) * (c * Real.sqrt N)
        ≤ (K N : ℝ) * (c * Real.sqrt N) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hC_le) (by positivity)
      _ ≤ ((1 + ε) * Real.sqrt N) * (c * Real.sqrt N) :=
          mul_le_mul_of_nonneg_right hKN (by positivity)
      _ = ((1 + ε) * c) * (Real.sqrt N * Real.sqrt N) := by ring
      _ = ((1 + ε) * c) * (N : ℝ) := by rw [Real.mul_self_sqrt hNpos.le]
      _ < 1 * (N : ℝ) := mul_lt_mul_of_pos_right hprod_lt1 hNpos
      _ = (N : ℝ) := one_mul _
  linarith






end Erdos530


theorem OMA.disproof : ¬ (type_of% @OMA.S_erdos_530.main) := by
  intro hmain
  set ε : ℝ := (2 : ℝ) ^ (-1050004 : ℤ)
  have hε : 0 < ε := by positivity
  have hev := (hmain ε hε).and (Filter.eventually_ge_atTop (2 ^ 29400300))
  rcases hev.exists with ⟨N, ⟨hlow, _⟩, hN⟩
  rcases Erdos530.exists_finset_Icc_max_sidon_lt N hN with ⟨A, _, hAcard, hAsidon⟩
  let Aℝ : Finset ℝ := A.map ⟨((↑) : ℕ → ℝ), Nat.cast_injective⟩
  have hAℝcard : Aℝ.card = N := by simpa [Aℝ] using hAcard
  rcases hlow Aℝ hAℝcard with ⟨Sℝ, hSℝsub, hSℝsidon, hSℝcard⟩
  let S : Finset ℕ := A.filter (fun m : ℕ => (m : ℝ) ∈ Sℝ)
  have hSmap : S.map ⟨((↑) : ℕ → ℝ), Nat.cast_injective⟩ = Sℝ := by
    ext x
    simp only [S, Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨m, ⟨_, hmS⟩, rfl⟩; exact hmS
    · intro hx
      have hxA : x ∈ Aℝ := hSℝsub hx
      simp only [Aℝ, Finset.mem_map, Function.Embedding.coeFn_mk] at hxA
      rcases hxA with ⟨m, hmA, rfl⟩
      exact ⟨m, ⟨hmA, hx⟩, rfl⟩
  have hScard : S.card = Sℝ.card := by
    simpa using congrArg Finset.card hSmap
  have hSsub : S ⊆ A := Finset.filter_subset _ _
  have hSsidon : IsSidon (S : Set ℕ) := by
    intro a ha c hc b hb d hd habcd
    have ha' : (a : ℝ) ∈ Sℝ := (Finset.mem_filter.mp ha).2
    have hb' : (b : ℝ) ∈ Sℝ := (Finset.mem_filter.mp hb).2
    have hc' : (c : ℝ) ∈ Sℝ := (Finset.mem_filter.mp hc).2
    have hd' : (d : ℝ) ∈ Sℝ := (Finset.mem_filter.mp hd).2
    have habcd' : (a : ℝ) + (b : ℝ) = (c : ℝ) + (d : ℝ) := by exact_mod_cast habcd
    rcases hSℝsidon (a : ℝ) ha' (b : ℝ) hb' (c : ℝ) hc' (d : ℝ) hd' habcd' with
      ⟨hac, hbd⟩ | ⟨had, hbc⟩
    · exact Or.inl ⟨Nat.cast_injective hac, Nat.cast_injective hbd⟩
    · exact Or.inr ⟨Nat.cast_injective had, Nat.cast_injective hbc⟩
  have hlt : (S.card : ℝ) < (1 - ε) * Real.sqrt N := hAsidon S hSsub hSsidon
  rw [hScard] at hlt
  linarith
