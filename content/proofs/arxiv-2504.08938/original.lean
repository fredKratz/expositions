-- SPDX-License-Identifier: Apache-2.0
-- Upstream statement: @romechenko, commit 66113df997c16ee5a4275e8507fecff4224a55fa.
-- Proof adapted from lefttosolve2/open-math-agents PR #166284 by @yohann-bearzi, Apache-2.0.

import OMAStatements.S_arxiv_2504_08938
import Mathlib

/-
Extremal mixed differences of first passage times.

The edges of the box {-2n,...,2n}^d have weights a or b, 0 < a < b. For a set S of k grid edges the mixed difference of
the passage time between x and y is the sum over T, a subset of S, of (-1)^(k - |T|) f(T), where f(T) is the passage time
when the edges of T have weight b, the edges of S minus T have weight a, and the other edges are given by the environment.
Theorem: for d at least 3 and k at least 2 the largest value of (mixed difference)/(b - a) is C(k-2, floor((k-1)/2)),
and the smallest value is minus this number.

Upper bound (it holds for every connected graph).
1. Pivot (pivot). Give all edges of S the weight a and let z be the endpoint of an edge of S which is nearest to x, at
   distance rho; let e = zq be such an edge. The distance from x to z is rho for all choices T (reach): a nearly
   shortest walk cannot use an edge of S, since it would reach an endpoint of this edge before, at cost at least rho. For
   T inside S - e, with D the distance for T + e, one gets f(T) = min(D(x,y), rho + a + D(q,y)) by looking at the last
   use of e. Hence f(T+e) - f(T) = max(0, D(x,y) - (rho + a + D(q,y))), and this number is at most b - a. So it is the
   integral over s in (0, b - a) of the indicator of the event U_s : rho + a + s + D(q,y) < D(x,y).
2. Competition (comp, good_comp). For fixed s the event U_s says that of two sources, q with delay rho + a + s and x with
   delay 0, the first one reaches y earlier. Every restriction of U_s to a subcube (some edges of S - e are fixed, the
   set R of the other ones is not empty) is monotone in at least one coordinate: give the edges of R the weight a and
   take the endpoint z' of an edge e' of R which is reached first by one of the sources. If it is reached first by x
   (ties included), a walk from q through z' is never better than the walk from x through z'; so a higher weight of e'
   can only help q, and U_s is increasing in e'. Otherwise U_s is decreasing in e'.
3. Combinatorics (chain_bound). Call a family P of subsets of an m-set good if every restriction to a subcube of positive
   dimension is monotone (increasing or decreasing) in at least one coordinate. Let alt(P) be the sum of (-1)^|T| over T
   in P. Let P_0 contain P_1 contain ... contain P_(l-1), all good, m = n + 1. Then the absolute value of the sum of
   (-1)^i alt(P_i) is at most W(n,l), the number of n-step walks with steps +1 and -1 which start at l and stay positive.
   Proof by induction on n: P_0 is monotone in some coordinate j. Let P_i^0, P_i^1 be the restrictions to the two halves.
   If P_0 is increasing in j, the chains P_0^1, P_0^0, P_1^0, ..., P_(l-1)^0 and P_1^1, ..., P_(l-1)^1 are nested, and
   the sum is the difference of their alternating sums, hence at most W(n-1,l+1) + W(n-1,l-1). If P_0 is decreasing in j,
   exchange the halves. For l = 1 this gives |alt(P)| <= W(n,1) = C(n, floor(n/2)) (W_eq, W_one).
4. With m = k - 1 = n + 1 the mixed difference is at most (b - a) C(k-2, floor((k-2)/2)) in absolute value (upper), and
   this binomial coefficient equals C(k-2, floor((k-1)/2)).

Lower bound (square_dist, env_dist, value_pos, value_neg). Let N = k and c = floor((k-1)/2).
5. Consider the square with corners x = (0,0) and y = (N,N) in the plane of the first two coordinates. All edges have
   weight b, except the four sides, which have weight a; but the first c + 1 edges of the left side have weight b. The
   special edges lie on the bottom side (and possibly the first edge of the left side is special too). If A edges of the
   bottom side and B edges of the left side have weight b, the passage time is 2Na + (b-a) min(A,B). The two paths along
   the sides give the upper bound. The lower bound comes from the potential a(X + Y) + (b-a) min(m, max(g(X), h(Y))),
   where m = min(A,B), and g(X), h(Y) count the heavy edges of the bottom side up to X and of the left side up to Y: along
   every edge it grows by at most the weight of the edge.
6. If all k special edges are on the bottom side, f(T) = const + (b-a) min(|T|, c+1), and two differences give
   the mixed difference -(b-a) (-1)^(k-2-c) C(k-2,c). If k - 1 special edges are on the bottom side and one is the first
   edge of the left side, one gets +(b-a) (-1)^(k-2-c) C(k-2,c). So both extreme values are attained, for all 0 < a < b.

Reference for the problem: I. Matic, R. Radoicic, D. Stefanica, Fourier levels and almost sure bounds on higher-order
derivatives in first-passage percolation, arXiv:2504.08938, Conjecture 1.4 (Edge Perturbation Conjecture). The source
proves the cases k = 2, 3, 4, the bound 2^(k-2) for all k, and shows by explicit environments that the conjectured values
are attained. The bound of steps 1 to 4 for all k is the part that was open there.

Credit: the Lean proof is by yohann-bearzi (Claude Opus 5.5 in Claude Code).
-/

namespace R3.FPP

open Finset

/-- Number of `n`-step walks from `l` that stay positive. -/
def W : ℕ → ℕ → ℕ
  | 0, 0 => 0
  | 0, _ + 1 => 1
  | _ + 1, 0 => 0
  | n + 1, l + 1 => W n (l + 2) + W n l

/-- Closed form of `W`. -/
def V (n l : ℕ) : ℕ :=
  ∑ i ∈ range (n + 1), if n ≤ 2 * i + l ∧ 2 * i + 1 ≤ n + l then n.choose i else 0

lemma V_succ (n l : ℕ) : V (n + 1) (l + 1) = V n (l + 2) + V n l := by
  unfold V
  rw [sum_range_succ' _ (n + 1)]
  have h1 : ∀ i ∈ range (n + 1),
      (if n + 1 ≤ 2 * (i + 1) + (l + 1) ∧ 2 * (i + 1) + 1 ≤ n + 1 + (l + 1)
        then (n + 1).choose (i + 1) else 0)
      = (if n ≤ 2 * i + l + 2 ∧ 2 * i + 1 ≤ n + l then n.choose i else 0)
        + (if n + 1 ≤ 2 * (i + 1) + (l + 1) ∧ 2 * (i + 1) + 1 ≤ n + 1 + (l + 1)
            then n.choose (i + 1) else 0) := by
    intro i _
    rw [Nat.choose_succ_succ]
    by_cases h : n ≤ 2 * i + l + 2 ∧ 2 * i + 1 ≤ n + l
    · rw [if_pos h, if_pos (by omega), if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega), if_neg (by omega)]
  rw [sum_congr rfl h1, sum_add_distrib]
  have h2 : (∑ i ∈ range (n + 1), if n + 1 ≤ 2 * (i + 1) + (l + 1) ∧ 2 * (i + 1) + 1 ≤ n + 1 + (l + 1)
            then n.choose (i + 1) else 0)
      + (if n + 1 ≤ 2 * 0 + (l + 1) ∧ 2 * 0 + 1 ≤ n + 1 + (l + 1) then (n + 1).choose 0 else 0)
      = ∑ i ∈ range (n + 1), if n + 1 ≤ 2 * i + (l + 1) ∧ 2 * i + 1 ≤ n + 1 + (l + 1)
            then n.choose i else 0 := by
    have := sum_range_succ' (fun i => if n + 1 ≤ 2 * i + (l + 1) ∧ 2 * i + 1 ≤ n + 1 + (l + 1)
            then n.choose i else 0) (n + 1)
    rw [Nat.choose_zero_right] at *
    rw [← this, sum_range_succ]
    simp
  rw [add_assoc, h2, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> omega

lemma W_eq (n : ℕ) : ∀ l, W n l = V n l := by
  induction n with
  | zero =>
    intro l
    cases l with
    | zero => simp [W, V]
    | succ l => simp [W, V]
  | succ n ih =>
    intro l
    cases l with
    | zero =>
      simp only [W, V]
      symm
      apply sum_eq_zero
      intro i _
      rw [if_neg (by omega)]
    | succ l => rw [V_succ, ← ih, ← ih, W]

lemma W_one (n : ℕ) : W n 1 = n.choose (n / 2) := by
  rw [W_eq, V, sum_eq_single (n / 2)]
  · rw [if_pos (by omega)]
  · intro i _ hi
    rw [if_neg (by omega)]
  · intro h
    exfalso
    apply h
    rw [mem_range]
    omega

/-! ### Alternating sums over a power set -/

section comb

variable {E : Type*} [DecidableEq E]

open Classical in
/-- Indicator of a predicate. -/
noncomputable def ind (P : Prop) : ℝ := if P then 1 else 0

lemma ind_true {P : Prop} (h : P) : ind P = 1 := by simp [ind, h]
lemma ind_false {P : Prop} (h : ¬ P) : ind P = 0 := by simp [ind, h]

/-- Signed sum of a set function over the subsets of `S`. -/
noncomputable def alt (S : Finset E) (f : Finset E → ℝ) : ℝ :=
  ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * f T

lemma alt_insert {S : Finset E} {j : E} (hj : j ∉ S) (f : Finset E → ℝ) :
    alt (insert j S) f = alt S f - alt S (fun T => f (insert j T)) := by
  unfold alt
  rw [sum_powerset_insert hj, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro T hT
  have : j ∉ T := fun h => hj (mem_powerset.1 hT h)
  rw [card_insert_of_notMem this, pow_succ]
  ring

/-- Every restriction to a subcube is monotone in some coordinate. -/
def Good (S : Finset E) (P : Finset E → Prop) : Prop :=
  ∀ R ⊆ S, R.Nonempty → ∀ B ⊆ S, Disjoint B R → ∃ e ∈ R,
    (∀ T ⊆ R.erase e, P (B ∪ T) → P (insert e (B ∪ T))) ∨
    (∀ T ⊆ R.erase e, P (insert e (B ∪ T)) → P (B ∪ T))

lemma Good.del {S : Finset E} {P : Finset E → Prop} (h : Good S P) (j : E) :
    Good (S.erase j) P := by
  intro R hR hne B hB hd
  exact h R (hR.trans (erase_subset _ _)) hne B (hB.trans (erase_subset _ _)) hd

lemma Good.con {S : Finset E} {P : Finset E → Prop} (h : Good S P) {j : E} (hj : j ∈ S) :
    Good (S.erase j) (fun T => P (insert j T)) := by
  intro R hR hne B hB hd
  have hjR : j ∉ R := fun hh => (mem_erase.1 (hR hh)).1 rfl
  obtain ⟨e, he, hor⟩ := h R (hR.trans (erase_subset _ _)) hne (insert j B)
    (insert_subset hj (hB.trans (erase_subset _ _))) (by
      rw [disjoint_insert_left]; exact ⟨hjR, hd⟩)
  refine ⟨e, he, ?_⟩
  rcases hor with hor | hor
  · left
    intro T hT hP
    have := hor T hT (by rw [insert_union]; exact hP)
    rw [insert_union, insert_comm] at this
    exact this
  · right
    intro T hT hP
    have := hor T hT (by rw [insert_union, insert_comm]; exact hP)
    rw [insert_union] at this
    exact this

lemma alt_bits (l : ℕ) : ∀ (b : ℕ → Prop), (∀ i, b (i + 1) → b i) →
    0 ≤ ∑ i ∈ range l, (-1 : ℝ) ^ i * ind (b i) ∧ ∑ i ∈ range l, (-1 : ℝ) ^ i * ind (b i) ≤ 1 ∧
      (¬ b 0 → ∑ i ∈ range l, (-1 : ℝ) ^ i * ind (b i) = 0) := by
  induction l with
  | zero => intro b _; simp
  | succ l ih =>
    intro b hb
    obtain ⟨h0, h1, h2⟩ := ih (fun i => b (i + 1)) (fun i => hb (i + 1))
    have key : ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * ind (b i)
        = ind (b 0) - ∑ i ∈ range l, (-1 : ℝ) ^ i * ind (b (i + 1)) := by
      rw [sum_range_succ', sub_eq_neg_add, ← sum_neg_distrib]
      simp only [pow_zero, one_mul]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [pow_succ]
      ring
    rw [key]
    by_cases hb0 : b 0
    · rw [ind_true hb0]
      refine ⟨by linarith, by linarith, fun h => absurd hb0 h⟩
    · rw [ind_false hb0, h2 (fun h => hb0 (hb 0 h))]
      simp

/-- The main combinatorial estimate. -/
theorem chain_bound (n : ℕ) : ∀ (S : Finset E), S.card = n + 1 →
    ∀ (P : ℕ → Finset E → Prop), (∀ i, Good S (P i)) → (∀ i, ∀ T ⊆ S, P (i + 1) T → P i T) →
    ∀ l, |∑ i ∈ range l, (-1 : ℝ) ^ i * alt S (fun T => ind (P i T))| ≤ W n l := by
  induction n with
  | zero =>
    intro S hS P hG hN l
    obtain ⟨e, rfl⟩ := card_eq_one.1 hS
    cases l with
    | zero => simp
    | succ l =>
      have hval : ∀ i, alt {e} (fun T => ind (P i T)) = ind (P i ∅) - ind (P i {e}) := by
        intro i
        have := alt_insert (S := (∅ : Finset E)) (j := e) (by simp) (fun T => ind (P i T))
        simpa [alt] using this
      obtain ⟨a0, a1, _⟩ := alt_bits (l + 1) (fun i => P i ∅) (fun i => hN i ∅ (by simp))
      obtain ⟨b0, b1, _⟩ := alt_bits (l + 1) (fun i => P i {e}) (fun i => hN i {e} (by simp))
      simp only [hval, mul_sub, sum_sub_distrib]
      rw [abs_le]
      have : ((W 0 (l + 1) : ℕ) : ℝ) = 1 := by simp [W]
      rw [this]
      constructor <;> linarith
  | succ n ih =>
    intro S hS P hG hN l
    cases l with
    | zero => simp
    | succ l =>
      have hne : S.Nonempty := card_pos.1 (by omega)
      obtain ⟨j, hj, hor⟩ := hG 0 S (subset_refl S) hne ∅ (by simp) (by simp)
      have hcard : (S.erase j).card = n + 1 := by rw [card_erase_of_mem hj]; omega
      have hjn : j ∉ S.erase j := notMem_erase j S
      have hsplit : ∀ i, alt S (fun T => ind (P i T))
          = alt (S.erase j) (fun T => ind (P i T)) - alt (S.erase j) (fun T => ind (P i (insert j T))) := by
        intro i
        have := alt_insert hjn (fun T => ind (P i T))
        rwa [insert_erase hj] at this
      set X : ℕ → ℝ := fun i => alt (S.erase j) (fun T => ind (P i T)) with hX
      set Y : ℕ → ℝ := fun i => alt (S.erase j) (fun T => ind (P i (insert j T))) with hY
      have hins : ∀ T ⊆ S.erase j, insert j T ⊆ S := fun T hT =>
        insert_subset hj (hT.trans (erase_subset _ _))
      have hsub : ∀ T ⊆ S.erase j, T ⊆ S := fun T hT => hT.trans (erase_subset _ _)
      have alg : ∀ Z : ℕ → ℝ, ∀ z : ℝ, ∑ i ∈ range (l + 2), (-1 : ℝ) ^ i * (Nat.casesOn i z Z : ℝ)
          = z - ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * Z i := by
        intro Z z
        rw [sum_range_succ', sub_eq_neg_add, ← sum_neg_distrib]
        simp only [pow_zero, one_mul]
        congr 1
        apply sum_congr rfl
        intro i _
        rw [pow_succ]
        ring
      have alg2 : ∀ Z : ℕ → ℝ, ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * Z i
          = Z 0 - ∑ i ∈ range l, (-1 : ℝ) ^ i * Z (i + 1) := by
        intro Z
        rw [sum_range_succ', sub_eq_neg_add, ← sum_neg_distrib]
        simp only [pow_zero, one_mul]
        congr 1
        apply sum_congr rfl
        intro i _
        rw [pow_succ]
        ring
      have htot : ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * alt S (fun T => ind (P i T))
          = ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * X i - ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * Y i := by
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro i _
        rw [hsplit i, mul_sub]
      have hW : ((W (n + 1) (l + 1) : ℕ) : ℝ) = (W n (l + 2) : ℝ) + (W n l : ℝ) := by
        rw [W]; push_cast; ring
      simp only [empty_union] at hor
      rcases hor with hup | hdn
      · -- P 0 increases in the coordinate j
        have hA := ih (S.erase j) hcard
          (fun i => Nat.casesOn i (fun T => P 0 (insert j T)) (fun k => P k))
          (by
            intro i
            cases i with
            | zero => exact (hG 0).con hj
            | succ i => exact (hG i).del j)
          (by
            intro i T hT
            cases i with
            | zero => exact hup T hT
            | succ i => exact hN i T (hsub T hT))
          (l + 2)
        have hB := ih (S.erase j) hcard (fun i T => P (i + 1) (insert j T))
          (fun i => (hG (i + 1)).con hj)
          (fun i T hT => hN (i + 1) (insert j T) (hins T hT)) l
        have hA' : ∑ i ∈ range (l + 2), (-1 : ℝ) ^ i * alt (S.erase j) (fun T => ind
            ((Nat.casesOn i (fun T => P 0 (insert j T)) (fun k => P k) : Finset E → Prop) T))
            = Y 0 - ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * X i := by
          rw [← alg X (Y 0)]
          apply sum_congr rfl
          intro i _
          cases i with
          | zero => rfl
          | succ i => rfl
        rw [hA'] at hA
        have hB' : ∑ i ∈ range l, (-1 : ℝ) ^ i * alt (S.erase j) (fun T => ind (P (i + 1) (insert j T)))
            = Y 0 - ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * Y i := by
          rw [alg2 Y]; ring
        rw [hB'] at hB
        rw [htot, hW]
        have : ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * X i - ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * Y i
            = (Y 0 - ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * Y i)
              - (Y 0 - ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * X i) := by ring
        rw [this]
        refine (abs_sub _ _).trans ?_
        linarith
      · have hA := ih (S.erase j) hcard
          (fun i => Nat.casesOn i (fun T => P 0 T) (fun k T => P k (insert j T)))
          (by
            intro i
            cases i with
            | zero => exact (hG 0).del j
            | succ i => exact (hG i).con hj)
          (by
            intro i T hT
            cases i with
            | zero => exact hdn T hT
            | succ i => exact hN i _ (hins T hT))
          (l + 2)
        have hB := ih (S.erase j) hcard (fun i T => P (i + 1) T)
          (fun i => (hG (i + 1)).del j)
          (fun i T hT => hN (i + 1) T (hsub T hT)) l
        have hA' : ∑ i ∈ range (l + 2), (-1 : ℝ) ^ i * alt (S.erase j) (fun T => ind
            ((Nat.casesOn i (fun T => P 0 T) (fun k T => P k (insert j T)) : Finset E → Prop) T))
            = X 0 - ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * Y i := by
          rw [← alg Y (X 0)]
          apply sum_congr rfl
          intro i _
          cases i with
          | zero => rfl
          | succ i => rfl
        rw [hA'] at hA
        have hB' : ∑ i ∈ range l, (-1 : ℝ) ^ i * alt (S.erase j) (fun T => ind (P (i + 1) T))
            = X 0 - ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * X i := by
          rw [alg2 X]; ring
        rw [hB'] at hB
        rw [htot, hW]
        have : ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * X i - ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * Y i
            = (X 0 - ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * Y i)
              - (X 0 - ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * X i) := by ring
        rw [this]
        refine (abs_sub _ _).trans ?_
        linarith

/-- A good family has a small signed sum. -/
theorem good_bound {n : ℕ} {S : Finset E} (hS : S.card = n + 1) {P : Finset E → Prop} (hP : Good S P) :
    |alt S (fun T => ind (P T))| ≤ n.choose (n / 2) := by
  have h := chain_bound n S hS (fun i => Nat.casesOn i P (fun _ _ => False))
    (by
      intro i
      cases i with
      | zero => exact hP
      | succ i =>
        intro R hR hne B hB hd
        obtain ⟨e, he⟩ := hne
        exact ⟨e, he, Or.inl (fun T hT h => h)⟩)
    (by
      intro i T hT h
      cases i with
      | zero => exact h.elim
      | succ i => exact h.elim) 1
  rw [W_one] at h
  simpa using h

end comb

section dist

variable {V : Type*} {G : SimpleGraph V}

/-- Total weight of a walk. -/
noncomputable def cost (w : Sym2 V → ℝ) {u v : V} (p : G.Walk u v) : ℝ := (p.edges.map w).sum

/-- Distance for the edge weights `w`. -/
noncomputable def dd (G : SimpleGraph V) (w : Sym2 V → ℝ) (u v : V) : ℝ := ⨅ p : G.Walk u v, cost w p

lemma cost_nonneg {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) {u v : V} (p : G.Walk u v) : 0 ≤ cost w p := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨e, _, rfl⟩ := List.mem_map.1 hx
  exact hw e

lemma cost_append (w : Sym2 V → ℝ) {u v z : V} (p : G.Walk u v) (q : G.Walk v z) :
    cost w (p.append q) = cost w p + cost w q := by
  simp [cost, SimpleGraph.Walk.edges_append]

lemma cost_cons (w : Sym2 V → ℝ) {u v z : V} (h : G.Adj u v) (q : G.Walk v z) :
    cost w (SimpleGraph.Walk.cons h q) = w s(u, v) + cost w q := by
  simp [cost]

lemma cost_mono {w w' : Sym2 V → ℝ} (hw : ∀ e, w e ≤ w' e) {u v : V} (p : G.Walk u v) :
    cost w p ≤ cost w' p := by
  unfold cost
  apply List.sum_le_sum
  intro e _
  exact hw e

lemma cost_congr {w w' : Sym2 V → ℝ} {u v : V} (p : G.Walk u v) (h : ∀ e ∈ p.edges, w e = w' e) :
    cost w p = cost w' p := by
  unfold cost
  rw [List.map_congr_left h]

lemma bdd {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) (u v : V) :
    BddBelow (Set.range fun p : G.Walk u v => cost w p) :=
  ⟨0, by rintro _ ⟨p, rfl⟩; exact cost_nonneg hw p⟩

lemma dd_le {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) {u v : V} (p : G.Walk u v) : dd G w u v ≤ cost w p :=
  ciInf_le (bdd hw u v) p

lemma le_dd (hG : G.Preconnected) {w : Sym2 V → ℝ} {u v : V} {r : ℝ} (h : ∀ p : G.Walk u v, r ≤ cost w p) :
    r ≤ dd G w u v := by
  have : Nonempty (G.Walk u v) := hG u v
  exact le_ciInf h

lemma exists_walk (hG : G.Preconnected) {w : Sym2 V → ℝ} {u v : V} {r : ℝ} (h : dd G w u v < r) :
    ∃ p : G.Walk u v, cost w p < r := by
  have : Nonempty (G.Walk u v) := hG u v
  exact exists_lt_of_ciInf_lt h

lemma dd_nonneg (hG : G.Preconnected) {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) (u v : V) : 0 ≤ dd G w u v :=
  le_dd hG (fun p => cost_nonneg hw p)

lemma dd_self {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) (u : V) : dd G w u u ≤ 0 := by
  have := dd_le hw (SimpleGraph.Walk.nil : G.Walk u u)
  simpa [cost] using this

lemma dd_edge {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) {u v : V} (h : G.Adj u v) :
    dd G w u v ≤ w s(u, v) := by
  have := dd_le hw (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)
  simpa [cost] using this

lemma dd_tri (hG : G.Preconnected) {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) (u v z : V) :
    dd G w u z ≤ dd G w u v + dd G w v z := by
  have : Nonempty (G.Walk u v) := hG u v
  have : Nonempty (G.Walk v z) := hG v z
  apply le_ciInf_add_ciInf
  intro p q
  rw [← cost_append]
  exact dd_le hw _

lemma dd_mono (hG : G.Preconnected) {w w' : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) (h : ∀ e, w e ≤ w' e) (u v : V) :
    dd G w u v ≤ dd G w' u v :=
  le_dd hG (fun p => (dd_le hw p).trans (cost_mono h p))

/-- A walk through `z` is at least as long as the two distances. -/
lemma through {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) {u v z : V} (p : G.Walk u v) (hz : z ∈ p.support) :
    dd G w u z + dd G w z v ≤ cost w p := by
  classical
  conv_rhs => rw [← p.take_spec hz]
  rw [cost_append]
  exact add_le_add (dd_le hw _) (dd_le hw _)

lemma split_edge (hG : G.Preconnected) {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) {e : Sym2 V} {u v : V} (p : G.Walk u v)
    (he : e ∈ p.edges) : ∃ z ∈ e, dd G w u z + w e ≤ cost w p := by
  induction p with
  | nil => simp at he
  | @cons u u' v h p ih =>
    rw [cost_cons]
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he
    · refine ⟨u, Sym2.mem_mk_left u u', ?_⟩
      have h1 := dd_self (G := G) hw u
      have h2 := cost_nonneg hw p
      linarith
    · obtain ⟨z, hz, hle⟩ := ih he
      refine ⟨z, hz, ?_⟩
      have h1 := dd_tri hG hw u u' z
      have h2 := dd_edge hw h
      linarith

/-- Splitting at the last use of an edge. -/
lemma split_last (hG : G.Preconnected) {w w' : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) (hw' : ∀ e, 0 ≤ w' e) {e : Sym2 V}
    (hag : ∀ f, f ≠ e → w f = w' f) {u v : V} (p : G.Walk u v)
    (he : e ∈ p.edges) : ∃ z z', e = s(z, z') ∧ dd G w u z + w e + dd G w' z' v ≤ cost w p := by
  induction p with
  | nil => simp at he
  | @cons u u' v h p ih =>
    rw [cost_cons]
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    by_cases hp : e ∈ p.edges
    · obtain ⟨z, z', hz, hle⟩ := ih hp
      refine ⟨z, z', hz, ?_⟩
      have h1 := dd_tri hG hw u u' z
      have h2 := dd_edge hw h
      linarith
    · rcases he with rfl | he
      · refine ⟨u, u', rfl, ?_⟩
        have h1 := dd_self (G := G) hw u
        have h2 : cost w p = cost w' p :=
          cost_congr p (fun f hf => hag f (fun h => hp (h ▸ hf)))
        have h3 := dd_le hw' p
        linarith
      · exact absurd he hp

variable [DecidableEq V]

/-- Weights: `b` on `T`, `a` on the rest of `S`, and `w0` elsewhere. -/
noncomputable def wt (S T : Finset (Sym2 V)) (w0 : Sym2 V → ℝ) (a b : ℝ) : Sym2 V → ℝ :=
  fun e => if e ∈ S then (if e ∈ T then b else a) else w0 e

lemma wt_nonneg {S T : Finset (Sym2 V)} {w0 : Sym2 V → ℝ} {a b : ℝ} (h0 : ∀ e, 0 ≤ w0 e) (ha : 0 < a)
    (hab : a ≤ b) (e : Sym2 V) : 0 ≤ wt S T w0 a b e := by
  unfold wt
  split_ifs
  · linarith
  · linarith
  · exact h0 e

lemma wt_mono {S T T' : Finset (Sym2 V)} {w0 : Sym2 V → ℝ} {a b : ℝ}
    (hab : a ≤ b) (h : T ⊆ T') (e : Sym2 V) : wt S T w0 a b e ≤ wt S T' w0 a b e := by
  unfold wt
  split_ifs with h1 h2 h3 h3
  · exact le_rfl
  · exact absurd (h h2) h3
  · exact hab
  · exact le_rfl
  · exact le_rfl

lemma wt_insert {S T : Finset (Sym2 V)} {w0 : Sym2 V → ℝ} {a b : ℝ} {e f : Sym2 V} (h : f ≠ e) :
    wt S T w0 a b f = wt S (insert e T) w0 a b f := by
  unfold wt
  simp [h]

/-- The minimal reaching cost does not depend on the weights of the special edges. -/
lemma reach (hG : G.Preconnected) {S : Finset (Sym2 V)} {w0 : Sym2 V → ℝ} {a b : ℝ} (h0 : ∀ e, 0 ≤ w0 e) (ha : 0 < a)
    (hab : a ≤ b) {x z : V} {c ρ : ℝ} (h1 : c + dd G (wt S ∅ w0 a b) x z ≤ ρ)
    (h2 : ∀ e ∈ S, ∀ u ∈ e, ρ ≤ c + dd G (wt S ∅ w0 a b) x u) (T : Finset (Sym2 V)) :
    c + dd G (wt S T w0 a b) x z ≤ ρ := by
  have hn : ∀ T e, 0 ≤ wt S T w0 a b e := fun T e => wt_nonneg h0 ha hab e
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨p, hp⟩ := exists_walk hG (w := wt S ∅ w0 a b) (u := x) (v := z)
    (r := dd G (wt S ∅ w0 a b) x z + min ε a) (by have := lt_min hε ha; linarith)
  have havoid : ∀ e ∈ p.edges, e ∉ S := by
    intro e he heS
    obtain ⟨u, hu, hle⟩ := split_edge hG (hn ∅) p he
    have hwe : wt S ∅ w0 a b e = a := by simp [wt, heS]
    have := h2 e heS u hu
    have := min_le_right ε a
    rw [hwe] at hle
    linarith
  have hc : cost (wt S T w0 a b) p = cost (wt S ∅ w0 a b) p := by
    apply cost_congr
    intro e he
    simp [wt, havoid e he]
  have h3 := dd_le (hn T) p
  have := min_le_left ε a
  linarith

/-- Competition of two sources: the outcome is monotone in the special edge which is reached first. -/
lemma comp (hG : G.Preconnected) {S : Finset (Sym2 V)} (hS : S.Nonempty) {w0 : Sym2 V → ℝ} {a b : ℝ} (h0 : ∀ e, 0 ≤ w0 e)
    (ha : 0 < a) (hab : a ≤ b) (x q y : V) (c : ℝ) : ∃ e ∈ S,
    (∀ T ⊆ S.erase e, c + dd G (wt S T w0 a b) q y < dd G (wt S T w0 a b) x y →
      c + dd G (wt S (insert e T) w0 a b) q y < dd G (wt S (insert e T) w0 a b) x y) ∨
    (∀ T ⊆ S.erase e, c + dd G (wt S (insert e T) w0 a b) q y < dd G (wt S (insert e T) w0 a b) x y →
      c + dd G (wt S T w0 a b) q y < dd G (wt S T w0 a b) x y) := by
  have hn : ∀ T e, 0 ≤ wt S T w0 a b e := fun T e => wt_nonneg h0 ha hab e
  set A : Finset V := S.biUnion (fun e => e.toFinset) with hA
  have hmemA : ∀ u, u ∈ A ↔ ∃ e ∈ S, u ∈ e := by
    intro u
    simp [hA]
  have hAne : A.Nonempty := by
    obtain ⟨e, he⟩ := hS
    induction e using Sym2.ind with
    | _ u v => exact ⟨u, (hmemA u).2 ⟨_, he, Sym2.mem_mk_left u v⟩⟩
  obtain ⟨z, hzA, hzmin⟩ := exists_min_image A
    (fun u => min (dd G (wt S ∅ w0 a b) x u) (c + dd G (wt S ∅ w0 a b) q u)) hAne
  obtain ⟨e, heS, hze⟩ := (hmemA z).1 hzA
  have hmin : ∀ f ∈ S, ∀ u ∈ f, min (dd G (wt S ∅ w0 a b) x z) (c + dd G (wt S ∅ w0 a b) q z)
      ≤ min (dd G (wt S ∅ w0 a b) x u) (c + dd G (wt S ∅ w0 a b) q u) :=
    fun f hf u hu => hzmin u ((hmemA u).2 ⟨f, hf, hu⟩)
  have hvis : ∀ {u v : V} (p : G.Walk u v), e ∈ p.edges → z ∈ p.support := by
    intro u v p hp
    exact p.mem_support_of_mem_edges hp hze
  refine ⟨e, heS, ?_⟩
  rcases le_or_gt (dd G (wt S ∅ w0 a b) x z) (c + dd G (wt S ∅ w0 a b) q z) with hD | hC
  · left
    rw [min_eq_left hD] at hmin
    have hr : ∀ T, dd G (wt S T w0 a b) x z ≤ dd G (wt S ∅ w0 a b) x z := by
      intro T
      have := reach hG h0 ha hab (S := S) (x := x) (z := z) (c := 0) (ρ := dd G (wt S ∅ w0 a b) x z)
        (by simp) (fun f hf u hu => by
          have := (hmin f hf u hu).trans (min_le_left _ _); simpa using this) T
      simpa using this
    intro T hT hU
    obtain ⟨p, hp⟩ := exists_walk hG (w := wt S T w0 a b) (u := q) (v := y)
      (r := dd G (wt S T w0 a b) x y - c) (by linarith)
    by_cases hep : e ∈ p.edges
    · exfalso
      have h1 := through (hn T) p (hvis p hep)
      have h2 := dd_mono hG (hn ∅) (wt_mono (S := S) (w0 := w0) hab (empty_subset T)) q z
      have h3 := dd_tri hG (hn T) x z y
      have h4 := hr T
      linarith
    · have h1 : cost (wt S T w0 a b) p = cost (wt S (insert e T) w0 a b) p :=
        cost_congr p (fun f hf => wt_insert (fun h => hep (h ▸ hf)))
      have h2 := dd_le (hn (insert e T)) p
      have h3 := dd_mono hG (hn T) (wt_mono (S := S) (w0 := w0) hab (subset_insert e T)) x y
      linarith
  · right
    rw [min_eq_right hC.le] at hmin
    have hr : ∀ T, c + dd G (wt S T w0 a b) q z ≤ c + dd G (wt S ∅ w0 a b) q z := by
      intro T
      exact reach hG h0 ha hab (S := S) (x := q) (z := z) (c := c) le_rfl
        (fun f hf u hu => (hmin f hf u hu).trans (min_le_right _ _)) T
    intro T hT hU
    set δ := dd G (wt S ∅ w0 a b) x z - (c + dd G (wt S ∅ w0 a b) q z) with hδ
    have hδ0 : 0 < δ := by linarith
    have hlow : min (dd G (wt S (insert e T) w0 a b) x y) (c + dd G (wt S T w0 a b) q y + δ)
        ≤ dd G (wt S T w0 a b) x y := by
      apply le_dd hG
      intro p
      by_cases hep : e ∈ p.edges
      · refine (min_le_right _ _).trans ?_
        have h1 := through (hn T) p (hvis p hep)
        have h2 := dd_mono hG (hn ∅) (wt_mono (S := S) (w0 := w0) hab (empty_subset T)) x z
        have h3 := dd_tri hG (hn T) q z y
        have h4 := hr T
        linarith
      · refine (min_le_left _ _).trans ?_
        have h1 : cost (wt S T w0 a b) p = cost (wt S (insert e T) w0 a b) p :=
          cost_congr p (fun f hf => wt_insert (fun h => hep (h ▸ hf)))
        rw [h1]
        exact dd_le (hn (insert e T)) p
    have h3 := dd_mono hG (hn T) (wt_mono (S := S) (w0 := w0) hab (subset_insert e T)) q y
    refine lt_of_lt_of_le (lt_min ?_ ?_) hlow
    · linarith
    · linarith

/-- The events of the competition form a good family. -/
lemma good_comp (hG : G.Preconnected) (S : Finset (Sym2 V)) {w0 : Sym2 V → ℝ} {a b : ℝ} (h0 : ∀ e, 0 ≤ w0 e)
    (ha : 0 < a) (hab : a ≤ b) (x q y : V) (c : ℝ) :
    Good S (fun T => c + dd G (wt S T w0 a b) q y < dd G (wt S T w0 a b) x y) := by
  intro R hR hne B hB hd
  have hw : ∀ T ⊆ R, wt S (B ∪ T) w0 a b = wt R T (wt S B w0 a b) a b := by
    intro T hT
    funext e
    unfold wt
    by_cases heR : e ∈ R
    · have heB : e ∉ B := fun h => (disjoint_left.1 hd h heR).elim
      simp [hR heR, heR, heB]
    · have heT : e ∉ T := fun h => heR (hT h)
      simp [heR, heT]
  obtain ⟨e, he, hor⟩ := comp hG hne (w0 := wt S B w0 a b) (wt_nonneg h0 ha hab) ha hab x q y c
  refine ⟨e, he, ?_⟩
  have hins : ∀ T ⊆ R.erase e, insert e T ⊆ R := fun T hT =>
    insert_subset he (hT.trans (erase_subset _ _))
  rcases hor with hor | hor
  · left
    intro T hT hP
    rw [← union_insert]
    rw [hw _ (hins T hT)]
    rw [hw _ (hT.trans (erase_subset _ _))] at hP
    exact hor T hT hP
  · right
    intro T hT hP
    rw [← union_insert] at hP
    rw [hw _ (hins T hT)] at hP
    rw [hw _ (hT.trans (erase_subset _ _))]
    exact hor T hT hP

/-- The pivot edge. -/
lemma pivot (hG : G.Preconnected) {S : Finset (Sym2 V)} (hS : S.Nonempty) (hSG : ∀ e ∈ S, e ∈ G.edgeSet) {w0 : Sym2 V → ℝ} {a b : ℝ}
    (h0 : ∀ e, 0 ≤ w0 e) (ha : 0 < a) (hab : a ≤ b) (x y : V) : ∃ e ∈ S, ∃ (q : V) (ρ : ℝ),
    ∀ T ⊆ S.erase e, dd G (wt S (insert e T) w0 a b) x y - dd G (wt S T w0 a b) x y
        = max 0 (dd G (wt S (insert e T) w0 a b) x y - (ρ + a + dd G (wt S (insert e T) w0 a b) q y)) ∧
      dd G (wt S (insert e T) w0 a b) x y - (ρ + a + dd G (wt S (insert e T) w0 a b) q y) ≤ b - a := by
  have hn : ∀ T e, 0 ≤ wt S T w0 a b e := fun T e => wt_nonneg h0 ha hab e
  set A : Finset V := S.biUnion (fun e => e.toFinset) with hA
  have hmemA : ∀ u, u ∈ A ↔ ∃ e ∈ S, u ∈ e := by
    intro u
    simp [hA]
  have hAne : A.Nonempty := by
    obtain ⟨e, he⟩ := hS
    induction e using Sym2.ind with
    | _ u v => exact ⟨u, (hmemA u).2 ⟨_, he, Sym2.mem_mk_left u v⟩⟩
  obtain ⟨z, hzA, hzmin⟩ := exists_min_image A (fun u => dd G (wt S ∅ w0 a b) x u) hAne
  obtain ⟨e, heS, hze⟩ := (hmemA z).1 hzA
  obtain ⟨q, rfl⟩ := Sym2.mem_iff_exists.1 hze
  have hadj : G.Adj z q := hSG _ heS
  have hmin : ∀ f ∈ S, ∀ u ∈ f, dd G (wt S ∅ w0 a b) x z ≤ dd G (wt S ∅ w0 a b) x u :=
    fun f hf u hu => hzmin u ((hmemA u).2 ⟨f, hf, hu⟩)
  have hr : ∀ T, dd G (wt S T w0 a b) x z = dd G (wt S ∅ w0 a b) x z := by
    intro T
    apply le_antisymm
    · have := reach hG h0 ha hab (S := S) (x := x) (z := z) (c := 0) (ρ := dd G (wt S ∅ w0 a b) x z)
        (by simp) (fun f hf u hu => by simpa using hmin f hf u hu) T
      simpa using this
    · exact dd_mono hG (hn ∅) (wt_mono (S := S) (w0 := w0) hab (empty_subset T)) x z
  refine ⟨s(z, q), heS, q, dd G (wt S ∅ w0 a b) x z, ?_⟩
  intro T hT
  set e : Sym2 V := s(z, q) with he
  have heT : e ∉ T := fun h => (mem_erase.1 (hT h)).1 rfl
  set w := wt S T w0 a b with hw
  set w' := wt S (insert e T) w0 a b with hw'
  have hww : ∀ f, w f ≤ w' f := wt_mono hab (subset_insert e T)
  have hag : ∀ f, f ≠ e → w f = w' f := fun f hf => wt_insert hf
  have hwe : w e = a := by simp [hw, wt, heS, heT]
  have hwe' : w' e = b := by simp [hw', wt, heS]
  have hα : dd G w x y ≤ dd G w' x y := dd_mono hG (hn T) hww x y
  have hβ : dd G w x y ≤ dd G (wt S ∅ w0 a b) x z + a + dd G w' q y := by
    have h1 := dd_tri hG (hn T) x z y
    have h2 := dd_tri hG (hn T) z q y
    have h3 : dd G w z q ≤ a := by
      have := dd_edge (hn T) hadj
      rw [← he] at this
      rwa [← hw, hwe] at this
    have h4 := dd_mono hG (hn T) hww q y
    have h5 := hr T
    linarith
  have hlow : min (dd G w' x y) (dd G (wt S ∅ w0 a b) x z + a + dd G w' q y) ≤ dd G w x y := by
    apply le_dd hG
    intro p
    by_cases hep : e ∈ p.edges
    · obtain ⟨u, u', huu, hle⟩ := split_last hG (hn T) (hn (insert e T)) hag p hep
      rw [← hw, hwe, ← hw'] at hle
      rw [he, Sym2.eq_iff] at huu
      rcases huu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine (min_le_right _ _).trans ?_
        have := hr T
        linarith
      · refine (min_le_left _ _).trans ?_
        have h1 := dd_mono hG (hn ∅) (wt_mono (S := S) (w0 := w0) hab (empty_subset T)) x q
        have h2 := hmin _ heS q (Sym2.mem_mk_right _ _)
        have h3 := dd_tri hG (hn (insert e T)) x z y
        have h4 := hr (insert e T)
        linarith
    · refine (min_le_left _ _).trans ?_
      have h1 : cost w p = cost w' p := cost_congr p (fun f hf => hag f (fun h => hep (h ▸ hf)))
      rw [h1]
      exact dd_le (hn (insert e T)) p
  have heq : dd G w x y = min (dd G w' x y) (dd G (wt S ∅ w0 a b) x z + a + dd G w' q y) :=
    le_antisymm (le_min hα hβ) hlow
  constructor
  · rw [heq]
    rcases le_total (dd G w' x y) (dd G (wt S ∅ w0 a b) x z + a + dd G w' q y) with h | h
    · rw [min_eq_left h, sub_self, max_eq_left (by linarith)]
    · rw [min_eq_right h, max_eq_right (by linarith)]
  · have h1 := dd_tri hG (hn (insert e T)) x z y
    have h2 := dd_tri hG (hn (insert e T)) z q y
    have h3 : dd G w' z q ≤ b := by
      have := dd_edge (hn (insert e T)) hadj
      rw [← he] at this
      rwa [← hw', hwe'] at this
    have h4 := hr (insert e T)
    linarith

end dist

section integral

lemma alt_congr {E : Type*} [DecidableEq E] {S : Finset E} {f g : Finset E → ℝ} (h : ∀ T ⊆ S, f T = g T) :
    alt S f = alt S g :=
  sum_congr rfl (fun T hT => by rw [h T (mem_powerset.1 hT)])

lemma ind_congr {P Q : Prop} (h : P ↔ Q) : ind P = ind Q := by rw [propext h]

lemma ind_integrable (z u v : ℝ) : IntervalIntegrable (fun s => ind (s < z)) MeasureTheory.volume u v := by
  apply Antitone.intervalIntegrable
  intro s t hst
  by_cases ht : t < z
  · simp only [ind_true ht, ind_true (lt_of_le_of_lt hst ht), le_refl]
  · simp only [ind_false ht]
    by_cases hs : s < z
    · simp [ind_true hs]
    · simp [ind_false hs]

lemma integral_ind {z h : ℝ} (hh : 0 ≤ h) (hz : z ≤ h) : ∫ s in (0 : ℝ)..h, ind (s < z) = max 0 z := by
  rw [intervalIntegral.integral_of_le hh]
  have h1 : (fun s : ℝ => ind (s < z)) = (Set.Iio z).indicator (fun _ => (1 : ℝ)) := by
    funext s
    by_cases hs : s < z
    · rw [ind_true hs, Set.indicator_of_mem (by exact hs)]
    · rw [ind_false hs, Set.indicator_of_notMem (by exact hs)]
  rw [h1, MeasureTheory.setIntegral_indicator measurableSet_Iio, MeasureTheory.setIntegral_const]
  have h2 : Set.Ioc (0 : ℝ) h ∩ Set.Iio z = Set.Ioo 0 z := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]
    constructor
    · rintro ⟨⟨h3, _⟩, h4⟩
      exact ⟨h3, h4⟩
    · rintro ⟨h3, h4⟩
      exact ⟨⟨h3, by linarith⟩, h4⟩
  rw [h2, Real.volume_real_Ioo, sub_zero, smul_eq_mul, mul_one, max_comm]

variable {V : Type*} {G : SimpleGraph V} [DecidableEq V]

/-- The upper bound for the mixed difference of a distance function. -/
theorem upper (hG : G.Preconnected) {n : ℕ} {S : Finset (Sym2 V)} (hS : S.card = n + 2)
    (hSG : ∀ e ∈ S, e ∈ G.edgeSet) {w0 : Sym2 V → ℝ} {a b : ℝ} (h0 : ∀ e, 0 ≤ w0 e) (ha : 0 < a)
    (hab : a ≤ b) (x y : V) :
    |∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * dd G (wt S T w0 a b) x y|
      ≤ (b - a) * (n.choose (n / 2) : ℕ) := by
  have hne : S.Nonempty := card_pos.1 (by omega)
  obtain ⟨e, heS, q, ρ, hp⟩ := pivot hG hne hSG h0 ha hab x y
  have heS' : e ∉ S.erase e := notMem_erase e S
  have hcard : (S.erase e).card = n + 1 := by rw [card_erase_of_mem heS]; omega
  set z : Finset (Sym2 V) → ℝ := fun T => dd G (wt S (insert e T) w0 a b) x y
    - (ρ + a + dd G (wt S (insert e T) w0 a b) q y) with hz
  have hsum : ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * dd G (wt S T w0 a b) x y
      = (-1 : ℝ) ^ (n + 1) * alt (S.erase e) (fun T => max 0 (z T)) := by
    conv_lhs => rw [← insert_erase heS]
    rw [sum_powerset_insert heS', insert_erase heS, ← sum_add_distrib, alt, mul_sum]
    apply sum_congr rfl
    intro T hT
    have hTS := mem_powerset.1 hT
    have heT : e ∉ T := fun h => heS' (hTS h)
    have htc : T.card ≤ n + 1 := hcard ▸ card_le_card hTS
    rw [card_insert_of_notMem heT, hS, ← (hp T hTS).1]
    have e1 : n + 2 - T.card = (n + 1 - T.card) + 1 := by omega
    have e2 : n + 2 - (T.card + 1) = n + 1 - T.card := by omega
    have e3 : (-1 : ℝ) ^ (n + 1) * (-1) ^ T.card = (-1) ^ (n + 1 - T.card) := by
      have : n + 1 = (n + 1 - T.card) + T.card := by omega
      conv_lhs => rw [this, pow_add, mul_assoc, ← mul_pow]
      simp
    rw [e1, e2, pow_succ, ← mul_assoc, e3]
    ring
  have hh : 0 ≤ b - a := by linarith
  have hint : alt (S.erase e) (fun T => max 0 (z T))
      = ∫ s in (0 : ℝ)..(b - a), alt (S.erase e) (fun T => ind (s < z T)) := by
    unfold alt
    rw [intervalIntegral.integral_finsetSum]
    · apply sum_congr rfl
      intro T hT
      rw [intervalIntegral.integral_const_mul, integral_ind hh (hp T (mem_powerset.1 hT)).2]
    · intro T _
      exact (ind_integrable _ _ _).const_mul _
  set w1 : Sym2 V → ℝ := fun f => if f = e then b else w0 f with hw1
  have h1 : ∀ f, 0 ≤ w1 f := by
    intro f
    simp only [hw1]
    split_ifs
    · linarith
    · exact h0 f
  have hwt : ∀ T ⊆ S.erase e, wt S (insert e T) w0 a b = wt (S.erase e) T w1 a b := by
    intro T hT
    funext f
    unfold wt
    by_cases hf : f = e
    · subst hf
      simp [heS, hw1]
    · simp [hf, hw1]
  have hpt : ∀ s : ℝ, |alt (S.erase e) (fun T => ind (s < z T))| ≤ (n.choose (n / 2) : ℕ) := by
    intro s
    have hgood := good_comp hG (S.erase e) h1 ha hab x q y (ρ + a + s)
    have := good_bound hcard hgood
    rw [alt_congr (g := fun T => ind (ρ + a + s + dd G (wt (S.erase e) T w1 a b) q y
      < dd G (wt (S.erase e) T w1 a b) x y))]
    · exact this
    · intro T hT
      apply ind_congr
      simp only [hz]
      rw [hwt T hT]
      constructor <;> intro h <;> linarith
  rw [hsum, hint, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := b - a)
    (f := fun s => alt (S.erase e) (fun T => ind (s < z T))) (C := (n.choose (n / 2) : ℕ))
    (fun s _ => by rw [Real.norm_eq_abs]; exact hpt s)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hh] at this
  linarith

end integral

abbrev Box (d n : ℕ) :=
  {x : Fin d → ℤ // ∀ i, (x i).natAbs ≤ 2 * n}

abbrev Edge (d n : ℕ) := Sym2 (Box d n)

def adjacent {d n : ℕ} (x y : Box d n) : Prop :=
  (∑ i : Fin d, (x.val i - y.val i).natAbs) = 1

def isGridEdge {d n : ℕ} (e : Edge d n) : Prop :=
  ∃ x y : Box d n, adjacent x y ∧ e = s(x, y)

noncomputable def passageTime {d n : ℕ} (a b : ℝ)
    (ω : Edge d n → Bool) (x y : Box d n) : ℝ :=
  sInf {t : ℝ | ∃ p : List (Box d n), p.head? = some x ∧ p.getLast? = some y ∧
    p.Nodup ∧ p.IsChain adjacent ∧
    t = ((p.zip p.tail).map fun uv => if ω (s(uv.1, uv.2)) then b else a).sum}

noncomputable def mixedDifference {d n : ℕ} (a b : ℝ)
    (x y : Box d n) (S : Finset (Edge d n)) (ω : Edge d n → Bool) : ℝ := by
  classical
  exact ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) *
    passageTime a b (fun e => if e ∈ S then decide (e ∈ T) else ω e) x y

def normalizedValues (d k : ℕ) (a b : ℝ) : Set ℝ :=
  {r | ∃ (n : ℕ) (x y : Box d n) (S : Finset (Edge d n)) (ω : Edge d n → Bool),
    0 < n ∧ x ≠ y ∧ S.card = k ∧ (∀ e ∈ S, isGridEdge e) ∧
      r = mixedDifference a b x y S ω / (b - a)}

lemma adjacent_symm {d n : ℕ} {x y : Box d n} (h : adjacent x y) : adjacent y x := by
  unfold adjacent at *
  rw [← h]
  apply sum_congr rfl
  intro i _
  omega

/-- The grid graph of the box. -/
def grid (d n : ℕ) : SimpleGraph (Box d n) where
  Adj := adjacent
  symm := ⟨fun _ _ h => adjacent_symm h⟩
  loopless := ⟨fun x h => by simp [adjacent] at h⟩

lemma grid_adj {d n : ℕ} {x y : Box d n} : (grid d n).Adj x y ↔ adjacent x y := Iff.rfl

def origin (d n : ℕ) : Box d n := ⟨fun _ => 0, fun _ => by simp⟩

lemma reach_origin {d n : ℕ} (N : ℕ) : ∀ u : Box d n, (∑ i, (u.val i).natAbs) = N →
    (grid d n).Reachable u (origin d n) := by
  induction N with
  | zero =>
    intro u hu
    have : u = origin d n := by
      apply Subtype.ext
      funext i
      have := (sum_eq_zero_iff.1 hu) i (mem_univ i)
      simpa [origin] using this
    rw [this]
  | succ N ih =>
    intro u hu
    have hex : ∃ i, u.val i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      simp [hcon] at hu
    obtain ⟨i, hi⟩ := hex
    set z : ℤ := u.val i - (u.val i).sign with hz
    have hsgn : (u.val i).sign = 1 ∧ 0 < u.val i ∨ (u.val i).sign = -1 ∧ u.val i < 0 := by
      rcases lt_trichotomy (u.val i) 0 with h | h | h
      · right; exact ⟨Int.sign_eq_neg_one_of_neg h, h⟩
      · exact absurd h hi
      · left; exact ⟨Int.sign_eq_one_of_pos h, h⟩
    have hzb : z.natAbs + 1 = (u.val i).natAbs := by
      rcases hsgn with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [hz, h1] <;> omega
    have hzd : (u.val i - z).natAbs = 1 := by
      rcases hsgn with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [hz, h1] <;> omega
    let v : Box d n := ⟨Function.update u.val i z, by
      intro j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        have := u.2 j
        omega
      · rw [Function.update_of_ne hj]
        exact u.2 j⟩
    have hadj : adjacent u v := by
      unfold adjacent
      rw [sum_eq_single i]
      · simpa [v] using hzd
      · intro j _ hj
        simp [v, Function.update_of_ne hj]
      · intro h
        exact absurd (mem_univ i) h
    have hv : (∑ j, (v.val j).natAbs) = N := by
      have h1 := add_sum_erase univ (fun j => (u.val j).natAbs) (mem_univ i)
      have h2 := add_sum_erase univ (fun j => (v.val j).natAbs) (mem_univ i)
      have h3 : ∑ j ∈ univ.erase i, (v.val j).natAbs = ∑ j ∈ univ.erase i, (u.val j).natAbs := by
        apply sum_congr rfl
        intro j hj
        simp [v, Function.update_of_ne (ne_of_mem_erase hj)]
      have h4 : (v.val i).natAbs = z.natAbs := by simp [v]
      omega
    have : (grid d n).Adj u v := hadj
    exact this.reachable.trans (ih v hv)

lemma grid_preconnected (d n : ℕ) : (grid d n).Preconnected := fun u v =>
  (reach_origin _ u rfl).trans (reach_origin _ v rfl).symm

/-- Loop erasure. -/
lemma exists_path {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) {u v : V}
    (p : G.Walk u v) : ∃ q : G.Walk u v, q.IsPath ∧ cost w q ≤ cost w p := by
  classical
  induction p with
  | nil => exact ⟨SimpleGraph.Walk.nil, by simp, le_rfl⟩
  | @cons u u' v h p ih =>
    obtain ⟨q, hq, hle⟩ := ih
    rw [cost_cons]
    by_cases hu : u ∈ q.support
    · refine ⟨q.dropUntil u hu, hq.dropUntil hu, ?_⟩
      have h1 : cost w q = cost w (q.takeUntil u hu) + cost w (q.dropUntil u hu) := by
        conv_lhs => rw [← q.take_spec hu]
        rw [cost_append]
      have h2 := cost_nonneg hw (q.takeUntil u hu)
      have h3 := hw s(u, u')
      linarith
    · refine ⟨SimpleGraph.Walk.cons h q, ?_, ?_⟩
      · rw [SimpleGraph.Walk.cons_isPath_iff]
        exact ⟨hq, hu⟩
      · rw [cost_cons]
        linarith

lemma cost_zip {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ℝ) {u v : V} (p : G.Walk u v) :
    cost w p = ((p.support.zip p.support.tail).map fun uv => w s(uv.1, uv.2)).sum := by
  unfold cost
  rw [SimpleGraph.Walk.edges_eq_zipWith_support, List.map_zipWith, List.zip_eq_zipWith, List.map_zipWith]

lemma passageTime_eq {d n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b) (ω : Edge d n → Bool) (x y : Box d n) :
    passageTime a b ω x y = dd (grid d n) (fun e => if ω e then b else a) x y := by
  have hw : ∀ e, 0 ≤ (fun e : Edge d n => if ω e then b else a) e := by
    intro e
    dsimp only
    split_ifs <;> linarith
  apply le_antisymm
  · apply le_dd (grid_preconnected d n)
    intro p
    obtain ⟨q, hq, hle⟩ := exists_path hw p
    refine le_trans (csInf_le ?_ ?_) hle
    · refine ⟨0, ?_⟩
      rintro t ⟨l, _, _, _, _, rfl⟩
      apply List.sum_nonneg
      intro z hz
      obtain ⟨uv, _, rfl⟩ := List.mem_map.1 hz
      exact hw s(uv.1, uv.2)
    · refine ⟨q.support, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← SimpleGraph.Walk.cons_tail_support]
        rfl
      · rw [List.getLast?_eq_some_getLast q.support_ne_nil, SimpleGraph.Walk.getLast_support]
      · exact hq.support_nodup
      · exact q.isChain_adj_support
      · exact cost_zip _ q
  · apply le_csInf
    · obtain ⟨p⟩ := grid_preconnected d n x y
      obtain ⟨q, hq, _⟩ := exists_path hw p
      refine ⟨_, q.support, ?_, ?_, ?_, ?_, rfl⟩
      · rw [← SimpleGraph.Walk.cons_tail_support]
        rfl
      · rw [List.getLast?_eq_some_getLast q.support_ne_nil, SimpleGraph.Walk.getLast_support]
      · exact hq.support_nodup
      · exact q.isChain_adj_support
    · rintro t ⟨l, h1, h2, _, h4, rfl⟩
      cases l with
      | nil => simp at h1
      | cons u l =>
        have hu : u = x := by simpa using h1
        subst hu
        have hl : (u :: l).getLast (List.cons_ne_nil u l) = y := by
          rw [List.getLast?_eq_some_getLast (List.cons_ne_nil u l)] at h2
          exact Option.some.inj h2
        subst hl
        have h4' : List.IsChain (grid d n).Adj (u :: l) := h4
        have h5 := dd_le hw (SimpleGraph.Walk.ofSupport (u :: l) (List.cons_ne_nil u l) h4')
        rw [cost_zip, SimpleGraph.Walk.support_ofSupport] at h5
        exact h5

lemma passageTime_wt {d n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b) (ω : Edge d n → Bool) (x y : Box d n)
    (S T : Finset (Edge d n)) :
    passageTime a b (fun e => if e ∈ S then decide (e ∈ T) else ω e) x y
      = dd (grid d n) (wt S T (fun e => if ω e then b else a) a b) x y := by
  rw [passageTime_eq ha hab]
  congr 1
  funext e
  unfold wt
  by_cases h1 : e ∈ S <;> by_cases h2 : e ∈ T <;> simp [h1, h2]

lemma mixed_eq {d n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b) (ω : Edge d n → Bool) (x y : Box d n)
    (S : Finset (Edge d n)) :
    mixedDifference a b x y S ω = ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) *
      dd (grid d n) (wt S T (fun e => if ω e then b else a) a b) x y := by
  unfold mixedDifference
  apply sum_congr rfl
  intro T _
  rw [← passageTime_wt ha hab]

/-- Upper bound for all normalized values. -/
theorem normalized_le {d k : ℕ} (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a) (hab : a < b) {r : ℝ}
    (hr : r ∈ normalizedValues d k a b) : |r| ≤ ((k - 2).choose ((k - 1) / 2) : ℕ) := by
  obtain ⟨n, x, y, S, ω, _, _, hcard, hS, rfl⟩ := hr
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [mixed_eq ha hab]
  have h := upper (grid_preconnected d n) hcard (w0 := fun e => if ω e then b else a) (a := a) (b := b)
    (by
      intro e he
      obtain ⟨u, v, huv, rfl⟩ := hS e he
      exact huv)
    (by intro e; split_ifs <;> linarith) ha hab.le x y
  have hba : 0 < b - a := by linarith
  rw [abs_div, abs_of_pos hba, div_le_iff₀ hba]
  have hc : (m + 2 - 2).choose ((m + 2 - 1) / 2) = m.choose (m / 2) := by
    have e1 : m + 2 - 2 = m := by omega
    have e2 : m + 2 - 1 = m + 1 := by omega
    rw [e1, e2]
    apply Nat.choose_symm_of_eq_add
    omega
  rw [hc]
  exact h.trans (le_of_eq (mul_comm _ _))

section square

variable {d N : ℕ}

/-- The lattice point `(i, j, 0, ..., 0)`. -/
def pt (d N : ℕ) (i j : ℕ) : Box d N :=
  ⟨fun t => if t.val = 0 then ((min i (2 * N) : ℕ) : ℤ)
    else if t.val = 1 then ((min j (2 * N) : ℕ) : ℤ) else 0, by
    intro t
    dsimp only
    split_ifs <;> omega⟩

/-- First coordinate. -/
def cX (hd : 2 ≤ d) (v : Box d N) : ℤ := v.val ⟨0, by omega⟩
/-- Second coordinate. -/
def cY (hd : 2 ≤ d) (v : Box d N) : ℤ := v.val ⟨1, by omega⟩

lemma cX_pt (hd : 2 ≤ d) {i j : ℕ} (hi : i ≤ 2 * N) : cX hd (pt d N i j) = i := by
  simp [cX, pt, hi]

lemma cY_pt (hd : 2 ≤ d) {i j : ℕ} (hj : j ≤ 2 * N) : cY hd (pt d N i j) = j := by
  simp [cY, pt, hj]

lemma adj_coord (hd : 2 ≤ d) {u v : Box d N} (h : adjacent u v) :
    (cX hd u - cX hd v).natAbs + (cY hd u - cY hd v).natAbs ≤ 1 := by
  have h1 : ∑ t ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin d)), (u.val t - v.val t).natAbs
      ≤ ∑ t, (u.val t - v.val t).natAbs :=
    sum_le_sum_of_subset (subset_univ _)
  rw [sum_pair (by simp [Fin.ext_iff])] at h1
  unfold adjacent at h
  rw [h] at h1
  exact h1

lemma adj_right (hd : 2 ≤ d) {i j : ℕ} (hi : i + 1 ≤ 2 * N) : adjacent (pt d N i j) (pt d N (i + 1) j) := by
  unfold adjacent
  rw [sum_eq_single ⟨0, by omega⟩]
  · have h1 : min i (2 * N) = i := by omega
    have h2 : min (i + 1) (2 * N) = i + 1 := by omega
    simp only [pt, if_true, h1, h2]
    push_cast
    omega
  · intro t _ ht
    have : t.val ≠ 0 := fun h => ht (Fin.ext h)
    simp [pt, this]
  · intro h
    exact absurd (mem_univ _) h

lemma adj_up (hd : 2 ≤ d) {i j : ℕ} (hj : j + 1 ≤ 2 * N) : adjacent (pt d N i j) (pt d N i (j + 1)) := by
  unfold adjacent
  rw [sum_eq_single ⟨1, by omega⟩]
  · have h1 : min j (2 * N) = j := by omega
    have h2 : min (j + 1) (2 * N) = j + 1 := by omega
    simp only [pt, if_true, h1, h2]
    push_cast
    simp
  · intro t _ ht
    have : t.val ≠ 1 := fun h => ht (Fin.ext h)
    by_cases h0 : t.val = 0 <;> simp [pt, this, h0]
  · intro h
    exact absurd (mem_univ _) h

/-- The four sides of the square. -/
def eB (d N i : ℕ) : Edge d N := s(pt d N i 0, pt d N (i + 1) 0)
def eL (d N j : ℕ) : Edge d N := s(pt d N 0 j, pt d N 0 (j + 1))
def eR (d N j : ℕ) : Edge d N := s(pt d N N j, pt d N N (j + 1))
def eT (d N i : ℕ) : Edge d N := s(pt d N i N, pt d N (i + 1) N)

/-- Partial sums of a 0-1 sequence, as a function of an integer coordinate. -/
def part (N : ℕ) (α : ℕ → ℕ) (z : ℤ) : ℕ := ∑ i ∈ range (min z.toNat N), α i

lemma part_mono (α : ℕ → ℕ) {z z' : ℤ} (h : z ≤ z') : part N α z ≤ part N α z' := by
  unfold part
  apply sum_le_sum_of_subset
  apply range_subset_range.2
  omega

lemma part_succ {α : ℕ → ℕ} (hα : ∀ i, α i ≤ 1) (z : ℤ) : part N α (z + 1) ≤ part N α z + 1 := by
  unfold part
  have h : min (z + 1).toNat N = min z.toNat N ∨ min (z + 1).toNat N = min z.toNat N + 1 := by omega
  rcases h with h | h
  · rw [h]; omega
  · rw [h, sum_range_succ]
    have := hα (min z.toNat N)
    omega

lemma part_lip {α : ℕ → ℕ} (hα : ∀ i, α i ≤ 1) {z z' : ℤ} (h : z' ≤ z + 1) :
    part N α z' ≤ part N α z + 1 :=
  (part_mono α h).trans (part_succ hα z)

lemma part_nat (α : ℕ → ℕ) {i : ℕ} (hi : i < N) : part N α ((i + 1 : ℕ) : ℤ) = part N α (i : ℤ) + α i := by
  unfold part
  have h1 : min ((i + 1 : ℕ) : ℤ).toNat N = i + 1 := by omega
  have h2 : min ((i : ℕ) : ℤ).toNat N = i := by omega
  rw [h1, h2, sum_range_succ]

lemma part_zero (α : ℕ → ℕ) : part N α ((0 : ℕ) : ℤ) = 0 := by simp [part]

lemma part_top (α : ℕ → ℕ) : part N α (N : ℤ) = ∑ i ∈ range N, α i := by simp [part]

/-- The distance between opposite corners of the square. -/
theorem square_dist (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a < b) (w : Edge d N → ℝ) (hw : ∀ e, 0 ≤ w e)
    (α β : ℕ → ℕ) (hα : ∀ i, α i ≤ 1) (hβ : ∀ i, β i ≤ 1)
    (hB : ∀ i < N, w (eB d N i) = a + (b - a) * α i) (hL : ∀ j < N, w (eL d N j) = a + (b - a) * β j)
    (hR : ∀ j < N, w (eR d N j) = a) (hT : ∀ i < N, w (eT d N i) = a)
    (hrest : ∀ u v : Box d N, adjacent u v → (∃ i < N, s(u, v) = eB d N i) ∨ (∃ j < N, s(u, v) = eL d N j) ∨
      (∃ j < N, s(u, v) = eR d N j) ∨ (∃ i < N, s(u, v) = eT d N i) ∨ w s(u, v) = b) :
    dd (grid d N) w (pt d N 0 0) (pt d N N N)
      = 2 * N * a + (b - a) * (min (∑ i ∈ range N, α i) (∑ j ∈ range N, β j) : ℕ) := by
  have hba : 0 < b - a := by linarith
  have hcon := grid_preconnected d N
  apply le_antisymm
  · -- the two paths
    have pB : ∀ i ≤ N, dd (grid d N) w (pt d N 0 0) (pt d N i 0)
        ≤ i * a + (b - a) * (∑ i' ∈ range i, α i' : ℕ) := by
      intro i
      induction i with
      | zero =>
        intro _
        have := dd_self (G := grid d N) hw (pt d N 0 0)
        simpa using this
      | succ i ih =>
        intro hi
        have h1 := dd_tri hcon hw (pt d N 0 0) (pt d N i 0) (pt d N (i + 1) 0)
        have h2 := dd_edge (G := grid d N) hw (adj_right hd (j := 0) (by omega : i + 1 ≤ 2 * N))
        have h3 : w s(pt d N i 0, pt d N (i + 1) 0) = a + (b - a) * α i := hB i (by omega)
        have h4 := ih (by omega)
        rw [sum_range_succ]
        push_cast
        push_cast at h4
        rw [h3] at h2
        linarith
    have pL : ∀ j ≤ N, dd (grid d N) w (pt d N 0 0) (pt d N 0 j)
        ≤ j * a + (b - a) * (∑ j' ∈ range j, β j' : ℕ) := by
      intro j
      induction j with
      | zero =>
        intro _
        have := dd_self (G := grid d N) hw (pt d N 0 0)
        simpa using this
      | succ j ih =>
        intro hj
        have h1 := dd_tri hcon hw (pt d N 0 0) (pt d N 0 j) (pt d N 0 (j + 1))
        have h2 := dd_edge (G := grid d N) hw (adj_up hd (i := 0) (by omega : j + 1 ≤ 2 * N))
        have h3 : w s(pt d N 0 j, pt d N 0 (j + 1)) = a + (b - a) * β j := hL j (by omega)
        have h4 := ih (by omega)
        rw [sum_range_succ]
        push_cast
        push_cast at h4
        rw [h3] at h2
        linarith
    have pR : ∀ j ≤ N, dd (grid d N) w (pt d N N 0) (pt d N N j) ≤ j * a := by
      intro j
      induction j with
      | zero =>
        intro _
        have := dd_self (G := grid d N) hw (pt d N N 0)
        simpa using this
      | succ j ih =>
        intro hj
        have h1 := dd_tri hcon hw (pt d N N 0) (pt d N N j) (pt d N N (j + 1))
        have h2 := dd_edge (G := grid d N) hw (adj_up hd (i := N) (by omega : j + 1 ≤ 2 * N))
        have h3 : w s(pt d N N j, pt d N N (j + 1)) = a := hR j (by omega)
        have h4 := ih (by omega)
        push_cast
        rw [h3] at h2
        linarith
    have pT : ∀ i ≤ N, dd (grid d N) w (pt d N 0 N) (pt d N i N) ≤ i * a := by
      intro i
      induction i with
      | zero =>
        intro _
        have := dd_self (G := grid d N) hw (pt d N 0 N)
        simpa using this
      | succ i ih =>
        intro hi
        have h1 := dd_tri hcon hw (pt d N 0 N) (pt d N i N) (pt d N (i + 1) N)
        have h2 := dd_edge (G := grid d N) hw (adj_right hd (j := N) (by omega : i + 1 ≤ 2 * N))
        have h3 : w s(pt d N i N, pt d N (i + 1) N) = a := hT i (by omega)
        have h4 := ih (by omega)
        push_cast
        rw [h3] at h2
        linarith
    rcases le_total (∑ i ∈ range N, α i) (∑ j ∈ range N, β j) with h | h
    · rw [min_eq_left h]
      have h1 := dd_tri hcon hw (pt d N 0 0) (pt d N N 0) (pt d N N N)
      have h2 := pB N le_rfl
      have h3 := pR N le_rfl
      linarith
    · rw [min_eq_right h]
      have h1 := dd_tri hcon hw (pt d N 0 0) (pt d N 0 N) (pt d N N N)
      have h2 := pL N le_rfl
      have h3 := pT N le_rfl
      linarith
  · -- the potential
    set m : ℕ := min (∑ i ∈ range N, α i) (∑ j ∈ range N, β j) with hm
    set ψ : Box d N → ℕ := fun v => min m (max (part N α (cX hd v)) (part N β (cY hd v))) with hψ
    set φ : Box d N → ℝ := fun v => a * ((cX hd v + cY hd v : ℤ) : ℝ) + (b - a) * (ψ v : ℝ) with hφ
    have hstep : ∀ u v : Box d N, adjacent u v → φ v - φ u ≤ w s(u, v) := by
      intro u v huv
      have hc := adj_coord hd huv
      have hN2 : ∀ i < N, i ≤ 2 * N ∧ i + 1 ≤ 2 * N := fun i hi => ⟨by omega, by omega⟩
      have key : ∀ (p p' : Box d N) (c : ℝ), w s(p, p') = a + (b - a) * c → 0 ≤ c →
          (cX hd p' + cY hd p') = (cX hd p + cY hd p) + 1 → ((ψ p' : ℝ) ≤ ψ p + c) → ψ p ≤ ψ p' →
          s(u, v) = s(p, p') → φ v - φ u ≤ w s(u, v) := by
        intro p p' c h1 h2 h3 h4 h5 h6
        rw [h6, h1]
        have h5' : (ψ p : ℝ) ≤ ψ p' := by exact_mod_cast h5
        rw [Sym2.eq_iff] at h6
        rcases h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [hφ]
          rw [h3]
          push_cast
          have : (b - a) * (ψ v : ℝ) ≤ (b - a) * (ψ u + c) := mul_le_mul_of_nonneg_left h4 hba.le
          linarith
        · simp only [hφ]
          rw [h3]
          push_cast
          have h7 : (b - a) * (ψ v : ℝ) ≤ (b - a) * (ψ u) := mul_le_mul_of_nonneg_left h5' hba.le
          have h8 : 0 ≤ (b - a) * c := mul_nonneg hba.le h2
          linarith
      rcases hrest u v huv with ⟨i, hi, he⟩ | ⟨j, hj, he⟩ | ⟨j, hj, he⟩ | ⟨i, hi, he⟩ | he
      · obtain ⟨hi1, hi2⟩ := hN2 i hi
        refine key _ _ (α i) (hB i hi) (by positivity) ?_ ?_ ?_ he
        · rw [cX_pt hd hi1, cX_pt hd hi2, cY_pt hd (by omega), cY_pt hd (by omega)]
          push_cast; ring
        · simp only [hψ]
          rw [cX_pt hd hi1, cX_pt hd hi2, cY_pt hd (by omega), cY_pt hd (by omega), part_nat α hi, part_zero]
          have : min m (max (part N α (i : ℤ) + α i) 0) ≤ min m (max (part N α (i : ℤ)) 0) + α i := by omega
          exact_mod_cast this
        · simp only [hψ]
          rw [cX_pt hd hi1, cX_pt hd hi2, cY_pt hd (by omega), cY_pt hd (by omega), part_nat α hi, part_zero]
          omega
      · obtain ⟨hj1, hj2⟩ := hN2 j hj
        refine key _ _ (β j) (hL j hj) (by positivity) ?_ ?_ ?_ he
        · rw [cY_pt hd hj1, cY_pt hd hj2, cX_pt hd (by omega), cX_pt hd (by omega)]
          push_cast; ring
        · simp only [hψ]
          rw [cY_pt hd hj1, cY_pt hd hj2, cX_pt hd (by omega), cX_pt hd (by omega), part_nat β hj, part_zero]
          have : min m (max 0 (part N β (j : ℤ) + β j)) ≤ min m (max 0 (part N β (j : ℤ))) + β j := by omega
          exact_mod_cast this
        · simp only [hψ]
          rw [cY_pt hd hj1, cY_pt hd hj2, cX_pt hd (by omega), cX_pt hd (by omega), part_nat β hj, part_zero]
          omega
      · obtain ⟨hj1, hj2⟩ := hN2 j hj
        have hm1 : m ≤ part N α (N : ℤ) := by rw [part_top]; exact min_le_left _ _
        refine key _ _ 0 (by rw [mul_zero, add_zero]; exact hR j hj) le_rfl ?_ ?_ ?_ he
        · rw [cY_pt hd hj1, cY_pt hd hj2, cX_pt hd (by omega), cX_pt hd (by omega)]
          push_cast; ring
        · simp only [hψ]
          rw [cY_pt hd hj1, cY_pt hd hj2, cX_pt hd (by omega), cX_pt hd (by omega), add_zero]
          have : min m (max (part N α (N : ℤ)) (part N β ((j + 1 : ℕ) : ℤ)))
            ≤ min m (max (part N α (N : ℤ)) (part N β (j : ℤ))) := by omega
          exact_mod_cast this
        · simp only [hψ]
          rw [cY_pt hd hj1, cY_pt hd hj2, cX_pt hd (by omega), cX_pt hd (by omega)]
          omega
      · obtain ⟨hi1, hi2⟩ := hN2 i hi
        have hm1 : m ≤ part N β (N : ℤ) := by rw [part_top]; exact min_le_right _ _
        refine key _ _ 0 (by rw [mul_zero, add_zero]; exact hT i hi) le_rfl ?_ ?_ ?_ he
        · rw [cX_pt hd hi1, cX_pt hd hi2, cY_pt hd (by omega), cY_pt hd (by omega)]
          push_cast; ring
        · simp only [hψ]
          rw [cX_pt hd hi1, cX_pt hd hi2, cY_pt hd (by omega), cY_pt hd (by omega), add_zero]
          have : min m (max (part N α ((i + 1 : ℕ) : ℤ)) (part N β (N : ℤ)))
            ≤ min m (max (part N α (i : ℤ)) (part N β (N : ℤ))) := by omega
          exact_mod_cast this
        · simp only [hψ]
          rw [cX_pt hd hi1, cX_pt hd hi2, cY_pt hd (by omega), cY_pt hd (by omega)]
          omega
      · rw [he]
        have h1 : part N α (cX hd v) ≤ part N α (cX hd u) + 1 := part_lip hα (by omega)
        have h2 : part N β (cY hd v) ≤ part N β (cY hd u) + 1 := part_lip hβ (by omega)
        have h3 : ψ v ≤ ψ u + 1 := by simp only [hψ]; omega
        have h4 : cX hd v + cY hd v ≤ cX hd u + cY hd u + 1 := by omega
        have h3' : (ψ v : ℝ) ≤ ψ u + 1 := by exact_mod_cast h3
        have h4' : ((cX hd v + cY hd v : ℤ) : ℝ) ≤ ((cX hd u + cY hd u : ℤ) : ℝ) + 1 := by exact_mod_cast h4
        have h5 := mul_le_mul_of_nonneg_left h3' hba.le
        have h6 := mul_le_mul_of_nonneg_left h4' ha.le
        simp only [hφ]
        linarith
    have hwalk : ∀ {u v : Box d N} (p : (grid d N).Walk u v), φ v - φ u ≤ cost w p := by
      intro u v p
      induction p with
      | nil => simp [cost]
      | @cons u u' v h p ih =>
        rw [cost_cons]
        have := hstep u u' h
        linarith
    apply le_dd hcon
    intro p
    refine le_trans (le_of_eq ?_) (hwalk p)
    simp only [hφ, hψ]
    rw [cX_pt hd (by omega), cX_pt hd (by omega), cY_pt hd (by omega), cY_pt hd (by omega), part_zero, part_zero,
      part_top, part_top]
    have h1 : min m (max (∑ i ∈ range N, α i) (∑ j ∈ range N, β j)) = m := by omega
    rw [h1]
    push_cast
    simp
    ring

end square

section comb2

variable {E : Type*} [DecidableEq E]

/-- Mixed difference of a set function. -/
noncomputable def mix (S : Finset E) (F : Finset E → ℝ) : ℝ :=
  ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * F T

omit [DecidableEq E] in
lemma mix_congr {S : Finset E} {F H : Finset E → ℝ} (h : ∀ T ⊆ S, F T = H T) : mix S F = mix S H :=
  sum_congr rfl (fun T hT => by rw [h T (mem_powerset.1 hT)])

lemma mix_insert {S : Finset E} {e : E} (he : e ∉ S) (F : Finset E → ℝ) :
    mix (insert e S) F = mix S (fun T => F (insert e T) - F T) := by
  unfold mix
  rw [sum_powerset_insert he, ← sum_add_distrib]
  apply sum_congr rfl
  intro T hT
  have hTS := mem_powerset.1 hT
  have heT : e ∉ T := fun h => he (hTS h)
  have hc := card_le_card hTS
  rw [card_insert_of_notMem he, card_insert_of_notMem heT]
  have e1 : S.card + 1 - T.card = (S.card - T.card) + 1 := by omega
  have e2 : S.card + 1 - (T.card + 1) = S.card - T.card := by omega
  rw [e1, e2, pow_succ]
  ring

omit [DecidableEq E] in
lemma mix_card (S : Finset E) (c : ℕ) (s : ℝ) :
    mix S (fun T => if T.card = c then s else 0) = (-1) ^ (S.card - c) * (S.card.choose c : ℕ) * s := by
  unfold mix
  have h : ∀ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * (if T.card = c then s else 0)
      = if T.card = c then (-1 : ℝ) ^ (S.card - c) * s else 0 := by
    intro T _
    split_ifs with h
    · rw [h]
    · ring
  rw [sum_congr rfl h, ← sum_filter, sum_const, ← powersetCard_eq_filter, card_powersetCard, nsmul_eq_mul]
  ring

end comb2

section sides

variable {d N : ℕ}

lemma eB_inj (hd : 2 ≤ d) {i i' : ℕ} (hi : i < N) (hi' : i' < N) (h : eB d N i = eB d N i') : i = i' := by
  unfold eB at h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · have := congrArg (cX hd) h1
    rw [cX_pt hd (by omega), cX_pt hd (by omega)] at this
    omega
  · have h3 := congrArg (cX hd) h1
    have h4 := congrArg (cX hd) h2
    rw [cX_pt hd (by omega), cX_pt hd (by omega)] at h3 h4
    omega

lemma eL_inj (hd : 2 ≤ d) {i i' : ℕ} (hi : i < N) (hi' : i' < N) (h : eL d N i = eL d N i') : i = i' := by
  unfold eL at h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · have := congrArg (cY hd) h1
    rw [cY_pt hd (by omega), cY_pt hd (by omega)] at this
    omega
  · have h3 := congrArg (cY hd) h1
    have h4 := congrArg (cY hd) h2
    rw [cY_pt hd (by omega), cY_pt hd (by omega)] at h3 h4
    omega

lemma eB_ne_eL (hd : 2 ≤ d) {i j : ℕ} (_hi : i < N) (hj : j < N) : eB d N i ≠ eL d N j := by
  intro h
  unfold eB eL at h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h4 := congrArg (cY hd) h2
    rw [cY_pt hd (by omega), cY_pt hd (by omega)] at h4
    omega
  · have h4 := congrArg (cY hd) h1
    rw [cY_pt hd (by omega), cY_pt hd (by omega)] at h4
    omega

lemma eB_ne_eR (hd : 2 ≤ d) {i j : ℕ} (hi : i < N) (_hj : j < N) : eB d N i ≠ eR d N j := by
  intro h
  unfold eB eR at h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h4 := congrArg (cX hd) h1
    rw [cX_pt hd (by omega), cX_pt hd (by omega)] at h4
    omega
  · have h4 := congrArg (cX hd) h1
    rw [cX_pt hd (by omega), cX_pt hd (by omega)] at h4
    omega

lemma eB_ne_eT (hd : 2 ≤ d) {i j : ℕ} (hi : i < N) (_hj : j < N) : eB d N i ≠ eT d N j := by
  intro h
  unfold eB eT at h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h4 := congrArg (cY hd) h1
    rw [cY_pt hd (by omega), cY_pt hd (by omega)] at h4
    omega
  · have h4 := congrArg (cY hd) h1
    rw [cY_pt hd (by omega), cY_pt hd (by omega)] at h4
    omega

lemma eL_ne_eR (hd : 2 ≤ d) {i j : ℕ} (hi : i < N) (_hj : j < N) : eL d N i ≠ eR d N j := by
  intro h
  unfold eL eR at h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h4 := congrArg (cX hd) h1
    rw [cX_pt hd (by omega), cX_pt hd (by omega)] at h4
    omega
  · have h4 := congrArg (cX hd) h1
    rw [cX_pt hd (by omega), cX_pt hd (by omega)] at h4
    omega

lemma eL_ne_eT (hd : 2 ≤ d) {i j : ℕ} (_hi : i < N) (hj : j < N) : eL d N i ≠ eT d N j := by
  intro h
  unfold eL eT at h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h4 := congrArg (cX hd) h2
    rw [cX_pt hd (by omega), cX_pt hd (by omega)] at h4
    omega
  · have h4 := congrArg (cX hd) h1
    rw [cX_pt hd (by omega), cX_pt hd (by omega)] at h4
    omega

/-- The first `m` edges of the bottom side. -/
def bset (d N m : ℕ) : Finset (Edge d N) := (range m).image (eB d N)

lemma bset_succ (m : ℕ) : bset d N (m + 1) = insert (eB d N m) (bset d N m) := by
  unfold bset
  rw [range_add_one, image_insert]

lemma eB_notMem_bset (hd : 2 ≤ d) {i m : ℕ} (hi : i < N) (_hm : m ≤ N) (h : m ≤ i) : eB d N i ∉ bset d N m := by
  intro hc
  obtain ⟨i', h1, h2⟩ := mem_image.1 hc
  have := mem_range.1 h1
  have := eB_inj hd (by omega) hi h2
  omega

lemma card_bset (hd : 2 ≤ d) {m : ℕ} (hm : m ≤ N) : (bset d N m).card = m := by
  unfold bset
  rw [card_image_of_injOn, card_range]
  intro i hi i' hi' h
  have h1 := mem_range.1 (mem_coe.1 hi)
  have h2 := mem_range.1 (mem_coe.1 hi')
  exact eB_inj hd (by omega) (by omega) h

lemma count_bset (hd : 2 ≤ d) {T : Finset (Edge d N)} {m : ℕ} (hm : m ≤ N) (hT : T ⊆ bset d N m) :
    ∑ i ∈ range N, (if eB d N i ∈ T then 1 else 0) = T.card := by
  rw [← card_filter]
  have h1 : T = ((range N).filter (fun i => eB d N i ∈ T)).image (eB d N) := by
    ext e
    rw [mem_image]
    constructor
    · intro he
      obtain ⟨i, hi, rfl⟩ := mem_image.1 (hT he)
      exact ⟨i, mem_filter.2 ⟨mem_range.2 ((mem_range.1 hi).trans_le hm), he⟩, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact (mem_filter.1 hi).2
  conv_rhs => rw [h1]
  rw [card_image_of_injOn]
  intro i hi i' hi' h
  have h1 := mem_range.1 (mem_filter.1 (mem_coe.1 hi)).1
  have h2 := mem_range.1 (mem_filter.1 (mem_coe.1 hi')).1
  exact eB_inj hd h1 h2 h

open Classical in
/-- The environment: all edges are heavy, except the sides of the square, where only the first `c + 1`
edges of the left side are heavy. -/
noncomputable def env (d N c : ℕ) : Edge d N → Bool := fun e =>
  decide (¬ ((∃ i < N, e = eB d N i) ∨ (∃ j < N, e = eR d N j) ∨ (∃ i < N, e = eT d N i) ∨
    (∃ j < N, c + 1 ≤ j ∧ e = eL d N j)))

lemma env_eL (hd : 2 ≤ d) {c j : ℕ} (hj : j < N) : env d N c (eL d N j) = decide (j < c + 1) := by
  unfold env
  rw [decide_eq_decide]
  constructor
  · intro h
    by_contra hcon
    exact h (Or.inr (Or.inr (Or.inr ⟨j, hj, by omega, rfl⟩)))
  · rintro h (⟨i, hi, he⟩ | ⟨i, hi, he⟩ | ⟨i, hi, he⟩ | ⟨i, hi, hci, he⟩)
    · exact eB_ne_eL hd hi hj he.symm
    · exact eL_ne_eR hd hj hi he
    · exact eL_ne_eT hd hj hi he
    · have := eL_inj hd hj hi he
      omega

/-- The distance as a function of the set `T` of heavy special edges. `S` is contained in the bottom side together with
the first edge of the left side. -/
theorem env_dist {a b : ℝ} (ha : 0 < a) (hab : a < b) {c : ℕ} (hd : 2 ≤ d) (hc : c + 1 ≤ N) (S T : Finset (Edge d N))
    (hS : S ⊆ insert (eL d N 0) (bset d N N)) (hTS : T ⊆ S) (x : ℕ)
    (hx : (x = 0 ∧ (eL d N 0 ∈ S → eL d N 0 ∈ T)) ∨ (x = 1 ∧ eL d N 0 ∈ S ∧ eL d N 0 ∉ T)) :
    dd (grid d N) (wt S T (fun e => if env d N c e then b else a) a b) (pt d N 0 0) (pt d N N N)
      = 2 * N * a + (b - a) * (min (∑ i ∈ range N, if eB d N i ∈ T then 1 else 0) (c + 1 - x) : ℕ) := by
  have hSmem : ∀ e ∈ S, e = eL d N 0 ∨ ∃ i < N, e = eB d N i := by
    intro e he
    rcases mem_insert.1 (hS he) with h | h
    · exact Or.inl h
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 h
      exact Or.inr ⟨i, mem_range.1 hi, rfl⟩
  have hLne : ∀ j < N, j ≠ 0 → eL d N j ∉ S := by
    intro j hj hj0 h
    rcases hSmem _ h with h1 | ⟨i, hi, h1⟩
    · exact hj0 (eL_inj hd hj (by omega) h1)
    · exact eB_ne_eL hd hi hj h1.symm
  have hmain := square_dist hd ha hab (wt S T (fun e => if env d N c e then b else a) a b)
    (fun e => wt_nonneg (fun e => by split_ifs <;> linarith) ha hab.le e)
    (fun i => if eB d N i ∈ T then 1 else 0) (fun j => if x ≤ j ∧ j < c + 1 then 1 else 0)
    (fun i => by split_ifs <;> omega) (fun i => by split_ifs <;> omega)
    (by
      intro i hi
      have h1 : env d N c (eB d N i) = false := by
        unfold env
        rw [decide_eq_false_iff_not, not_not]
        exact Or.inl ⟨i, hi, rfl⟩
      unfold wt
      by_cases h2 : eB d N i ∈ T
      · simp [h2, hTS h2]
      · by_cases h3 : eB d N i ∈ S <;> simp [h2, h3, h1])
    (by
      intro j hj
      unfold wt
      by_cases hj0 : j = 0
      · subst hj0
        rcases hx with ⟨rfl, h1⟩ | ⟨rfl, h1, h2⟩
        · by_cases h3 : eL d N 0 ∈ S
          · simp [h3, h1 h3]
          · simp [h3, env_eL hd hj]
        · simp [h1, h2]
      · have h4 := hLne j hj hj0
        have h5 : (x ≤ j ∧ j < c + 1) ↔ j < c + 1 := by
          constructor
          · exact fun h => h.2
          · intro h
            exact ⟨by rcases hx with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega, h⟩
        simp only [h4, if_false, env_eL hd hj, h5]
        by_cases h6 : j < c + 1 <;> simp [h6])
    (by
      intro j hj
      have h1 : env d N c (eR d N j) = false := by
        unfold env
        rw [decide_eq_false_iff_not, not_not]
        exact Or.inr (Or.inl ⟨j, hj, rfl⟩)
      have h2 : eR d N j ∉ S := by
        intro h
        rcases hSmem _ h with h1 | ⟨i, hi, h1⟩
        · exact eL_ne_eR hd (by omega) hj h1.symm
        · exact eB_ne_eR hd hi hj h1.symm
      simp [wt, h1, h2])
    (by
      intro i hi
      have h1 : env d N c (eT d N i) = false := by
        unfold env
        rw [decide_eq_false_iff_not, not_not]
        exact Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))
      have h2 : eT d N i ∉ S := by
        intro h
        rcases hSmem _ h with h1 | ⟨i', hi', h1⟩
        · exact eL_ne_eT hd (by omega) hi h1.symm
        · exact eB_ne_eT hd hi' hi h1.symm
      simp [wt, h1, h2])
    (by
      intro u v _
      by_cases h1 : ∃ i < N, s(u, v) = eB d N i
      · exact Or.inl h1
      by_cases h2 : ∃ i < N, s(u, v) = eL d N i
      · exact Or.inr (Or.inl h2)
      by_cases h3 : ∃ i < N, s(u, v) = eR d N i
      · exact Or.inr (Or.inr (Or.inl h3))
      by_cases h4 : ∃ i < N, s(u, v) = eT d N i
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      right; right; right; right
      have h5 : s(u, v) ∉ S := by
        intro h
        rcases hSmem _ h with h6 | h6
        · exact h2 ⟨0, by omega, h6⟩
        · exact h1 h6
      have h6 : env d N c s(u, v) = true := by
        unfold env
        rw [decide_eq_true_iff]
        rintro (h | h | h | ⟨j, hj, _, h⟩)
        · exact h1 h
        · exact h3 h
        · exact h4 h
        · exact h2 ⟨j, hj, h⟩
      simp [wt, h5, h6])
  rw [hmain]
  have hβ : ∑ j ∈ range N, (if x ≤ j ∧ j < c + 1 then 1 else 0) = c + 1 - x := by
    rw [← card_filter]
    have : (range N).filter (fun j => x ≤ j ∧ j < c + 1) = Ico x (c + 1) := by
      ext j
      simp only [mem_filter, mem_range, mem_Ico]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨by omega, h⟩
    rw [this, Nat.card_Ico]
  rw [hβ]

end sides

/-- The two extremal values. -/
theorem value_neg {d n : ℕ} (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    -((-1 : ℝ) ^ (n - (n + 1) / 2) * (n.choose ((n + 1) / 2) : ℕ)) ∈ normalizedValues d (n + 2) a b := by
  set N := n + 2 with hN
  set c := (n + 1) / 2 with hc
  have hba : 0 < b - a := by linarith
  have hcard : (bset d N N).card = n + 2 := card_bset hd le_rfl
  refine ⟨N, pt d N 0 0, pt d N N N, bset d N N, env d N c, by omega, ?_, hcard, ?_, ?_⟩
  · intro h
    have := congrArg (cX hd) h
    rw [cX_pt hd (by omega), cX_pt hd (by omega)] at this
    omega
  · intro e he
    obtain ⟨i, hi, rfl⟩ := mem_image.1 he
    have := mem_range.1 hi
    exact ⟨_, _, adj_right hd (by omega), rfl⟩
  · rw [mixed_eq ha hab, eq_div_iff hba.ne']
    have hLS : eL d N 0 ∉ bset d N N := by
      intro h
      obtain ⟨i, hi, h1⟩ := mem_image.1 h
      exact eB_ne_eL hd (mem_range.1 hi) (by omega) h1
    have hF : mix (bset d N N) (fun T => dd (grid d N)
        (wt (bset d N N) T (fun e => if env d N c e then b else a) a b) (pt d N 0 0) (pt d N N N))
        = mix (bset d N N) (fun T => 2 * N * a + (b - a) * (min T.card (c + 1) : ℕ)) := by
      apply mix_congr
      intro T hT
      rw [env_dist ha hab hd (by omega) (bset d N N) T (subset_insert _ _) hT 0
        (Or.inl ⟨rfl, fun h => absurd h hLS⟩), count_bset hd le_rfl hT, Nat.sub_zero]
    change _ = mix (bset d N N) (fun T => dd (grid d N)
        (wt (bset d N N) T (fun e => if env d N c e then b else a) a b) (pt d N 0 0) (pt d N N N))
    rw [hF]
    have hb1 : bset d N N = insert (eB d N (n + 1)) (bset d N (n + 1)) := bset_succ (n + 1)
    have hb2 : bset d N (n + 1) = insert (eB d N n) (bset d N n) := bset_succ n
    have hn1 : eB d N (n + 1) ∉ bset d N (n + 1) := eB_notMem_bset hd (by omega) (by omega) le_rfl
    have hn2 : eB d N n ∉ bset d N n := eB_notMem_bset hd (by omega) (by omega) le_rfl
    rw [hb1, mix_insert hn1, hb2, mix_insert hn2]
    have hval : ∀ T ⊆ bset d N n,
        ((2 * (N : ℝ) * a + (b - a) * (min (insert (eB d N (n + 1)) (insert (eB d N n) T)).card (c + 1) : ℕ)
          - (2 * N * a + (b - a) * (min (insert (eB d N n) T).card (c + 1) : ℕ)))
        - (2 * N * a + (b - a) * (min (insert (eB d N (n + 1)) T).card (c + 1) : ℕ)
          - (2 * N * a + (b - a) * (min T.card (c + 1) : ℕ))))
        = if T.card = c then -(b - a) else 0 := by
      intro T hT
      have k1 : eB d N n ∉ T := fun h => hn2 (hT h)
      have k2 : eB d N (n + 1) ∉ insert (eB d N n) T := fun h => hn1 (by
        rw [hb2]; exact insert_subset_insert _ hT h)
      have k3 : eB d N (n + 1) ∉ T := fun h => k2 (mem_insert_of_mem h)
      rw [card_insert_of_notMem k2, card_insert_of_notMem k1, card_insert_of_notMem k3]
      rcases lt_trichotomy T.card c with h | h | h
      · rw [if_neg (by omega), min_eq_left (by omega), min_eq_left (by omega), min_eq_left (by omega)]
        push_cast; ring
      · rw [if_pos h, min_eq_right (by omega), min_eq_left (by omega), min_eq_left (by omega), h]
        push_cast; ring
      · rw [if_neg (by omega), min_eq_right (by omega), min_eq_right (by omega), min_eq_right (by omega)]
        ring
    rw [mix_congr hval, mix_card, card_bset hd (by omega)]
    ring

theorem value_pos {d n : ℕ} (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (-1 : ℝ) ^ (n - (n + 1) / 2) * (n.choose ((n + 1) / 2) : ℕ) ∈ normalizedValues d (n + 2) a b := by
  set N := n + 2 with hN
  set c := (n + 1) / 2 with hc
  have hba : 0 < b - a := by linarith
  have hL : ∀ m ≤ N, eL d N 0 ∉ bset d N m := by
    intro m hm h
    obtain ⟨i, hi, h1⟩ := mem_image.1 h
    have := mem_range.1 hi
    exact eB_ne_eL hd (by omega) (by omega) h1
  set S : Finset (Edge d N) := insert (eL d N 0) (bset d N (n + 1)) with hS
  have hcard : S.card = n + 2 := by
    rw [hS, card_insert_of_notMem (hL _ (by omega)), card_bset hd (by omega)]
  refine ⟨N, pt d N 0 0, pt d N N N, S, env d N c, by omega, ?_, hcard, ?_, ?_⟩
  · intro h
    have := congrArg (cX hd) h
    rw [cX_pt hd (by omega), cX_pt hd (by omega)] at this
    omega
  · intro e he
    rcases mem_insert.1 he with rfl | he
    · exact ⟨_, _, adj_up hd (by omega), rfl⟩
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 he
      have := mem_range.1 hi
      exact ⟨_, _, adj_right hd (by omega), rfl⟩
  · rw [mixed_eq ha hab, eq_div_iff hba.ne']
    have hSsub : S ⊆ insert (eL d N 0) (bset d N N) := by
      apply insert_subset_insert
      unfold bset
      exact image_subset_image (range_subset_range.2 (by omega))
    have hF0 : ∀ T ⊆ bset d N (n + 1), dd (grid d N)
        (wt S T (fun e => if env d N c e then b else a) a b) (pt d N 0 0) (pt d N N N)
        = 2 * N * a + (b - a) * (min T.card c : ℕ) := by
      intro T hT
      rw [env_dist ha hab hd (by omega) S T hSsub (hT.trans (subset_insert _ _)) 1
        (Or.inr ⟨rfl, mem_insert_self _ _, fun h => hL _ (by omega) (hT h)⟩),
        count_bset hd (by omega) hT, Nat.add_sub_cancel]
    have hF1 : ∀ T ⊆ bset d N (n + 1), dd (grid d N)
        (wt S (insert (eL d N 0) T) (fun e => if env d N c e then b else a) a b) (pt d N 0 0) (pt d N N N)
        = 2 * N * a + (b - a) * (min T.card (c + 1) : ℕ) := by
      intro T hT
      rw [env_dist ha hab hd (by omega) S (insert (eL d N 0) T) hSsub (insert_subset_insert _ hT) 0
        (Or.inl ⟨rfl, fun _ => mem_insert_self _ _⟩), Nat.sub_zero]
      have : ∑ i ∈ range N, (if eB d N i ∈ insert (eL d N 0) T then 1 else 0)
          = ∑ i ∈ range N, (if eB d N i ∈ T then 1 else 0) := by
        apply sum_congr rfl
        intro i hi
        have h1 : eB d N i ≠ eL d N 0 := eB_ne_eL hd (mem_range.1 hi) (by omega)
        simp [h1]
      rw [this, count_bset hd (by omega) hT]
    change _ = mix S (fun T => dd (grid d N)
        (wt S T (fun e => if env d N c e then b else a) a b) (pt d N 0 0) (pt d N N N))
    have hstep1 : mix S (fun T => dd (grid d N)
        (wt S T (fun e => if env d N c e then b else a) a b) (pt d N 0 0) (pt d N N N))
        = mix (bset d N (n + 1)) (fun T => (b - a) * ((min T.card (c + 1) : ℕ) - (min T.card c : ℕ))) := by
      conv_lhs => rw [hS]
      rw [mix_insert (hL _ (by omega)), ← hS]
      apply mix_congr
      intro T hT
      rw [hF0 T hT, hF1 T hT]
      ring
    rw [hstep1]
    have hb2 : bset d N (n + 1) = insert (eB d N n) (bset d N n) := bset_succ n
    have hn2 : eB d N n ∉ bset d N n := eB_notMem_bset hd (by omega) (by omega) le_rfl
    rw [hb2, mix_insert hn2]
    have hval : ∀ T ⊆ bset d N n,
        ((b - a) * ((min (insert (eB d N n) T).card (c + 1) : ℕ) - (min (insert (eB d N n) T).card c : ℕ) : ℝ)
          - (b - a) * ((min T.card (c + 1) : ℕ) - (min T.card c : ℕ) : ℝ))
        = if T.card = c then (b - a) else 0 := by
      intro T hT
      have k1 : eB d N n ∉ T := fun h => hn2 (hT h)
      rw [card_insert_of_notMem k1]
      rcases lt_trichotomy T.card c with h | h | h
      · rw [if_neg (by omega), min_eq_left (by omega), min_eq_left (by omega), min_eq_left (by omega),
          min_eq_left (by omega)]
        ring
      · rw [if_pos h, min_eq_left (by omega), min_eq_right (by omega), min_eq_left (by omega),
          min_eq_left (by omega), h]
        push_cast; ring
      · rw [if_neg (by omega), min_eq_right (by omega), min_eq_right (by omega), min_eq_right (by omega),
          min_eq_right (by omega)]
        ring
    rw [mix_congr hval, mix_card, card_bset hd (by omega)]

/-- The conjecture. -/
theorem conjecture : ∀ d : ℕ, 3 ≤ d → ∀ k : ℕ, 2 ≤ k → ∀ a b : ℝ, 0 < a → a < b →
      let central : ℝ := ((k - 2).choose ((k - 1) / 2) : ℝ)
      IsGreatest (normalizedValues d k a b) central ∧
        IsLeast (normalizedValues d k a b) (-central) := by
  intro d hd k hk a b ha hab central
  have hle : ∀ r ∈ normalizedValues d k a b, |r| ≤ central := fun r hr => by
    have := normalized_le hk ha hab hr
    exact_mod_cast this
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have hcen : central = (n.choose ((n + 1) / 2) : ℕ) := by
    have e1 : n + 2 - 2 = n := by omega
    have e2 : n + 2 - 1 = n + 1 := by omega
    simp only [central, e1, e2]
  have hp := value_pos (d := d) (n := n) (by omega) ha hab
  have hm := value_neg (d := d) (n := n) (by omega) ha hab
  have hboth : central ∈ normalizedValues d (n + 2) a b ∧ -central ∈ normalizedValues d (n + 2) a b := by
    rw [hcen]
    rcases neg_one_pow_eq_or ℝ (n - (n + 1) / 2) with h | h
    · rw [h, one_mul] at hp hm
      exact ⟨hp, hm⟩
    · rw [h, neg_one_mul] at hp hm
      rw [neg_neg] at hm
      exact ⟨hm, hp⟩
  exact ⟨⟨hboth.1, fun r hr => (abs_le.1 (hle r hr)).2⟩, ⟨hboth.2, fun r hr => (abs_le.1 (hle r hr)).1⟩⟩

end R3.FPP

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_08938.main := by
  intro d hd k hk a b ha hab
  exact R3.FPP.conjecture d hd k hk a b ha hab
