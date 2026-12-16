import OMAStatements.S_mo_121687
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The multivariate coefficient inequality of Ewan Delanoy

Formal solution by @tharunekam. The subset expansion and direct dimension-three
proof adapt the reduction by @UlteriorAI at commit
047ae02d967a8e36b5385842d2f449944b844507. The two exponent levels were also
described in the desk contribution by @MMexicann. The arguments below establish
the rectangular rounding inequality, the top-group comparisons, and each finite
arithmetic certificate used by the final theorem.
-/

section


/-! Coefficientwise order and the exact top-block gain identity for MO 121687. -/
namespace MO121687.Full
open Finset MvPolynomial
abbrev Poly (σ : Type*) := MvPolynomial σ ℚ

/-- Pointwise comparison of rational coefficients in independent increments. -/
def Below {σ : Type*} (p q : Poly σ) : Prop := ∀ m, p.coeff m ≤ q.coeff m
def Positive {σ : Type*} (p : Poly σ) : Prop := ∀ m, 0 ≤ p.coeff m

namespace Positive
variable {σ : Type*} {p q : Poly σ}

theorem zero : Positive (0 : Poly σ) := by intro m; simp
theorem one : Positive (1 : Poly σ) := by classical intro m; simp [coeff_one]; split <;> norm_num
theorem const {c : ℚ} (h : 0 ≤ c) : Positive (C c : Poly σ) := by
  classical
  intro m
  rw [coeff_C]
  split <;> simp_all
theorem var (i : σ) : Positive (X i : Poly σ) := by
  classical
  intro m
  rw [coeff_X]
  split <;> norm_num
theorem add (hp : Positive p) (hq : Positive q) : Positive (p+q) := by
  intro m
  rw [coeff_add]
  exact add_nonneg (hp m) (hq m)
theorem mul (hp : Positive p) (hq : Positive q) : Positive (p*q) := by
  classical
  intro m
  rw [coeff_mul]
  exact sum_nonneg fun j _ => mul_nonneg (hp _) (hq _)
theorem pow (hp : Positive p) (n : ℕ) : Positive (p^n) := by
  induction n with
  | zero => simpa using (one (σ := σ))
  | succ n ih => rw [pow_succ]; exact ih.mul hp
theorem sum {ι : Type*} (s : Finset ι) (f : ι → Poly σ) (h : ∀ i ∈ s, Positive (f i)) :
    Positive (∑ i ∈ s, f i) := by
  intro m
  rw [coeff_sum]
  exact sum_nonneg fun i hi => h i hi m
theorem prod {ι : Type*} (s : Finset ι) (f : ι → Poly σ) (h : ∀ i ∈ s, Positive (f i)) :
    Positive (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one (σ := σ))
  | insert i s hi ih =>
    rw [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))
theorem subst {τ : Type*} (hp : Positive p) (f : σ → Poly τ) (hf : ∀ i, Positive (f i)) :
    Positive (aeval f p) := by
  classical
  rw [p.as_sum, map_sum]
  apply sum
  intro d _
  rw [aeval_monomial]
  apply mul (const (hp d))
  unfold Finsupp.prod
  exact prod _ _ (fun i _ => (hf i).pow _)
end Positive

theorem below_iff {σ : Type*} (p q : Poly σ) : Below p q ↔ Positive (q-p) := by
  simp only [Below,Positive,coeff_sub,sub_nonneg]

theorem Below.mul_right {σ : Type*} {p q z : Poly σ} (h : Below p q) (hz : Positive z) :
    Below (p*z) (q*z) := by
  rw [below_iff,← sub_mul]
  exact ((below_iff _ _).mp h).mul hz

theorem Below.subst {σ τ : Type*} {p q : Poly σ} (h : Below p q) (f : σ → Poly τ)
    (hf : ∀ i, Positive (f i)) : Below (aeval f p) (aeval f q) := by
  rw [below_iff,←map_sub]
  exact ((below_iff _ _).mp h).subst f hf

/-- The local coefficient at degree d for a conditional law of the number
of slots assigned to the predecessor. -/
def gain {τ : Type*} (T : Finset τ) (law : τ → ℚ) (slots : τ → ℕ)
    (p : ℚ) (L d : ℕ) : ℚ :=
  (L.choose d : ℚ)*p^d - ∑ j ∈ T, law j*((L-slots j).choose d : ℚ)

private theorem expand_slots {σ : Type*} (a z : Poly σ) (p : ℚ)
    {c L D : ℕ} (hc : c ≤ L) (hL : L ≤ D) :
    a^c * (a + C p * z)^(L-c) = ∑ d ∈ range (D+1),
      C (((L-c).choose d:ℚ)*p^d) * a^(L-d) * z^d := by
  classical
  rw [add_comm a, add_pow, mul_sum]
  calc
    _ = ∑ d ∈ range (L-c+1), C (((L-c).choose d:ℚ)*p^d) * a^(L-d) * z^d := by
      apply sum_congr rfl
      intro d hd
      have h : c+(L-c-d) = L-d := by have := mem_range_succ_iff.mp hd; omega
      rw [← h, pow_add]
      simp only [mul_pow,map_mul,map_natCast,map_pow]
      ring
    _ = _ := by
      apply sum_subset (range_mono (by omega))
      intro d hd hnot
      have h : L-c < d := by simpa using hnot
      simp [Nat.choose_eq_zero_of_lt h]

/-- Including zero-weight unrealizable slots handles boundary Bernoulli atoms
without truncating the internal law. -/
theorem local_gain_identity {σ τ : Type*} (T : Finset τ) (law : τ → ℚ) (slots : τ → ℕ)
    (a z : Poly σ) (p : ℚ) {L D : ℕ} (hL : L ≤ D)
    (hslots : ∀ j ∈ T, slots j ≤ L ∨ law j = 0) :
    (a+C p*z)^L - ∑ j ∈ T, C (law j)*a^(slots j)*(a+z)^(L-slots j) =
      ∑ d ∈ range (D+1), C (gain T law slots p L d)*a^(L-d)*z^d := by
  have hnew := expand_slots a z p (c:=0) (Nat.zero_le L) hL
  simp only [pow_zero,one_mul,Nat.sub_zero] at hnew
  have hold (j : τ) (hj : j ∈ T) :
      C (law j)*a^(slots j)*(a+z)^(L-slots j) = ∑ d ∈ range (D+1),
        C (law j*((L-slots j).choose d : ℚ))*a^(L-d)*z^d := by
    rcases hslots j hj with hc | hz
    · have h := expand_slots a z 1 hc hL
      simp only [map_one,one_mul,one_pow,mul_one] at h
      rw [mul_assoc, h, mul_sum]
      apply sum_congr rfl
      intro d _
      rw [map_mul]
      ring
    · simp [hz]
  rw [hnew,sum_congr rfl hold,Finset.sum_comm (s:=T),← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  simp only [gain,map_sub,map_sum,map_mul]
  rw [sub_mul,sub_mul,Finset.sum_mul,Finset.sum_mul]

/-- The complete top gain with a finite grid of internal counts, arbitrary
rational grid weights, and arbitrary exterior polynomials. -/
theorem grouped_gain_identity {σ ι τ : Type*} (S : Finset ι) (T : Finset τ)
    (w : ι → ℚ) (ext : ι → Poly σ) (slots : ι → τ → ℕ) (law : ι → τ → ℚ)
    (a z : Poly σ) (p : ℚ) (L : ι → ℕ) (D : ℕ)
    (hL : ∀ i ∈ S, L i ≤ D)
    (hc : ∀ i ∈ S, ∀ j ∈ T, slots i j ≤ L i ∨ law i j = 0) :
    (∑ i ∈ S, C (w i)*ext i*((a+C p*z)^(L i) -
      ∑ j ∈ T, C (law i j)*a^(slots i j)*(a+z)^(L i-slots i j))) =
    ∑ d ∈ range (D+1),
      (∑ i ∈ S, C (w i * gain T (law i) (slots i) p (L i) d)*(ext i*a^(L i-d)))*z^d := by
  calc
    _ = ∑ i ∈ S, ∑ d ∈ range (D+1),
        C (w i * gain T (law i) (slots i) p (L i) d)*(ext i*a^(L i-d))*z^d := by
      apply sum_congr rfl
      intro i hi
      rw [local_gain_identity T (law i) (slots i) a z p (hL i hi) (hc i hi),mul_sum]
      apply sum_congr rfl
      intro d _
      rw [map_mul]
      ring
    _ = _ := by rw [sum_comm]; simp only [sum_mul]

end MO121687.Full

end

section


namespace MO121687.Full
open Finset MvPolynomial

/-- Sum over k distinct positions, retaining multiplicities of equal input values. -/
def elem {A : Type*} [CommSemiring A] : List A → ℕ → A
  | [], 0 => 1
  | [], _+1 => 0
  | _::_, 0 => 1
  | x::xs, k+1 => elem xs (k+1)+x*elem xs k

@[simp] theorem elem_zero {A : Type*} [CommSemiring A] (xs : List A) : elem xs 0 = 1 := by
  cases xs <;> rfl

theorem elem_replicate {A : Type*} [CommSemiring A] (x : A) (h k : ℕ) :
    elem (List.replicate h x) k = (h.choose k:A)*x^k := by
  induction h generalizing k with
  | zero => cases k <;> simp [elem]
  | succ h ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [List.replicate_succ,elem,ih,ih,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
      ring

noncomputable def selector {A : Type*} [CommSemiring A] (xs : List A) : Polynomial A :=
  (xs.map (fun x => 1+Polynomial.C x*Polynomial.X)).prod

theorem selector_coeff {A : Type*} [CommSemiring A] (xs : List A) (k : ℕ) :
    (selector xs).coeff k = elem xs k := by
  induction xs generalizing k with
  | nil => cases k <;> simp [selector,elem,Polynomial.coeff_one]
  | cons x xs ih =>
    have h : selector (x::xs) = selector xs + Polynomial.C x*(Polynomial.X*selector xs) := by
      simp [selector, add_mul, mul_assoc]
    cases k with
    | zero => simp [h,ih]
    | succ k => simp [h,ih,elem]

/-- Separate selected positions in the top block from those in the exterior. -/
theorem elem_append {A : Type*} [CommSemiring A] (xs ys : List A) (k : ℕ) :
    elem (xs++ys) k = ∑ j ∈ range (k+1), elem xs (k-j)*elem ys j := by
  have h : selector (xs++ys) = selector ys * selector xs := by
    simp only [selector,List.map_append,List.prod_append]
    exact mul_comm _ _
  rw [←selector_coeff,h,Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro j _
  simp [selector_coeff,mul_comm]

/-- The recursive elementary sum is exactly the uniform-subset numerator. -/
theorem elem_ofFn {A : Type*} [CommSemiring A] {n : ℕ} (x : Fin n → A) (k : ℕ) :
    elem (List.ofFn x) k = ∑ t ∈ (univ : Finset (Fin n)).powersetCard k, ∏ i ∈ t, x i := by
  classical
  have h : selector (List.ofFn x) = ∏ i, (1+Polynomial.C (x i)*Polynomial.X) := by
    simp [selector, List.map_ofFn, List.prod_ofFn]
  rw [←selector_coeff,h,prod_one_add,Polynomial.finsetSum_coeff]
  have hh (t : Finset (Fin n)) :
      (∏ i ∈ t, (Polynomial.C (x i)*Polynomial.X)).coeff k =
      if t.card=k then ∏ i ∈ t,x i else 0 := by
    rw [Finset.prod_mul_distrib,←map_prod,prod_const,Polynomial.coeff_C_mul_X_pow]
    simp only [eq_comm]
  simp_rw [hh]
  rw [←sum_filter]
  congr 1
  ext s
  simp

theorem elem_positive {σ : Type*} (xs : List (Poly σ)) (h : ∀ x ∈ xs, Positive x) (k : ℕ) :
    Positive (elem xs k) := by
  induction xs generalizing k with
  | nil => cases k <;> simp [elem,Positive.one,Positive.zero]
  | cons x xs ih =>
    cases k with
    | zero => simp [Positive.one]
    | succ k =>
      simp only [elem]
      exact (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) _).add
        ((h x (List.mem_cons_self ..)).mul (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) _))

/-- Deleting a uniformly selected element is coefficientwise beneficial
when each exterior input is below a. This unnormalized version also works
at both boundary degrees, without division by a binomial coefficient. -/
theorem deletion_defect {σ : Type*} (a : Poly σ) (xs : List (Poly σ))
    (hpos : ∀ x ∈ xs, Positive x) (hmax : ∀ x ∈ xs, Below x a) (k : ℕ) :
    Positive (C ((xs.length:ℚ)-k)*a*elem xs k - C ((k:ℚ)+1)*elem xs (k+1)) := by
  induction xs generalizing k with
  | nil => cases k <;> simp [elem,Positive.zero]
  | cons x xs ih =>
    have hx := hpos x (List.mem_cons_self ..)
    have hp := fun y hy => hpos y (List.mem_cons_of_mem x hy)
    have hb := fun y hy => hmax y (List.mem_cons_of_mem x hy)
    have hd := (below_iff _ _).mp (hmax x (List.mem_cons_self ..))
    cases k with
    | zero =>
      have hh := (ih hp hb 0).add hd
      convert hh using 1
      simp [elem,map_add]
      ring
    | succ k =>
      have hh := ((ih hp hb (k+1)).add (hx.mul (ih hp hb k))).add
        (hd.mul (elem_positive xs hp (k+1)))
      convert hh using 1
      simp only [List.length_cons,Nat.cast_add_one,elem,map_sub,map_add,map_one]
      ring

noncomputable def elemMean {σ : Type*} (xs : List (Poly σ)) (k : ℕ) : Poly σ :=
  C (1/(xs.length.choose k:ℚ))*elem xs k

theorem elemMean_positive {σ : Type*} (xs : List (Poly σ)) (hp : ∀ x ∈ xs, Positive x) (k : ℕ) :
    Positive (elemMean xs k) :=
  (Positive.const (by positivity)).mul (elem_positive xs hp k)

/-- Mean elementary products with one more exterior selection are at most
the previous mean times a. This is the top-block monotonicity step. -/
theorem elemMean_delete {σ : Type*} (a : Poly σ) (xs : List (Poly σ))
    (hp : ∀ x ∈ xs, Positive x) (hb : ∀ x ∈ xs, Below x a) {k : ℕ} (hk : k < xs.length) :
    Below (elemMean xs (k+1)) (a*elemMean xs k) := by
  let n := xs.length
  have hnext : (n.choose (k+1):ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  have hcur : (n.choose k:ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (Nat.le_of_lt hk)).ne'
  have hn : (n.choose (k+1):ℚ)*((k:ℚ)+1) = (n.choose k:ℚ)*((n:ℚ)-k) := by
    have h := Nat.choose_succ_right_eq n k
    rw [← Nat.cast_sub (show k ≤ n from hk.le)]
    exact_mod_cast h
  let c : ℚ := 1/((n.choose (k+1):ℚ)*((k:ℚ)+1))
  have h₁ : c*((n:ℚ)-k) = 1/(n.choose k:ℚ) := by
    dsimp [c]
    field_simp
    linarith
  have h₂ : c*((k:ℚ)+1) = 1/(n.choose (k+1):ℚ) := by
    dsimp [c]
    field_simp
  have hh := (Positive.const (σ:=σ) (c:=c) (by dsimp [c]; positivity)).mul (deletion_defect a xs hp hb k)
  rw [below_iff]
  convert hh using 1
  unfold elemMean
  change a*(C (1/(n.choose k:ℚ))*_) - C (1/(n.choose (k+1):ℚ))*_ =
    C c*(C ((n:ℚ)-k)*a*_ - C ((k:ℚ)+1)*_)
  rw [← h₁,← h₂,map_mul,map_mul]
  ring

end MO121687.Full

end

section


/-! Discrete put decomposition and coefficientwise two-put sufficient criterion
for the top-block operation in MO 121687. The signed law is a finite list of
weighted atoms; no positivity assumption is made on its individual masses. -/

namespace MO121687.TopHinge

open Finset

private theorem hockey (a k : ℕ) :
    ∑ j ∈ range a, j.choose k = a.choose (k+1) := by
  induction a with
  | zero => simp
  | succ a ih => rw [sum_range_succ, ih, Nat.choose_succ_succ']; omega

private theorem choose_calls (M a k : ℕ) (ha : a ≤ M) :
    ∑ j ∈ range M, j.choose k * (a - (j+1)) = a.choose (k+2) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have inc (j : ℕ) : a+1-(j+1) = a-(j+1) + (if j< a then 1 else 0) := by
      split <;> omega
    simp_rw [inc, Nat.mul_add, mul_ite, mul_one, mul_zero]
    rw [sum_add_distrib, ih (by omega)]
    have cut : (∑ j ∈ range M, if j< a then j.choose k else 0) = ∑ j ∈ range a, j.choose k := by
      rw [← sum_filter]
      congr 1
      ext j
      simp only [mem_filter, mem_range]
      omega
    rw [cut, hockey]
    exact (Nat.add_comm _ _).trans (Nat.choose_succ_succ' a (k+1)).symm

/-- Second-difference weight with explicit zero extension. This extension is
needed at k=0, where a truncated natural subtraction alone would give one. -/
def hingeWeight (L k j : ℕ) : ℕ := if j < L then (L-1-j).choose k else 0

theorem hingeWeight_mono (k j : ℕ) : Monotone fun L => hingeWeight L k j := by
  intro L L' h
  change hingeWeight L k j ≤ hingeWeight L' k j
  unfold hingeWeight
  split_ifs with hj hj' hj'
  · exact Nat.choose_le_choose _ (by omega)
  · omega
  · exact Nat.zero_le _
  · rfl

/-- Write a degree-(k+2) binomial as a positive sum of puts (j-c)₊.
The common strike bound J may exceed the local upper occupancy L. -/
theorem choose_puts (J L c k : ℕ) (hL : L ≤ J) :
    (L-c).choose (k+2) = ∑ j ∈ range J, hingeWeight L k j * (j-c) := by
  have h := (choose_calls L (L-c) k (Nat.sub_le _ _)).symm
  rw [← sum_range_reflect (fun j => j.choose k * ((L-c)-(j+1))) L] at h
  calc
    _ = ∑ j ∈ range L, hingeWeight L k j * (j-c) := by
      rw [h]
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      simp only [hingeWeight, if_pos hj']
      congr 1
      omega
    _ = _ := by
      apply sum_subset_zero_on_sdiff (range_mono hL)
      · intro j hj
        have hn : ¬ j < L := by simpa using (mem_sdiff.mp hj).2
        simp [hingeWeight, hn]
      · intro j hj
        rfl

section Linear

variable {K : Type*} [CommSemiring K]
variable {ι : Type*}

/-- Signed mass can be encoded in a ring; the identity itself only uses
the semiring operations. The atom labels need not be distinct. -/
def put (s : Finset ι) (w : ι → K) (atom : ι → ℕ) (j : ℕ) : K :=
  ∑ t ∈ s, w t * (↑(j-atom t) : K)

/-- The weighted binomial coefficient at a top-gap degree. -/
def gain (s : Finset ι) (w : ι → K) (atom : ι → ℕ) (L d : ℕ) : K :=
  ∑ t ∈ s, w t * ((L-atom t).choose d : K)

theorem gain_eq_puts (s : Finset ι) (w : ι → K) (atom : ι → ℕ) (J L k : ℕ)
    (hL : L ≤ J) :
    gain s w atom L (k+2) =
      ∑ j ∈ range J, (hingeWeight L k j : K) * put s w atom j := by
  classical
  unfold gain put
  simp_rw [choose_puts J L _ k hL, Nat.cast_sum, Nat.cast_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro t ht
  ring

end Linear

section Order

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {X I : Type*} [Preorder X]

/-- Nonnegative sums against the first two puts for every increasing test,
and pointwise nonnegativity at later strikes, imply all degree ≥ 2 gains. -/
theorem gain_nonneg_of_two_puts (grid : Finset X) (atoms : Finset I)
    (w f : X → K) (mass : X → I → K) (atom : X → I → ℕ)
    (L : X → ℕ) (J k : ℕ) (bound : ∀ x ∈ grid, L x ≤ J)
    (hL : Monotone L) (hw : ∀ x ∈ grid, 0 ≤ w x)
    (hf : ∀ x, 0 ≤ f x) (hfm : Monotone f)
    (h12 : ∀ j ∈ ({1,2} : Finset ℕ), ∀ H : X → K,
      (∀ x, 0 ≤ H x) → Monotone H →
      0 ≤ ∑ x ∈ grid, w x * H x * put atoms (mass x) (atom x) j)
    (hrest : ∀ x ∈ grid, ∀ j, 3 ≤ j → 0 ≤ put atoms (mass x) (atom x) j) :
    0 ≤ ∑ x ∈ grid, w x * f x * gain atoms (mass x) (atom x) (L x) (k+2) := by
  classical
  have expand : (∑ x ∈ grid, w x * f x * gain atoms (mass x) (atom x) (L x) (k+2)) =
      ∑ j ∈ range J, ∑ x ∈ grid,
        w x * (f x * (hingeWeight (L x) k j : K)) * put atoms (mass x) (atom x) j := by
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    rw [gain_eq_puts _ _ _ _ _ _ (bound x hx), mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [expand]
  apply sum_nonneg
  intro j hj
  by_cases hsmall : j = 1 ∨ j = 2
  · apply h12 j (by simpa using hsmall)
    · intro x
      exact mul_nonneg (hf x) (Nat.cast_nonneg _)
    · intro x y hxy
      exact mul_le_mul (hfm hxy) (by exact_mod_cast hingeWeight_mono k j (hL hxy))
        (Nat.cast_nonneg _) (hf _)
  · apply sum_nonneg
    intro x hx
    by_cases hz : j = 0
    · subst j
      simp [put]
    · exact mul_nonneg (mul_nonneg (hw x hx) (mul_nonneg (hf x) (Nat.cast_nonneg _)))
        (hrest x hx j (by omega))

end Order

end MO121687.TopHinge

end

section


namespace MO121687.TopHinge

open Finset

/-- Choose disjoint k- and d-element subsets in either order. -/
theorem disjoint_choose (L c d : ℕ) :
    L.choose c * (L-c).choose d = L.choose d * (L-d).choose c := by
  have h₁ := Nat.choose_mul (n := L) (k := c+d) (s := c) (by omega)
  have h₂ := Nat.choose_mul (n := L) (k := c+d) (s := d) (by omega)
  rw [show c+d-c=d by omega] at h₁
  rw [show c+d-d=c by omega, ← Nat.choose_symm_add (a:=c) (b:=d)] at h₂
  exact h₁.symm.trans h₂

section Binomial

variable {K : Type*} [CommSemiring K]

/-- Mass of c in L Bernoulli trials with hit and miss weights x and y. -/
def binMass (L : ℕ) (x y : K) (c : ℕ) : K :=
  x^c * y^(L-c) * (L.choose c : K)

theorem binMass_sum (L : ℕ) (x y : K) :
    ∑ c ∈ range (L+1), binMass L x y c = (x+y)^L := (add_pow _ _ _).symm

/-- Exact factorial moment of the number of misses. -/
theorem binMass_gain (L d : ℕ) (x y : K) :
    gain (range (L+1)) (binMass L x y) id L d =
      (L.choose d : K) * y^d * (x+y)^(L-d) := by
  classical
  unfold gain binMass
  by_cases hd : d ≤ L
  · have hi (c : ℕ) :
        x^c*y^(L-c)*(L.choose c : K)*((L-c).choose d : K) =
          (L.choose d:K)*y^d*(x^c*y^(L-d-c)*((L-d).choose c : K)) := by
      by_cases hc : c ≤ L-d
      · have hpow : L-c = d+(L-d-c) := by omega
        have hchoose : (L.choose c : K)*((L-c).choose d : K) =
            (L.choose d : K)*((L-d).choose c : K) := by
          simp only [← Nat.cast_mul]
          exact congrArg (Nat.cast : ℕ → K) (disjoint_choose L c d)
        rw [mul_assoc, hchoose, hpow, pow_add]
        ring
      · by_cases hcl : L < c
        · simp [Nat.choose_eq_zero_of_lt hcl, Nat.choose_eq_zero_of_lt (show L-d< c by omega)]
        · rw [Nat.choose_eq_zero_of_lt (show L-c< d by omega),
              Nat.choose_eq_zero_of_lt (show L-d< c by omega)]
          simp
    simp only [id_eq]
    simp_rw [hi]
    rw [←mul_sum]
    congr 1
    rw [add_pow]
    symm
    apply sum_subset (range_mono (by omega))
    intro c hc hnot
    have h : L-d < c := by simpa using hnot
    simp [Nat.choose_eq_zero_of_lt h]
  · have hd' : L < d := by omega
    simp only [id_eq, Nat.choose_eq_zero_of_lt hd', Nat.cast_zero, zero_mul]
    apply sum_eq_zero
    intro c hc
    simp [Nat.choose_eq_zero_of_lt (show L-c< d by omega)]

end Binomial

section Order

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I A : Type*}

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem put_sub_call (S : Finset I) (w : I → K) (atom : I → ℕ) (j : ℕ) :
    put S w atom j - (∑ i ∈ S, w i * (↑(atom i-j):K)) =
      (↑j:K) * (∑ i ∈ S, w i) - ∑ i ∈ S, w i*(atom i:K) := by
  classical
  unfold put
  rw [←sum_sub_distrib, mul_sum, ←sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  by_cases h : j ≤ atom i
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, Nat.cast_sub h]
    ring
  · have h' : atom i ≤ j := by omega
    rw [Nat.sub_eq_zero_of_le h', Nat.cast_zero, Nat.cast_sub h']
    ring

/-- At strikes above the second law's support, equal mass and mean imply
nonnegativity of the put difference. -/
theorem put_ge_of_support (S : Finset I) (T : Finset A)
    (w : I → K) (v : A → K) (X : I → ℕ) (Y : A → ℕ) (j : ℕ)
    (hpos : ∀ i ∈ S, 0 ≤ w i)
    (hmass : ∑ i ∈ S, w i = ∑ i ∈ T, v i)
    (hmean : ∑ i ∈ S, w i*(X i:K) = ∑ i ∈ T, v i*(Y i:K))
    (hY : ∀ i ∈ T, Y i ≤ j ∨ v i=0) :
    0 ≤ put S w X j - put T v Y j := by
  have hzero : ∑ i ∈ T, v i * (↑(Y i-j):K) = 0 := by
    apply sum_eq_zero
    intro i hi
    rcases hY i hi with hy | hz
    · simp [Nat.sub_eq_zero_of_le hy]
    · simp [hz]
  have hx := put_sub_call S w X j
  have hy := put_sub_call T v Y j
  rw [hmass,hmean] at hx
  rw [hzero,sub_zero] at hy
  have hc : 0 ≤ ∑ i ∈ S, w i*(↑(X i-j):K) :=
    sum_nonneg fun i hi => mul_nonneg (hpos i hi) (Nat.cast_nonneg _)
  linarith

end Order

end MO121687.TopHinge

end

section


namespace MO121687.TopHinge

open Finset

/-- Rational mass of a selected/not-selected subset membership flag. -/
def bernMass (g k : ℕ) (i : Bool) : ℚ := if i then (k:ℚ)/g else 1-(k:ℚ)/g

def fourMass (g u v : ℕ) (i : Bool × Bool) : ℚ :=
  bernMass g u i.1 * bernMass g v i.2

def slots (q : ℕ) (i : Bool × Bool) : ℕ := q + 2*i.1.toNat + i.2.toNat

def hit (g : ℕ) : ℚ := 1/(g:ℚ)

def misses (g : ℕ) : ℚ := 1-hit g

def iid (g L : ℕ) : ℕ → ℚ := binMass L (hit g) (misses g)

def localGap (g L d q u v : ℕ) : ℚ :=
  (L.choose d : ℚ) * (misses g)^d - gain univ (fourMass g u v) (slots q) L d

def putGap (g L q u v j : ℕ) : ℚ :=
  put (range (L+1)) (iid g L) id j - put univ (fourMass g u v) (slots q) j

theorem iid_sum (g L : ℕ) : ∑ i ∈ range (L+1), iid g L i = 1 := by
  rw [iid, binMass_sum]
  simp [misses]

theorem iid_gain (g L d : ℕ) :
    gain (range (L+1)) (iid g L) id L d = (L.choose d : ℚ)*(misses g)^d := by
  rw [iid, binMass_gain]
  simp [misses]

theorem iid_mean (g L : ℕ) : ∑ i ∈ range (L+1), iid g L i*(i:ℚ) = (L:ℚ)*hit g := by
  have H := iid_gain g L 1
  simp only [gain,id_eq,Nat.choose_one_right,pow_one] at H
  have hsum : (∑ i ∈ range (L+1), iid g L i * ((L-i:ℕ):ℚ)) =
      (L:ℚ)*(∑ i ∈ range (L+1), iid g L i) - ∑ i ∈ range (L+1), iid g L i*(i:ℚ) := by
    rw [mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    rw [Nat.cast_sub (by simpa using hi : i ≤ L)]
    ring
  rw [hsum,iid_sum] at H
  unfold misses at H
  linarith

theorem four_sum (g u v : ℕ) : ∑ i, fourMass g u v i = 1 := by
  simp [Fintype.sum_prod_type, fourMass, bernMass]
  ring

theorem four_mean (g q u v : ℕ) (hg : g ≠ 0) :
    (∑ i, fourMass g u v i * (slots q i:ℚ)) = ((q*g+2*u+v:ℕ):ℚ)*hit g := by
  simp [Fintype.sum_prod_type, fourMass, bernMass, slots, hit,
    Nat.cast_add, Nat.cast_mul]
  field_simp
  ring

theorem iid_nonneg (g L c : ℕ) (hg : 0 < g) : 0 ≤ iid g L c := by
  have h : (1:ℚ) ≤ g := by exact_mod_cast hg
  have hmiss : 0 ≤ misses g := by
    unfold misses hit
    exact sub_nonneg.mpr ((div_le_one (by positivity : 0 < (g:ℚ))).mpr h)
  unfold iid binMass
  have : 0 ≤ hit g := by unfold hit; positivity
  positivity

/-- Every strike at or above three is automatically nonnegative for q=0. -/
theorem putGap_high (g u v j : ℕ) (hg : 0 < g) (hj : 3 ≤ j) :
    0 ≤ putGap g (2*u+v) 0 u v j := by
  unfold putGap
  apply put_ge_of_support
  · intro i hi
    exact iid_nonneg _ _ _ hg
  · rw [iid_sum, four_sum]
  · simp only [id_eq, iid_mean]
    simpa using (four_mean g 0 u v (Nat.ne_of_gt hg)).symm
  · intro i hi
    left
    obtain ⟨a,b⟩ := i
    cases a <;> cases b <;> simp [slots] <;> omega

/-- Exact gain-to-two-put interface; the weights vanish for all j≥L. -/
theorem localGap_expansion (g L q u v J k : ℕ) (hL : L ≤ J) :
    localGap g L (k+2) q u v =
      ∑ j ∈ range J, (hingeWeight L k j : ℚ) * putGap g L q u v j := by
  unfold localGap putGap
  rw [← iid_gain, gain_eq_puts _ _ _ J L k hL, gain_eq_puts _ _ _ J L k hL,
    ←sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- Explicit signed densities used in the finite-grid and analytic certificates. -/
theorem putGap_one (g L u v : ℕ) :
    putGap g L 0 u v 1 =
      misses g ^ L - (1-(u:ℚ)/g)*(1-(v:ℚ)/g) := by
  have hi : put (range (L+1)) (iid g L) id 1 = misses g ^ L := by
    unfold put
    rw [sum_eq_single 0]
    · simp [iid, binMass]
    · intro b hb hn
      have hz : 1-b=0 := by omega
      simp [hz]
    · simp
  unfold putGap
  rw [hi]
  simp [put, Fintype.sum_prod_type, slots, fourMass, bernMass]

theorem putGap_two (g L u v : ℕ) :
    putGap g L 0 u v 2 =
      2*(misses g)^L + (L:ℚ)*hit g*(misses g)^(L-1)
        - (1-(u:ℚ)/g)*(2-(v:ℚ)/g) := by
  have hi : put (range (L+1)) (iid g L) id 2 =
      2*(misses g)^L + (L:ℚ)*hit g*(misses g)^(L-1) := by
    cases L with
    | zero => simp [put, iid, binMass]
    | succ m =>
      unfold put
      rw [sum_range_succ', sum_range_succ']
      have hzero : ∀ k : ℕ, 2-(k+1+1)=0 := by intro k; omega
      simp [hzero, iid, binMass]
      ring
  unfold putGap
  rw [hi]
  simp [put,Fintype.sum_prod_type, slots, fourMass, bernMass]
  ring

theorem localGap_zero (g L q u v : ℕ) : localGap g L 0 q u v = 0 := by
  simp [localGap,gain,four_sum]

theorem slots_le_or_zero (g q u v : ℕ) (hg : 0< g) (i : Bool × Bool) :
    slots q i ≤ q*g+2*u+v ∨ fourMass g u v i = 0 := by
  have hq : q ≤ q*g := by simpa using (Nat.mul_le_mul_left q hg)
  obtain ⟨a,b⟩ := i
  cases a <;> cases b <;> by_cases hu : u=0 <;> by_cases hv : v=0 <;>
    simp [slots,fourMass,bernMass,hu,hv] <;> omega

theorem localGap_one (g q u v : ℕ) (hg : 0 < g) :
    localGap g (q*g+2*u+v) 1 q u v = 0 := by
  let L := q*g+2*u+v
  have H : gain univ (fourMass g u v) (slots q) L 1 =
      (L:ℚ)*(∑ i, fourMass g u v i) - ∑ i, fourMass g u v i*(slots q i:ℚ) := by
    simp only [gain, Nat.choose_one_right]
    rw [mul_sum, ←sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    rcases slots_le_or_zero g q u v hg i with h | h
    · rw [Nat.cast_sub h]; ring
    · simp [h]
  change (L.choose 1:ℚ)*(misses g)^1-gain _ _ _ _ _=0
  rw [H,four_sum,four_mean g q u v (by omega),Nat.choose_one_right,pow_one]
  change (L:ℚ)*misses g - ((L:ℚ)*1 - (L:ℚ)*hit g) = 0
  unfold misses
  ring

/-- Direct two-put reduction on the actual hypergeometric support. Only
monotonicity on the grid is needed, so zero extension beyond the support is
irrelevant. The increasing weight includes the coefficient of the exterior
polynomial at the prescribed lower monomial. -/
theorem localGap_nonneg_of_two_puts {X : Type*} [Preorder X]
    (grid : Finset X) (w f : X → ℚ) (g J : ℕ) (hg : 0< g)
    (u v : X → ℕ) (L : X → ℕ) (hdef : ∀ x ∈ grid, L x=2*u x+v x)
    (bound : ∀ x ∈ grid, L x ≤ J) (hL : MonotoneOn L (grid : Set X))
    (hw : ∀ x ∈ grid, 0≤ w x) (hf : ∀ x ∈ grid, 0≤ f x)
    (hfm : MonotoneOn f (grid : Set X))
    (h12 : ∀ j ∈ ({1,2}:Finset ℕ), ∀ H : X → ℚ,
      (∀ x ∈ grid, 0 ≤ H x) → MonotoneOn H (grid : Set X) →
      0 ≤ ∑ x ∈ grid, w x * H x * putGap g (L x) 0 (u x) (v x) j)
    (d : ℕ) :
    0 ≤ ∑ x ∈ grid, w x*f x*localGap g (L x) d 0 (u x) (v x) := by
  classical
  rcases d with _ | d
  · simp [localGap_zero]
  rcases d with _ | k
  · apply sum_nonneg
    intro x hx
    rw [hdef x hx,show 2*u x+v x=0*g+2*u x+v x by omega,
      localGap_one g 0 _ _ hg, mul_zero]
  have expand : (∑ x ∈ grid, w x*f x*localGap g (L x) (k+2) 0 (u x) (v x)) =
      ∑ j ∈ range J, ∑ x ∈ grid, w x*(f x*(hingeWeight (L x) k j:ℚ))*
        putGap g (L x) 0 (u x) (v x) j := by
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    rw [localGap_expansion _ _ _ _ _ _ _ (bound x hx), mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [expand]
  apply sum_nonneg
  intro j hj
  by_cases hsmall : j=1 ∨ j=2
  · apply h12 j (by simpa using hsmall)
    · intro x hx
      exact mul_nonneg (hf x hx) (Nat.cast_nonneg _)
    · intro x hx y hy hxy
      exact mul_le_mul (hfm hx hy hxy)
        (by exact_mod_cast hingeWeight_mono k j (hL hx hy hxy)) (Nat.cast_nonneg _) (hf y hy)
  · apply sum_nonneg
    intro x hx
    by_cases hj0 : j=0
    · subst j
      simp [putGap, put]
    · apply mul_nonneg (mul_nonneg (hw x hx) (mul_nonneg (hf x hx) (Nat.cast_nonneg _)))
      rw [hdef x hx]
      exact putGap_high _ _ _ _ hg (by omega)

end MO121687.TopHinge

end

section


namespace MO121687.Full
open Finset MvPolynomial
open MO121687.TopHinge (bernMass fourMass slots misses localGap)

def totalSlots (q g u v : ℕ) : ℕ := q*g+2*u+v

noncomputable def topElem {σ : Type*} (a t : Poly σ) (h e k : ℕ) : Poly σ :=
  elem ((a::List.replicate h t).map (·^e)) k

theorem miss_ratio (h : ℕ) : misses (h+1) = (h:ℚ)/(h+1) := by
  simp only [TopHinge.misses,TopHinge.hit,Nat.cast_add_one]
  field_simp
  ring

private theorem count_true (h k : ℕ) :
    (((h+1).choose (k+1):ℚ))*bernMass (h+1) (k+1) true = h.choose k := by
  have hc := Nat.add_one_mul_choose_eq h k
  have hc' : ((h:ℚ)+1)*(h.choose k:ℚ) = ((h+1).choose (k+1):ℚ)*((k:ℚ)+1) := by
    exact_mod_cast hc
  simp only [bernMass,if_true,Nat.cast_add_one]
  field_simp
  nlinarith

private theorem count_false (h k : ℕ) :
    (((h+1).choose k:ℚ))*bernMass (h+1) k false = h.choose k := by
  cases k with
  | zero => simp [bernMass]
  | succ k =>
    have ht := count_true h k
    rw [show bernMass (h+1) (k+1) false = 1-bernMass (h+1) (k+1) true by rfl,
      mul_sub,mul_one]
    rw [ht,Nat.choose_succ_succ,Nat.cast_add]
    ring

/-- Closed elementary sum for one lower predecessor and h equal top entries. -/
theorem topElem_flags {σ : Type*} (a t : Poly σ) (h e k : ℕ) :
    topElem a t h e k =
    (↑((h+1).choose k) : Poly σ) * ∑ i : Bool,
      C (bernMass (h+1) k i) * a^(e*i.toNat) * t^(e*(k-i.toNat)) := by
  cases k with
  | zero => simp [topElem,bernMass]
  | succ k =>
    simp only [topElem,List.map_cons,List.map_replicate,elem,elem_replicate]
    have hf := congrArg (C (σ:=σ) (R:=ℚ)) (count_false h (k+1))
    have ht := congrArg (C (σ:=σ) (R:=ℚ)) (count_true h k)
    simp only [map_mul,map_natCast] at hf ht
    rw [Fintype.sum_bool,mul_add]
    simp only [Bool.toNat_true,Bool.toNat_false,mul_one,mul_zero,pow_zero,mul_one,Nat.sub_zero,
      Nat.succ_sub_succ_eq_sub,←pow_mul]
    rw [← hf,← ht]
    ring

/-- Contribution of the top group after fixing both internal subset sizes. -/
noncomputable def selectedTop {σ : Type*} (a t : Poly σ) (h q u v : ℕ) : Poly σ :=
  (a*t^h)^q * topElem a t h 2 u * topElem a t h 1 v

theorem selectedTop_diag {σ : Type*} (a : Poly σ) (h q u v : ℕ) :
    selectedTop a a h q u v =
      ((h+1).choose u : Poly σ) * ((h+1).choose v : Poly σ)*a^(totalSlots q (h+1) u v) := by
  have H (e k : ℕ) : topElem a a h e k = ((h+1).choose k:Poly σ)*a^(e*k) := by
    rw [topElem,←List.replicate_succ,List.map_replicate,elem_replicate,←pow_mul]
  rw [selectedTop,H,H,totalSlots,one_mul,←pow_succ',←pow_mul]
  rw [Nat.mul_comm q (h+1),pow_add,pow_add]
  ring

private theorem slots_factor {σ : Type*} (a t : Poly σ) (h q u v : ℕ) (i j : Bool) :
    (a*t^h)^q*(C (bernMass (h+1) u i)*a^(2*i.toNat)*t^(2*(u-i.toNat)))*
      (C (bernMass (h+1) v j)*a^(1*j.toNat)*t^(1*(v-j.toNat))) =
    C (fourMass (h+1) u v (i,j))*a^(slots q (i,j))*t^(totalSlots q (h+1) u v-slots q (i,j)) := by
  by_cases hi : i.toNat ≤ u
  · by_cases hj : j.toNat ≤ v
    · have he : totalSlots q (h+1) u v - slots q (i,j) =
          h*q + 2*(u-i.toNat)+(v-j.toNat) := by
        unfold totalSlots slots
        simp only [Nat.mul_add,Nat.mul_one]
        rw [Nat.mul_comm q h]
        omega
      rw [he]
      simp only [fourMass,slots,map_mul,mul_pow,←pow_mul,pow_add,one_mul]
      ring
    · cases j <;> simp_all [fourMass,bernMass,Bool.toNat]
  · cases i <;> simp_all [fourMass,bernMass,Bool.toNat]

private theorem double_sum {A : Type*} [CommSemiring A] (B c e : A) (f g : Bool → A) :
    B*(c*∑ i,f i)*(e*∑ j,g j)=c*e*∑ i,∑ j,B*f i*g j := by
  simp only [Fintype.sum_bool]
  ring

theorem selectedTop_old {σ : Type*} (a t : Poly σ) (h q u v : ℕ) :
    selectedTop a t h q u v =
      ((h+1).choose u:Poly σ)*((h+1).choose v:Poly σ)*
      ∑ j : Bool×Bool, C (fourMass (h+1) u v j)*a^(slots q j)*t^(totalSlots q (h+1) u v-slots q j) := by
  rw [selectedTop,topElem_flags,topElem_flags,Fintype.sum_prod_type]
  let f (i : Bool) := C (bernMass (h+1) u i)*a^(2*i.toNat)*t^(2*(u-i.toNat))
  let e (j : Bool) := C (bernMass (h+1) v j)*a^(1*j.toNat)*t^(1*(v-j.toNat))
  refine (double_sum ((a*t^h)^q) ((h+1).choose u : Poly σ) ((h+1).choose v : Poly σ) f e).trans ?_
  apply congrArg (((h+1).choose u : Poly σ)*((h+1).choose v:Poly σ) * ·)
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => slots_factor a t h q u v i j

/-- After top averaging the scalar gain is exactly the four-atom local gap,
including both independent subset layers and q baseline copies per label. -/
theorem selectedTop_gain {σ : Type*} (a z : Poly σ) (h q u v : ℕ) :
    let g := h+1
    let L := totalSlots q g u v
    let t := a+C (misses g)*z
    selectedTop t t h q u v - selectedTop a (a+z) h q u v =
      (g.choose u:Poly σ)*(g.choose v:Poly σ)*
      ∑ d ∈ range (L+1), C (localGap g L d q u v)*a^(L-d)*z^d := by
  dsimp only
  rw [selectedTop_diag,selectedTop_old,←mul_sub]
  congr 1
  apply local_gain_identity
  · rfl
  · intro j _
    exact TopHinge.slots_le_or_zero _ _ _ _ (by omega) _

end MO121687.Full

end

section


namespace MO121687.Full
open MvPolynomial

theorem elem_over {A : Type*} [CommSemiring A] (xs : List A) (k : ℕ) (h : xs.length < k) :
    elem xs k = 0 := by
  induction xs generalizing k with
  | nil => cases k with | zero => simp at h | succ _ => rfl
  | cons x xs ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      simp only [List.length_cons] at h
      rw [elem,ih _ (by omega),ih _ (by omega),mul_zero,add_zero]

theorem recover_elem {σ : Type*} (xs : List (Poly σ)) (k : ℕ) :
    (xs.length.choose k : Poly σ)*elemMean xs k = elem xs k := by
  by_cases hk : k ≤ xs.length
  · have hn : (xs.length.choose k:ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
    rw [elemMean,←mul_assoc,←MvPolynomial.C_eq_coe_nat,←map_mul]
    simp [hn]
  · simp [elemMean,elem_over xs k (by omega)]

/-- Removing any number of exterior selections replaces them by powers of
the predecessor. The proof uses the one-deletion bound successively. -/
theorem elemMean_deletions {σ : Type*} (a : Poly σ) (xs : List (Poly σ))
    (ha : Positive a) (hp : ∀ x ∈ xs, Positive x) (hb : ∀ x ∈ xs, Below x a)
    {l k : ℕ} (hlk : l ≤ k) (hk : k ≤ xs.length) :
    Below (elemMean xs k) (a^(k-l)*elemMean xs l) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hlk
  induction j with
  | zero => simp [Below]
  | succ j ih =>
    have hs := elemMean_delete a xs hp hb (k:=l+j) (by omega)
    have hi := (ih (by omega) (by omega)).mul_right ha
    intro m
    apply (hs m).trans
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,pow_succ,mul_comm,mul_assoc,mul_left_comm] using hi m

theorem below_product {σ : Type*} {x y u v : Poly σ} (h : Below x y) (g : Below u v)
    (hu : Positive u) (hy : Positive y) : Below (x*u) (y*v) := by
  intro m
  apply (h.mul_right hu m).trans
  simpa [mul_comm] using g.mul_right hy m

noncomputable def exterior {σ : Type*} (pre : List (Poly σ)) (q s b : ℕ) (i : ℕ×ℕ) : Poly σ :=
  pre.prod^q * elemMean (pre.map (·^2)) (s-i.1) * elemMean pre (b-i.2)

def layerSupport (k g s : ℕ) : Finset ℕ :=
  (Finset.range (s+1)).filter (fun u => u ≤ g ∧ s-u ≤ k)

def grid (k g s b : ℕ) : Finset (ℕ×ℕ) := layerSupport k g s ×ˢ layerSupport k g b

theorem mem_grid {k g s b : ℕ} {i : ℕ×ℕ} :
    i ∈ grid k g s b ↔
      ((i.1 ≤ s ∧ i.1 ≤ g ∧ s-i.1 ≤ k) ∧ (i.2 ≤ b ∧ i.2 ≤ g ∧ b-i.2 ≤ k)) := by
  simp only [grid,layerSupport,Finset.mem_product,Finset.mem_filter,Finset.mem_range_succ_iff]

theorem list_prod_positive {σ : Type*} (xs : List (Poly σ)) (hp : ∀ x∈xs, Positive x) :
    Positive xs.prod := by
  induction xs with
  | nil => exact Positive.one
  | cons x xs ih =>
    rw [List.prod_cons]
    exact (hp x (by simp)).mul (ih (fun y hy => hp y (by simp [hy])))

theorem exterior_positive {σ : Type*} (pre : List (Poly σ)) (q s b : ℕ) (i : ℕ×ℕ)
    (hp : ∀ x∈pre, Positive x) : Positive (exterior pre q s b i) := by
  have hs : ∀ y∈pre.map (·^2), Positive y := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact (hp _ hx).pow 2
  exact (((list_prod_positive pre hp).pow q).mul (elemMean_positive _ hs _)).mul
    (elemMean_positive _ hp _)

noncomputable def exteriorTest {σ : Type*} (pre : List (Poly σ)) (a : Poly σ)
    (q g s b d : ℕ) (i : ℕ×ℕ) : Poly σ :=
  if d ≤ q*g+2*i.1+i.2 then exterior pre q s b i*a^(q*g+2*i.1+i.2-d) else 0

theorem exteriorTest_positive {σ : Type*} (pre : List (Poly σ)) (a : Poly σ)
    (q g s b d : ℕ) (i : ℕ×ℕ) (hp : ∀ x∈pre, Positive x) (ha : Positive a) :
    Positive (exteriorTest pre a q g s b d i) := by
  unfold exteriorTest
  split
  · exact (exterior_positive _ _ _ _ _ hp).mul (ha.pow _)
  · exact Positive.zero

theorem exteriorTest_mono {σ : Type*} (pre : List (Poly σ)) (a : Poly σ)
    (q g s b d : ℕ) (hp : ∀ x∈pre, Positive x) (ha : Positive a)
    (hb : ∀ x∈pre, Below x a) (m : σ →₀ ℕ) :
    MonotoneOn (fun i => (exteriorTest pre a q g s b d i).coeff m)
      (grid pre.length g s b : Set (ℕ×ℕ)) := by
  intro i hi j hj hij
  obtain ⟨⟨hi₁,_,hi₃⟩,⟨hi₄,_,hi₆⟩⟩ := mem_grid.mp hi
  obtain ⟨⟨hj₁,_,_⟩,⟨hj₄,_,_⟩⟩ := mem_grid.mp hj
  have hu := hij.1
  have hv := hij.2
  by_cases hd : d ≤ q*g+2*i.1+i.2
  · have hdj : d ≤ q*g+2*j.1+j.2 := by omega
    simp only [exteriorTest,if_pos hd,if_pos hdj]
    have hp₂ : ∀ y∈pre.map (·^2), Positive y := by
      intro y hy; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy; exact (hp _ hx).pow 2
    have hb₂ : ∀ y∈pre.map (·^2), Below y (a^2) := by
      intro y hy; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      simpa only [pow_two] using below_product (hb _ hx) (hb _ hx) (hp _ hx) ha
    have h₁ := elemMean_deletions (a^2) (pre.map (·^2)) (ha.pow 2) hp₂ hb₂
      (l:=s-j.1) (k:=s-i.1) (by omega) (by simpa only [List.length_map] using hi₃)
    have h₂ := elemMean_deletions a pre ha hp hb (l:=b-j.2) (k:=b-i.2) (by omega) hi₆
    have hh := below_product h₁ h₂ (elemMean_positive _ hp _)
      (((ha.pow 2).pow _).mul (elemMean_positive _ hp₂ _))
    have H := (hh.mul_right ((list_prod_positive pre hp).pow q)).mul_right (ha.pow (q*g+2*i.1+i.2-d))
    have he : q*g+2*j.1+j.2-d = 2*((s-i.1)-(s-j.1))+((b-i.2)-(b-j.2))+(q*g+2*i.1+i.2-d) := by omega
    rw [he,pow_add,pow_add,pow_mul]
    simpa only [exterior,mul_comm,mul_assoc,mul_left_comm] using H m
  · simpa [exteriorTest,hd] using exteriorTest_positive pre a q g s b d j hp ha m

end MO121687.Full

end

section


namespace MO121687.Full
open Finset MvPolynomial

theorem Below.refl {σ : Type*} (p : Poly σ) : Below p p := fun _ => le_rfl
theorem Below.trans {σ : Type*} {p q r : Poly σ} (h : Below p q) (g : Below q r) : Below p r :=
  fun m => (h m).trans (g m)

/-- Raising g-1 identical highest coordinates and their predecessor to their mean
preserves the sum of all inputs. -/
theorem merge_sum {σ : Type*} (a z : Poly σ) (h : ℕ) :
    a + h • (a+z) = (h+1) • (a+C ((h:ℚ)/(h+1))*z) := by
  have hc : C ((h:ℚ)+1)*C ((h:ℚ)/(h+1)) = (h:Poly σ) := by
    rw [← map_mul, show ((h:ℚ)+1)*((h:ℚ)/(h+1)) = h by field_simp, map_natCast]
  simp only [nsmul_eq_mul,Nat.cast_add_one,map_add,map_one,map_natCast] at hc ⊢
  calc
    _ = (↑h+1)*a+↑h*z := by ring
    _ = (↑h+1)*a+((↑h+1)*C ((h:ℚ)/(h+1)))*z := by rw [hc]
    _ = _ := by ring

/-- Strictly lower inputs are the prefix; the former top level is a+z.
The local inequality can be checked once with arbitrary positive
polynomials, then iterated without rebuilding a cumulative substitution. -/
def MergeCondition {σ : Type*} (n : ℕ) (F : List (Poly σ) → Poly σ) : Prop :=
  ∀ (pre : List (Poly σ)) (a z : Poly σ) (h : ℕ),
    pre.length+(h+1)=n → 0< h →
    (∀ x ∈ pre, Positive x) → (∀ x ∈ pre, Below x a) → Positive a → Positive z →
    Below (F (pre++a::List.replicate h (a+z)))
      (F (pre++List.replicate (h+1) (a+C ((h:ℚ)/(h+1))*z)))

private theorem collapse {σ : Type*} {n : ℕ} {F : List (Poly σ) → Poly σ}
    (step : MergeCondition n F) (pre : List (Poly σ)) (top : Poly σ) (h : ℕ)
    (hn : pre.length+h=n) (hh : 0< h) (ht : Positive top)
    (hp : ∀ x ∈ pre, Positive x) (hs : pre.Pairwise Below) (hb : ∀ x ∈ pre, Below x top) :
    ∃ u, (pre++List.replicate h top).sum = (List.replicate n u).sum ∧
      Below (F (pre++List.replicate h top)) (F (List.replicate n u)) := by
  induction pre using List.reverseRecOn generalizing top h with
  | nil =>
    have e : h = n := by simpa using hn
    subst h
    exact ⟨top,by simp,by simpa using (Below.refl (F (List.replicate n top)))⟩
  | append_singleton pre a ih =>
    have pn : pre.length+(h+1) = n := by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hn
    have ha := hp a (by simp)
    have hba := hb a (by simp)
    have ppos : ∀ x∈pre, Positive x := fun x hx => hp x (by simp [hx])
    have hpa : ∀ x∈pre, Below x a :=
      fun x hx => (List.pairwise_append.mp hs).2.2 x hx a (by simp)
    let z := top-a
    let p : ℚ := (h:ℚ)/(h+1)
    let u := a+C p*z
    have hz : Positive z := (below_iff _ _).mp hba
    have hz' : Positive (C p*z) := (Positive.const (by dsimp [p]; positivity)).mul hz
    have hu : Positive u := ha.add hz'
    have hau : Below a u := by
      rw [below_iff]
      simpa [u] using hz'
    have hstep := step pre a z h pn hh ppos hpa ha hz
    have hadd : a+z=top := by dsimp [z]; ring
    rw [hadd] at hstep
    obtain ⟨v,hv,hvle⟩ := ih u (h+1) pn (by omega) hu ppos
      (List.pairwise_append.mp hs).1 (fun x hx => (hpa x hx).trans hau)
    refine ⟨v,?_,?_⟩
    · have hsum := merge_sum a z h
      rw [hadd] at hsum
      change a+h • top=(h+1) • u at hsum
      simp only [List.sum_append,List.sum_cons,List.sum_nil,add_zero,List.sum_replicate] at hv ⊢
      rw [add_assoc,hsum]
      exact hv
    · simpa [List.append_assoc] using hstep.trans hvle

/-- Global averaging on any nonempty sorted positive list. -/
theorem global_average {σ : Type*} {n r : ℕ} {F : List (Poly σ) → Poly σ}
    (step : MergeCondition n F) (diag : ∀ u, F (List.replicate n u) = u^r)
    (xs : List (Poly σ)) (hlen : xs.length=n) (hn : 0< n)
    (hp : ∀ x∈xs, Positive x) (hs : xs.Pairwise Below) :
    Below (F xs) ((C (1/(n:ℚ))*xs.sum)^r) := by
  induction xs using List.reverseRecOn with
  | nil => simp at hlen; omega
  | append_singleton pre a _ =>
    have hlen' : pre.length+1 = n := by simpa using hlen
    have hc := collapse step pre a 1 hlen' (by decide) (hp a (by simp))
      (fun x hx => hp x (by simp [hx])) (List.pairwise_append.mp hs).1
      (fun x hx => (List.pairwise_append.mp hs).2.2 x hx a (by simp))
    obtain ⟨v,hv,hvle⟩ := hc
    simp only [List.replicate_one] at hv hvle
    rw [diag] at hvle
    have he : C (1/(n:ℚ))*(pre++[a]).sum = v := by
      have hnq : (n:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
      rw [hv,List.sum_replicate,nsmul_eq_mul,←mul_assoc,←MvPolynomial.C_eq_coe_nat,←map_mul]
      simp [hnq]
    rwa [he]

end MO121687.Full

end

section


/-! Finite upper-set comparisons for signed weight grids in MO 121687. -/

namespace MO121687.TopOrder

open scoped BigOperators

variable {α β 𝕜 : Type*} [Preorder α] [Preorder β]
variable [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- Being an upper set is understood relative to a finite support. -/
def UpperIn (s t : Finset α) : Prop :=
  ∀ ⦃i j⦄, i ∈ t → j ∈ s → i ≤ j → j ∈ t

/-- Every relative upper set has nonnegative signed mass. -/
def UpperMass {R : Type*} [AddCommMonoid R] [Preorder R] (s : Finset α) (w : α → R) : Prop :=
  ∀ t ⊆ s, UpperIn s t → 0 ≤ ∑ i ∈ t, w i

/-- Remove the lowest level of a nonnegative increasing test to pass from upper
set indicators to every nonnegative increasing test. -/
theorem weighted_sum_nonneg {s : Finset α} {w f : α → 𝕜}
    (hw : UpperMass s w) (hf : ∀ i ∈ s, 0 ≤ f i)
    (hmono : MonotoneOn f (s : Set α)) : 0 ≤ ∑ i ∈ s, f i * w i := by
  classical
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨a, ha, hmin⟩ := s.exists_min_image f hs
      let t := s.filter (fun i => f a < f i)
      have hts : t ⊆ s := Finset.filter_subset _ _
      have hlt : t ⊂ s := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨hts, ?_⟩
        intro heq
        have hat : a ∈ t := heq.symm ▸ ha
        simp [t] at hat
      have hut : UpperIn s t := by
        intro i j hi hj hij
        obtain ⟨his, hfi⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨hj, hfi.trans_le (hmono his hj hij)⟩
      have hwt : UpperMass t w := by
        intro u hu huu
        apply hw u (hu.trans hts)
        intro i j hi hj hij
        exact huu hi (hut (hu hi) hj hij) hij
      have hsmall := ih t hlt hwt
        (f := fun i => f i - f a)
        (fun i hit => sub_nonneg.mpr (hmin i (hts hit)))
        (fun i hi j hj hij => sub_le_sub_right (hmono (hts hi) (hts hj) hij) _)
      have htotal : 0 ≤ ∑ i ∈ s, w i := hw s (by rfl) (by intro i j hi hj hij; exact hj)
      have hsame : (∑ i ∈ t, (f i - f a) * w i) =
          ∑ i ∈ s, (f i - f a) * w i := by
        apply Finset.sum_subset hts
        intro i his hit
        have heq : f i = f a := by
          apply le_antisymm _ (hmin i his)
          exact le_of_not_gt (fun h => hit (Finset.mem_filter.mpr ⟨his, h⟩))
        rw [heq, sub_self, zero_mul]
      rw [hsame] at hsmall
      calc
        0 ≤ (∑ i ∈ s, (f i - f a) * w i) + f a * ∑ i ∈ s, w i :=
          add_nonneg hsmall (mul_nonneg (hf a ha) htotal)
        _ = ∑ i ∈ s, f i * w i := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp

omit [IsStrictOrderedRing 𝕜] in
/-- Restriction to an upper subset preserves the comparison. -/
theorem upperMass_restrict {s u : Finset α} {w : α → 𝕜}
    (hw : UpperMass s w) (hus : u ⊆ s) (hu : UpperIn s u) : UpperMass u w := by
  intro t htu ht
  apply hw t (htu.trans hus)
  intro i j hi hj hij
  exact ht hi (hu (htu hi) hj hij) hij

/-- An increasing likelihood multiplier transfers all upper-set inequalities. -/
theorem upperMass_mul {s : Finset α} {w r : α → 𝕜}
    (hw : UpperMass s w) (hr : ∀ i ∈ s, 0 ≤ r i)
    (hm : MonotoneOn r (s : Set α)) : UpperMass s (fun i => r i * w i) := by
  intro t hts ht
  exact weighted_sum_nonneg (upperMass_restrict hw hts ht)
    (fun i hi => hr i (hts hi)) (fun i hi j hj hij => hm (hts hi) (hts hj) hij)

/-- Signed-mass comparison in the usual two-measure form. -/
theorem test_sum_le {s : Finset α} {a b f : α → 𝕜}
    (hw : UpperMass s (fun i => b i - a i)) (hf : ∀ i ∈ s, 0 ≤ f i)
    (hm : MonotoneOn f (s : Set α)) :
    ∑ i ∈ s, f i * a i ≤ ∑ i ∈ s, f i * b i := by
  have h := weighted_sum_nonneg hw hf hm
  simpa only [mul_sub, Finset.sum_sub_distrib, sub_nonneg] using h

/-- Lift independent one-dimensional upper-set comparisons to any increasing
nonnegative test on their product. The total masses need not be normalized. -/
theorem product_test_sum_le {s : Finset α} {t : Finset β}
    {a b : α → 𝕜} {c d : β → 𝕜} {f : α → β → 𝕜}
    (hab : UpperMass s (fun i => b i - a i))
    (hcd : UpperMass t (fun j => d j - c j))
    (ha : ∀ i ∈ s, 0 ≤ a i) (hd : ∀ j ∈ t, 0 ≤ d j)
    (hf : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ f i j)
    (hmx : ∀ j ∈ t, MonotoneOn (fun i => f i j) (s : Set α))
    (hmy : ∀ i ∈ s, MonotoneOn (f i) (t : Set β)) :
    ∑ i ∈ s, (∑ j ∈ t, f i j * c j) * a i ≤
      ∑ i ∈ s, (∑ j ∈ t, f i j * d j) * b i := by
  calc
    _ ≤ ∑ i ∈ s, (∑ j ∈ t, f i j * d j) * a i := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (test_sum_le hcd (hf i hi) (hmy i hi)) (ha i hi)
    _ ≤ _ := by
      apply test_sum_le hab
      · intro i hi
        exact Finset.sum_nonneg (fun j hj => mul_nonneg (hf i hi j hj) (hd j hj))
      · intro i hi k hk hik
        exact Finset.sum_le_sum (fun j hj =>
          mul_le_mul_of_nonneg_right (hmx j hj hi hk hik) (hd j hj))

omit [IsStrictOrderedRing 𝕜] in
/-- On a finite chain, testing each tail suffices for every upper set. -/
theorem upperMass_of_tail_sums {ι : Type*} [LinearOrder ι] {s : Finset ι} {w : ι → 𝕜}
    (h : ∀ i ∈ s, 0 ≤ ∑ j ∈ s.filter (fun j => i ≤ j), w j) : UpperMass s w := by
  classical
  intro t hts ht
  by_cases hne : t.Nonempty
  · let i := t.min' hne
    have hi : i ∈ t := Finset.min'_mem _ _
    have heq : t = s.filter (fun j => i ≤ j) := by
      ext j
      constructor
      · intro hj
        exact Finset.mem_filter.mpr ⟨hts hj, t.min'_le j hj⟩
      · intro hj
        obtain ⟨hjs, hij⟩ := Finset.mem_filter.mp hj
        exact ht hi hjs hij
    rw [heq]
    exact h i (hts hi)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- A relative upper-set indicator is a nonnegative increasing test. -/
theorem upperMass_iff_tests {s : Finset α} {w : α → 𝕜} :
    UpperMass s w ↔ ∀ f : α → 𝕜, (∀ i ∈ s, 0 ≤ f i) → MonotoneOn f (s : Set α) →
      0 ≤ ∑ i ∈ s, f i * w i := by
  classical
  refine ⟨fun hw f hf hm => weighted_sum_nonneg hw hf hm, ?_⟩
  intro h t hts ht
  let f : α → 𝕜 := fun i => if i ∈ t then 1 else 0
  have hmono : MonotoneOn f (s : Set α) := by
    intro i hi j hj hij
    by_cases hit : i ∈ t
    · simp [f, hit, ht hit hj hij]
    · by_cases hjt : j ∈ t <;> simp [f, hit, hjt]
  have hsum := h f (by intro i hi; by_cases ht' : i ∈ t <;> simp [f, ht']) hmono
  have heq : s.filter (· ∈ t) = t := by ext i; simp [and_iff_right_of_imp (@hts i)]
  rw [← heq, Finset.sum_filter]
  simpa [f, ite_mul] using hsum

/-- Product upper set comparison for independent positive marginals. -/
theorem upperMass_product {s : Finset α} {t : Finset β}
    {a b : α → 𝕜} {c d : β → 𝕜}
    (hab : UpperMass s (fun i => b i - a i))
    (hcd : UpperMass t (fun j => d j - c j))
    (ha : ∀ i ∈ s, 0 ≤ a i) (hd : ∀ j ∈ t, 0 ≤ d j) :
    UpperMass (s ×ˢ t) (fun z => b z.1 * d z.2 - a z.1 * c z.2) := by
  rw [upperMass_iff_tests]
  intro f hf hm
  have hp := product_test_sum_le (f := fun i j => f (i,j)) hab hcd ha hd
    (by intro i hi j hj; exact hf _ (Finset.mem_product.mpr ⟨hi, hj⟩))
    (by
      intro j hj i hi k hk hik
      exact hm (Finset.mem_product.mpr ⟨hi,hj⟩) (Finset.mem_product.mpr ⟨hk,hj⟩) ⟨hik,le_rfl⟩)
    (by
      intro i hi j hj k hk hjk
      exact hm (Finset.mem_product.mpr ⟨hi,hj⟩) (Finset.mem_product.mpr ⟨hi,hk⟩) ⟨le_rfl,hjk⟩)
  simp_rw [Finset.sum_mul] at hp
  rw [Finset.sum_product]
  simp_rw [mul_sub, Finset.sum_sub_distrib, sub_nonneg]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hp

/-- A product reference can be reweighted separately in each axis. The target
marginals may vanish on lower tails, while reference marginals must be positive
on the listed finite supports. -/
theorem upperMass_product_reweight {s : Finset α} {t : Finset β}
    {u U : α → 𝕜} {v V : β → 𝕜} {w : α × β → 𝕜}
    (hu : ∀ i ∈ s, 0 < u i) (hv : ∀ j ∈ t, 0 < v j)
    (hU : ∀ i ∈ s, 0 ≤ U i) (hV : ∀ j ∈ t, 0 ≤ V j)
    (hxu : MonotoneOn (fun i => U i / u i) (s : Set α))
    (hxv : MonotoneOn (fun j => V j / v j) (t : Set β))
    (hw : UpperMass (s ×ˢ t) (fun z => u z.1 * v z.2 * w z)) :
    UpperMass (s ×ˢ t) (fun z => U z.1 * V z.2 * w z) := by
  let r : α × β → 𝕜 := fun z => (U z.1 / u z.1) * (V z.2 / v z.2)
  have hr {z} (hz : z ∈ s ×ˢ t) : 0 ≤ r z :=
    mul_nonneg (div_nonneg (hU _ (Finset.mem_product.mp hz).1) (hu _ (Finset.mem_product.mp hz).1).le)
      (div_nonneg (hV _ (Finset.mem_product.mp hz).2) (hv _ (Finset.mem_product.mp hz).2).le)
  have hm : MonotoneOn r (↑(s ×ˢ t) : Set (α × β)) := by
    intro z hz zz hzz hle
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hz
    obtain ⟨hi',hj'⟩ := Finset.mem_product.mp hzz
    exact mul_le_mul (hxu hi hi' hle.1) (hxv hj hj' hle.2)
      (div_nonneg (hV _ hj) (hv _ hj).le) (div_nonneg (hU _ hi') (hu _ hi').le)
  have h := upperMass_mul hw (fun z hz => hr hz) hm
  intro q hq hh
  refine (h q hq hh).trans_eq (Finset.sum_congr rfl ?_)
  intro z hz
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp (hq hz)
  dsimp [r]
  field_simp [(hu _ hi).ne', (hv _ hj).ne']

/-- Adjacent cross products suffice for monotone likelihood ratios even when
the target weights have initial zeros. -/
theorem monotoneOn_ratio_Icc {lo hi : ℕ} {u U : ℕ → 𝕜}
    (hu : ∀ i ∈ Set.Icc lo hi, 0 < u i)
    (h : ∀ i, lo ≤ i → i < hi → U i * u (i+1) ≤ U (i+1) * u i) :
    MonotoneOn (fun i => U i / u i) (Set.Icc lo hi) := by
  intro i hi' j hj hij
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have hj' : j ∈ Set.Icc lo hi := ⟨hi'.1.trans hij,Nat.le_of_succ_le hj.2⟩
    exact (ih hj').trans ((div_le_div_iff₀ (hu j hj') (hu _ hj)).mpr (h j hj'.1 hj.2))

/-- Deleting zero-mass points preserves an upper-set comparison, even if the
remaining support is not itself an upper set. -/
theorem upperMass_support {R : Type*} [AddCommMonoid R] [Preorder R] {s t : Finset α}
    {w : α → R} (h : UpperMass s w) (ht : t ⊆ s)
    (hz : ∀ i ∈ s, i ∉ t → w i = 0) : UpperMass t w := by
  classical
  intro q hq hh
  let v := s.filter fun j => ∃ i ∈ q, i ≤ j
  have hvs : v ⊆ s := Finset.filter_subset _ _
  have hqv : q ⊆ v := fun i hi => Finset.mem_filter.mpr ⟨ht (hq hi),i,hi,le_rfl⟩
  have hv : UpperIn s v := by
    intro i j hi hj hij
    obtain ⟨k,hk,hki⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨hj,k,hk,hki.trans hij⟩
  have heq : ∑ i ∈ q, w i = ∑ i ∈ v, w i := by
    apply Finset.sum_subset hqv
    intro i hi hni
    apply hz i (hvs hi)
    intro hit
    obtain ⟨k,hk,hki⟩ := (Finset.mem_filter.mp hi).2
    exact hni (hh hk hit hki)
  rw [heq]
  exact h v hvs hv

/-- Extending a verified core grid by nonnegative masses is valid even when
the new points have no likelihood ratio against the reference core. -/
theorem upperMass_nonneg_extension {s t : Finset α} {w : α → 𝕜}
    (h : UpperMass t w) (ht : t ⊆ s) (hz : ∀ i ∈ s, i ∉ t → 0 ≤ w i) :
    UpperMass s w := by
  classical
  intro q hq hh
  have hqt : UpperIn t (q ∩ t) := by
    intro i j hi hj hij
    exact Finset.mem_inter.mpr ⟨hh (Finset.mem_inter.mp hi).1 (ht hj) hij,hj⟩
  refine (h (q ∩ t) Finset.inter_subset_right hqt).trans ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
  intro i hi hin
  apply hz i (hq hi)
  exact fun hit => hin (Finset.mem_inter.mpr ⟨hi,hit⟩)

end MO121687.TopOrder

end

section


namespace MO121687.Full
open Finset MvPolynomial
open MO121687.TopHinge (fourMass slots misses localGap)
open MO121687.TopOrder (UpperMass weighted_sum_nonneg)

noncomputable def component {σ : Type*} (q s b : ℕ) (xs : List (Poly σ)) : Poly σ :=
  xs.prod^q*elem (xs.map (·^2)) s*elem xs b

def region (s b : ℕ) := range (s+1) ×ˢ range (b+1)

noncomputable def rawExt {σ : Type*} (pre : List (Poly σ)) (q s b : ℕ) (i : ℕ×ℕ) :=
  pre.prod^q*elem (pre.map (·^2)) (s-i.1)*elem pre (b-i.2)

/-- Partition the two global elementary sums by their numbers of selected
top labels. This is the exact fixed-size conditioning step. -/
theorem component_split {σ : Type*} (pre : List (Poly σ)) (a t : Poly σ)
    (h q s b : ℕ) :
    component q s b (pre++a::List.replicate h t) =
      ∑ i ∈ region s b, rawExt pre q s b i * selectedTop a t h q i.1 i.2 := by
  unfold component
  rw [List.map_append,elem_append,elem_append,List.prod_append,List.prod_cons,List.prod_replicate,mul_pow]
  rw [region,sum_product]
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm (s:=range (b+1))]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  unfold rawExt selectedTop
  simp only [topElem,List.map_cons,List.map_replicate,pow_one]
  ring

def layerWeight (k g s u : ℕ) : ℚ := (g.choose u:ℚ)*(k.choose (s-u):ℚ)
def gridWeight (k g s b : ℕ) (i : ℕ×ℕ) := layerWeight k g s i.1 * layerWeight k g b i.2

theorem exterior_weight {σ : Type*} (pre : List (Poly σ)) (q g s b : ℕ) (i : ℕ×ℕ) :
    rawExt pre q s b i * (g.choose i.1:Poly σ)*(g.choose i.2:Poly σ) =
      C (gridWeight pre.length g s b i)*exterior pre q s b i := by
  have h₁ := recover_elem (pre.map (·^2)) (s-i.1)
  have h₂ := recover_elem pre (b-i.2)
  simp only [List.length_map] at h₁
  unfold rawExt gridWeight layerWeight exterior
  simp only [map_mul,map_natCast]
  rw [←h₁,←h₂]
  ring

private theorem gain_beyond {g q u v d L : ℕ} (h : L < d) :
    localGap g L d q u v = 0 := by
  unfold localGap TopHinge.gain
  rw [Nat.choose_eq_zero_of_lt h]
  simp only [Nat.cast_zero,zero_mul,zero_sub,neg_eq_zero]
  apply sum_eq_zero
  intro j _
  simp [Nat.choose_eq_zero_of_lt (show L-slots q j < d by omega)]

private theorem weight_outside {k g s b : ℕ} {i : ℕ×ℕ} (hi : i ∈ region s b)
    (hn : i ∉ grid k g s b) : gridWeight k g s b i = 0 := by
  have h := mem_product.mp hi
  have hu := mem_range_succ_iff.mp h.1
  have hv := mem_range_succ_iff.mp h.2
  rw [mem_grid] at hn
  by_cases hgu : i.1 ≤ g
  · by_cases hku : s-i.1 ≤ k
    · by_cases hgv : i.2 ≤ g
      · have hkv : k < b-i.2 := by omega
        simp [gridWeight,layerWeight,Nat.choose_eq_zero_of_lt hkv]
      · simp [gridWeight,layerWeight,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hgv)]
    · simp [gridWeight,layerWeight,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hku)]
  · simp [gridWeight,layerWeight,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hgu)]

/-- The condition used by the finite upper-set certificates and the
unrestricted analytic ranges. The weights are unnormalized counts. -/
def ComponentCertificate (k g q s b : ℕ) : Prop :=
  ∀ d ≤ q*g+2*s+b, UpperMass (grid k g s b) (fun i =>
    gridWeight k g s b i * localGap g (totalSlots q g i.1 i.2) d q i.1 i.2)

theorem component_gain_identity {σ : Type*} (pre : List (Poly σ)) (a z : Poly σ)
    (h q s b : ℕ) :
    let g := h+1
    let t := a+C (misses g)*z
    component q s b (pre++List.replicate g t) - component q s b (pre++a::List.replicate h (a+z)) =
      ∑ d ∈ range (q*g+2*s+b+1),
      (∑ i ∈ grid pre.length g s b,
        C (gridWeight pre.length g s b i * localGap g (totalSlots q g i.1 i.2) d q i.1 i.2) *
        exteriorTest pre a q g s b d i)*z^d := by
  let g := h+1
  let D := q*g+2*s+b
  let t := a+C (misses g)*z
  let R := region s b
  let W := gridWeight pre.length g s b
  let E := exterior pre q s b
  let L := fun i : ℕ×ℕ => totalSlots q g i.1 i.2
  let prob := fun i : ℕ×ℕ => fourMass g i.1 i.2
  have hL i (hi : i ∈ R) : L i ≤ D := by
    have h := mem_product.mp hi
    have hu := mem_range_succ_iff.mp h.1
    have hv := mem_range_succ_iff.mp h.2
    dsimp [L,D,totalSlots]; omega
  have hcond i (_hi : i ∈ R) j (_hj : j ∈ (univ : Finset (Bool×Bool))) :
      slots q j ≤ L i ∨ prob i j=0 := TopHinge.slots_le_or_zero _ _ _ _ (by dsimp [g]; omega) _
  have hex := grouped_gain_identity R univ W E (fun _ => slots q) prob a z (misses g) L D hL hcond
  have hrow (i : ℕ×ℕ) :
      rawExt pre q s b i*selectedTop t t h q i.1 i.2 -
      rawExt pre q s b i*selectedTop a (a+z) h q i.1 i.2 =
      C (W i)*E i*(t^(L i) -
        ∑ j, C (prob i j)*a^(slots q j)*(a+z)^(L i-slots q j)) := by
    rw [selectedTop_diag,selectedTop_old,←mul_sub,←mul_sub]
    rw [←exterior_weight pre q g s b i]
    dsimp [g,L]
    ring
  change component q s b (pre++List.replicate (h+1) t) - _ = _
  rw [List.replicate_succ,component_split,component_split,←sum_sub_distrib]
  rw [sum_congr rfl (fun i _ => hrow i),hex]
  apply sum_congr rfl
  intro d _
  congr 1
  change (∑ i ∈ R, C (W i * localGap g (L i) d q i.1 i.2)*(E i*a^(L i-d))) = _
  symm
  apply sum_subset_zero_on_sdiff
  · intro i hi
    obtain ⟨⟨hu,_,_⟩,⟨hv,_,_⟩⟩ := mem_grid.mp hi
    exact mem_product.mpr ⟨mem_range_succ_iff.mpr hu,mem_range_succ_iff.mpr hv⟩
  · intro i hi
    have hz : W i = 0 := weight_outside (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
    rw [hz,zero_mul,map_zero,zero_mul]
  · intro i _
    change C (W i*localGap g (L i) d q i.1 i.2)*exteriorTest pre a q g s b d i =
      C (W i*localGap g (L i) d q i.1 i.2)*(E i*a^(L i-d))
    by_cases hd : d ≤ L i
    · rw [show exteriorTest pre a q g s b d i = E i*a^(L i-d) from if_pos hd]
    · have hz := gain_beyond (g:=g) (q:=q) (u:=i.1) (v:=i.2) (Nat.lt_of_not_ge hd)
      rw [hz,mul_zero,map_zero,zero_mul,zero_mul]

theorem component_merge {σ : Type*} (pre : List (Poly σ)) (a z : Poly σ)
    (h q s b : ℕ) (hp : ∀ x ∈ pre, Positive x) (hb : ∀ x ∈ pre, Below x a)
    (ha : Positive a) (hz : Positive z) (cert : ComponentCertificate pre.length (h+1) q s b) :
    Below (component q s b (pre++a::List.replicate h (a+z)))
      (component q s b (pre++List.replicate (h+1) (a+C ((h:ℚ)/(h+1))*z))) := by
  rw [below_iff,←miss_ratio,component_gain_identity]
  apply Positive.sum
  intro d hd
  apply Positive.mul _ (hz.pow d)
  intro m
  rw [coeff_sum]
  simp only [coeff_C_mul]
  have H := weighted_sum_nonneg (cert d (mem_range_succ_iff.mp hd))
    (fun i _ => exteriorTest_positive pre a q (h+1) s b d i hp ha m)
    (exteriorTest_mono pre a q (h+1) s b d hp ha hb m)
  simpa only [mul_comm] using H

end MO121687.Full

end

section


namespace MO121687.Full
open MvPolynomial

/-- A local merge is required only while at least cut lower inputs remain. -/
def MergeUntil {σ : Type*} (n cut : ℕ) (F : List (Poly σ) → Poly σ) : Prop :=
  ∀ (pre : List (Poly σ)) (a z : Poly σ) (h : ℕ),
    pre.length+(h+1)=n → cut ≤ pre.length → 0< h →
    (∀ x ∈ pre, Positive x) → (∀ x ∈ pre, Below x a) → Positive a → Positive z →
    Below (F (pre++a::List.replicate h (a+z)))
      (F (pre++List.replicate (h+1) (a+C ((h:ℚ)/(h+1))*z)))

def TerminalBound {σ : Type*} (n r cut : ℕ) (F : List (Poly σ) → Poly σ) : Prop :=
  ∀ (pre : List (Poly σ)) (top : Poly σ) (h : ℕ), pre.length+h=n → pre.length=cut → 0< h →
    (∀ x∈pre, Positive x) → pre.Pairwise Below → (∀ x∈pre, Below x top) → Positive top →
    Below (F (pre++List.replicate h top))
      ((C (1/(n:ℚ))*(pre++List.replicate h top).sum)^r)

private theorem collapse_until {σ : Type*} {n r cut : ℕ} {F : List (Poly σ) → Poly σ}
    (step : MergeUntil n cut F) (terminal : TerminalBound n r cut F)
    (pre : List (Poly σ)) (top : Poly σ) (h : ℕ)
    (hn : pre.length+h=n) (hc : cut ≤ pre.length) (hh : 0< h) (ht : Positive top)
    (hp : ∀ x ∈ pre, Positive x) (hs : pre.Pairwise Below) (hb : ∀ x ∈ pre, Below x top) :
    Below (F (pre++List.replicate h top)) ((C (1/(n:ℚ))*(pre++List.replicate h top).sum)^r) := by
  induction pre using List.reverseRecOn generalizing top h with
  | nil => exact terminal [] top h hn (by simp at hc; simp [hc]) hh hp hs hb ht
  | append_singleton pre a ih =>
    by_cases he : (pre++[a]).length = cut
    · exact terminal _ _ _ hn he hh hp hs hb ht
    have hlen : (pre++[a]).length=pre.length+1 := by simp
    have pn : pre.length+(h+1)=n := by omega
    have pcut : cut ≤ pre.length := by omega
    have ha := hp a (by simp)
    have hba := hb a (by simp)
    have ppos : ∀ x∈pre, Positive x := fun x hx => hp x (by simp [hx])
    have hpa : ∀ x∈pre, Below x a :=
      fun x hx => (List.pairwise_append.mp hs).2.2 x hx a (by simp)
    let z := top-a
    let p : ℚ := (h:ℚ)/(h+1)
    let u := a+C p*z
    have hz : Positive z := (below_iff _ _).mp hba
    have hz' : Positive (C p*z) := (Positive.const (by dsimp [p]; positivity)).mul hz
    have hau : Below a u := by rw [below_iff]; simpa [u] using hz'
    have hstep := step pre a z h pn pcut hh ppos hpa ha hz
    have hadd : a+z=top := by dsimp [z]; ring
    rw [hadd] at hstep
    have H := ih u (h+1) pn pcut (by omega) (ha.add hz') ppos
      (List.pairwise_append.mp hs).1 (fun x hx => (hpa x hx).trans hau)
    have heq : ((pre++[a])++List.replicate h top).sum = (pre++List.replicate (h+1) u).sum := by
      have hh := merge_sum a z h
      rw [hadd] at hh
      change a+h • top = (h+1) • u at hh
      simp only [List.sum_append,List.sum_cons,List.sum_nil,add_zero,List.sum_replicate,add_assoc,hh]
    rw [heq]
    simpa [List.append_assoc] using hstep.trans H

/-- With cut=2 only the three-level endpoint needs a direct certificate;
the largest averaging group used has n-2 labels. -/
theorem global_average_until {σ : Type*} {n r cut : ℕ} {F : List (Poly σ) → Poly σ}
    (step : MergeUntil n cut F) (terminal : TerminalBound n r cut F)
    (xs : List (Poly σ)) (hlen : xs.length=n) (hcut : cut < n)
    (hp : ∀ x∈xs, Positive x) (hs : xs.Pairwise Below) :
    Below (F xs) ((C (1/(n:ℚ))*xs.sum)^r) := by
  induction xs using List.reverseRecOn with
  | nil => simp at hlen; omega
  | append_singleton pre a _ =>
    have hlen' : pre.length+1 = n := by simpa using hlen
    simpa only [List.replicate_one] using
      collapse_until step terminal pre a 1 hlen' (by omega) (by decide) (hp a (by simp))
        (fun x hx => hp x (by simp [hx])) (List.pairwise_append.mp hs).1
        (fun x hx => (List.pairwise_append.mp hs).2.2 x hx a (by simp))

end MO121687.Full

end

section


namespace MO121687.Full
open Finset MvPolynomial

/-- The ordinary binomial polynomial for the repeated coordinates, with the
summand omitted when more distinguished coordinates were picked than allowed. -/
def tailTerm {R : Type*} [CommSemiring R] (h s l : ℕ) (c : R) : R :=
  if l ≤ s then (h.choose (s-l):R)*c^(s-l) else 0

def threeElem {R : Type*} [CommSemiring R] (h s : ℕ) (a b c : R) : R :=
  tailTerm h s 0 c + a * tailTerm h s 1 c + b * tailTerm h s 1 c +
    a*b * tailTerm h s 2 c

theorem elem_three {R : Type*} [CommSemiring R] (a b c : R) (h s : ℕ) :
    elem (a::b::List.replicate h c) s = threeElem h s a b c := by
  cases s with
  | zero => simp [threeElem,tailTerm]
  | succ s =>
    cases s with
    | zero => simp [threeElem,tailTerm,elem,elem_replicate]; ring
    | succ k =>
      simp [threeElem,tailTerm,elem,elem_replicate]
      ring

/-- Four indicator-indexed terms, as used by monomial certificates. -/
theorem threeElem_flags {R : Type*} [CommSemiring R] (a b c : R) (h s : ℕ) :
    threeElem h s a b c =
      ∑ i ∈ range 2, ∑ j ∈ range 2, a^i*b^j*tailTerm h s (i+j) c := by
  simp [threeElem,sum_range_succ]
  ring

end MO121687.Full

end

section


namespace MO121687.TopHinge

open Finset

theorem misses_nonneg (g : ℕ) (hg : 0< g) : 0 ≤ misses g := by
  have h : (1:ℚ) ≤ g := by exact_mod_cast hg
  exact sub_nonneg.mpr ((div_le_one (by positivity : (0:ℚ)< g)).mpr h)

private theorem nat_choose_three_rat (n : ℕ) :
    6 * (n.choose 3 : ℚ) = (n:ℚ)*(n-1)*(n-2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  norm_num [Nat.descFactorial_succ, Nat.factorial_succ] at h
  cases n with
  | zero => norm_num
  | succ n =>
    cases n with
    | zero => norm_num [Nat.choose]
    | succ n =>
      push_cast
      have hn : n *((n+1)*(n+2)) = 6*(n+2).choose 3 := by simpa using h
      have hr : (n:ℚ) *((n+1)*(n+2)) = 6*((n+2).choose 3:ℚ) := by exact_mod_cast hn
      linarith only [hr]

/-- Numerator for the probability of avoiding a color with 1 or 3 copies,
with k of the L slots left undrawn. -/
private def num (g u L k : ℚ) : ℚ :=
  (g-u)*k*(L-1)*(L-2) + u*k*(k-1)*(k-2)

private theorem num_step (g u d k : ℕ) (hg : 2≤ g) (hu : u≤ g)
    (hk : 1≤ k) (hL : k + d = g+2*u) :
    (g:ℚ)*num g u (g+2*u) (k-1) ≤ (g-1)*num g u (g+2*u) k := by
  have HG : (2:ℚ) ≤ g := by exact_mod_cast hg
  have HU : (u:ℚ) ≤ g := by exact_mod_cast hu
  have HK : (1:ℚ) ≤ k := by exact_mod_cast hk
  have HL : (k:ℚ)+d=g+2*u := by exact_mod_cast hL
  by_cases hkg : k ≤ g
  · have HKG : (k:ℚ)≤ g := by exact_mod_cast hkg
    have hf : 0 ≤ ((k:ℚ)-1)*(k-2) := by
      by_cases he : k=1
      · subst k; norm_num
      · exact mul_nonneg (by linarith) (by exact_mod_cast (show 0 ≤ (k:ℤ)-2 by omega))
    have hA := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr HKG)
        (sub_nonneg.mpr HU)) (show 0 ≤ (g:ℚ)+2*u-1 by linarith))
        (show 0 ≤ (g:ℚ)+2*u-2 by linarith)
    have hB := mul_nonneg (mul_nonneg (show (0:ℚ) ≤ u by positivity)
      (show (0:ℚ) ≤ 3*g-k by linarith)) hf
    unfold num
    linarith only [add_nonneg hA hB]
  · have h1 : (0:ℚ)≤2*u-d := by exact_mod_cast (show (0:ℤ)≤2*u-d by omega)
    have h2 : (0:ℚ)≤4*u-d-3 := by exact_mod_cast (show (0:ℤ)≤4*u-d-3 by omega)
    have ha := mul_nonneg (mul_nonneg (show (0:ℚ)≤ g by positivity)
        (show 0≤(g:ℚ)-1 by linarith)) (show 0≤(g:ℚ)-2 by linarith)
    have hb := mul_nonneg (mul_nonneg (show (0:ℚ)≤ u by positivity) h1) h2
    have H := mul_nonneg (show (0:ℚ)≤ d by positivity) (add_nonneg ha hb)
    have hk' : (k:ℚ)=g+2*u-d := by linarith
    rw [hk']
    unfold num
    linarith only [H]

private theorem num_bound (g u d : ℕ) (hg : 2≤ g) (hu : u≤ g) (hd : d≤ g+2*u) :
    num g u (g+2*u) (g+2*u-d : ℕ) ≤
      num g u (g+2*u) (g+2*u) * (misses g)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    let k := g+2*u-d
    have hk : 0< k := by dsimp [k]; omega
    have hstep := num_step g u d k hg hu hk (by dsimp [k]; omega)
    have hcast : ((g+2*u-(d+1):ℕ):ℚ) = (k:ℚ)-1 := by
      rw [show g+2*u-(d+1)=k-1 by dsimp [k]; omega, Nat.cast_sub hk]; simp
    rw [hcast]
    calc
      _ ≤ num g u (g+2*u) k * misses g := by
        apply (le_of_mul_le_mul_left _ (by positivity : 0<(g:ℚ)))
        have ha : (g:ℚ)*misses g = g-1 := by
          unfold misses hit
          field_simp
        calc
          _ ≤ _ := hstep
          _ = _ := by rw [← ha]; ring
      _ ≤ _ := by
        rw [pow_succ, ←mul_assoc]
        exact mul_le_mul_of_nonneg_right (ih (by omega)) (misses_nonneg _ (by omega))


/-- A single uniformly selected layer, after removal of one distinguished color. -/
def singleGain (g v d : ℕ) : ℚ :=
  (1-(v:ℚ)/g)*(v.choose d:ℚ) + ((v:ℚ)/g)*((v-1).choose d:ℚ)

/-- The layer placing one copy on every color and two extra copies on u colors. -/
def coreGain (g u d : ℕ) : ℚ :=
  (1-(u:ℚ)/g)*((g+2*u-1).choose d:ℚ) + ((u:ℚ)/g)*((g+2*u-3).choose d:ℚ)

private theorem miss_bernoulli (g d : ℕ) (hg : 0< g) :
    1-(d:ℚ)/g ≤ (misses g)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      _ ≤ (1-(d:ℚ)/g)*misses g := by
        unfold misses hit
        push_cast
        field_simp
        linarith only [show (0:ℚ)≤ d by positivity]
      _ ≤ _ := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right ih (misses_nonneg _ hg)

theorem singleGain_le (g v d : ℕ) (hg : 0< g) :
    singleGain g v d ≤ (v.choose d:ℚ)*(misses g)^d := by
  by_cases hd : d≤ v
  · have hnat := disjoint_choose v 1 d
    simp only [Nat.choose_one_right] at hnat
    have h : (v:ℚ)*((v-1).choose d:ℚ) = (v.choose d:ℚ)*(v-d) := by
      rw [← Nat.cast_sub hd]
      exact_mod_cast hnat
    have eqn : singleGain g v d = (v.choose d:ℚ)*(1-d/g) := by
      unfold singleGain
      field_simp
      linear_combination h
    rw [eqn]
    exact mul_le_mul_of_nonneg_left (miss_bernoulli g d hg) (Nat.cast_nonneg _)
  · simp [singleGain, Nat.choose_eq_zero_of_lt (show v< d by omega),
      Nat.choose_eq_zero_of_lt (show v-1< d by omega)]

theorem coreGain_le (g u d : ℕ) (hg : 2≤ g) (hu : u≤ g) :
    coreGain g u d ≤ ((g+2*u).choose d:ℚ)*(misses g)^d := by
  by_cases hd : d≤ g+2*u
  swap
  · simp [coreGain, Nat.choose_eq_zero_of_lt (show g+2*u< d by omega),
      Nat.choose_eq_zero_of_lt (show g+2*u-1< d by omega),
      Nat.choose_eq_zero_of_lt (show g+2*u-3< d by omega)]
  by_cases huz : u=0
  · subst u
    have h := singleGain_le g g d (by omega)
    simpa [singleGain,coreGain, div_self (by positivity : (g:ℚ)≠0)] using h
  let L := g+2*u
  have Ldef : (L:ℚ)=g+2*u := by dsimp [L]; push_cast; rfl
  have hL : (2:ℚ)< L := by exact_mod_cast (show 2< L by dsimp [L]; omega)
  have hg' : (0:ℚ)< g := by positivity
  have hpos : 0 < (g:ℚ)*L*(L-1)*(L-2) := by
    apply mul_pos (mul_pos (mul_pos hg' (by linarith)) (by linarith)) (by linarith)
  have H := num_bound g u d hg hu hd
  have hchoose (c : ℕ) : (L.choose c:ℚ)*((L-c).choose d:ℚ) =
      (L.choose d:ℚ)*((L-d).choose c:ℚ) := by exact_mod_cast disjoint_choose L c d
  have hone := hchoose 1
  simp only [Nat.choose_one_right] at hone
  have hthree : (L:ℚ)*(L-1)*(L-2)*((L-3).choose d:ℚ) =
      (L.choose d:ℚ)*(L-d:ℕ)*((L-d:ℕ)-1:ℚ)*((L-d:ℕ)-2:ℚ) := by
    rw [← nat_choose_three_rat L]
    calc
      _ = (L.choose d:ℚ)*(6*((L-d).choose 3:ℚ)) := by linear_combination 6 * hchoose 3
      _ = _ := by rw [nat_choose_three_rat]; ring
  have hid : (g:ℚ)*L*(L-1)*(L-2)*coreGain g u d =
      (L.choose d:ℚ)*num g u L (L-d:ℕ) := by
    unfold coreGain
    change (g:ℚ)*L*(L-1)*(L-2)*((1-(u:ℚ)/g)*((L-1).choose d:ℚ) +
      ((u:ℚ)/g)*((L-3).choose d:ℚ)) = _
    unfold num
    field_simp
    linear_combination (g-u)*(L-1)*(L-2)*hone + u*hthree
  have H' : num g u L (L-d:ℕ) ≤ ((g:ℚ)*L*(L-1)*(L-2))*(misses g)^d := by
    have lhs : num g u L (L-d:ℕ) ≤ num g u L L * (misses g)^d := by
      convert H using 1 <;> rw [Ldef]
    rw [show num g u L L = (g:ℚ)*L*(L-1)*(L-2) from by unfold num; ring] at lhs
    exact lhs
  apply le_of_mul_le_mul_left _ hpos
  rw [hid]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left H' (show 0≤(L.choose d:ℚ) by positivity)
    _ = _ := by dsimp [L]; ring


/-- Coefficient convolution for two independent layers. Atoms whose number of
removed slots exceeds the layer length are permitted when their weights vanish. -/
theorem gain_independent_layers {A B : Type*} [Fintype A] [Fintype B]
    (w : A → ℚ) (t : B → ℚ) (a : A → ℕ) (b : B → ℕ) (L N d : ℕ)
    (ha : ∀ i, a i ≤ L ∨ w i = 0) (hb : ∀ j, b j ≤ N ∨ t j = 0) :
    gain univ (fun z : A × B => w z.1*t z.2) (fun z => a z.1+b z.2) (L+N) d =
      ∑ ij ∈ antidiagonal d, gain univ w a L ij.1 * gain univ t b N ij.2 := by
  classical
  have hv (i : A) (j : B) :
      w i*t j*((L+N-(a i+b j)).choose d:ℚ) =
        ∑ ij ∈ antidiagonal d, (w i*((L-a i).choose ij.1:ℚ))*
          (t j*((N-b j).choose ij.2:ℚ)) := by
    rcases ha i with ha | hw
    swap
    · simp [hw]
    rcases hb j with hb | ht
    swap
    · simp [ht]
    rw [show L+N-(a i+b j)=(L-a i)+(N-b j) by omega, Nat.add_choose_eq]
    push_cast
    rw [mul_sum]
    exact sum_congr rfl fun ij _ => by ring
  simp only [gain,Fintype.sum_prod_type]
  simp_rw [hv]
  calc
    _ = ∑ ij ∈ antidiagonal d, ∑ i, ∑ j, (w i*((L-a i).choose ij.1:ℚ))*
          (t j*((N-b j).choose ij.2:ℚ)) := by
            conv_rhs => rw [sum_comm]
            apply sum_congr rfl
            intro i hi
            rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro ij hij
      rw [sum_mul]
      exact sum_congr rfl fun i _ => (mul_sum ..).symm

theorem qOne_gain_convolution (g u v d : ℕ) (hg : 2≤ g) :
    gain univ (fourMass g u v) (slots 1) (g+2*u+v) d =
      ∑ ij ∈ antidiagonal d, coreGain g u ij.1 * singleGain g v ij.2 := by
  have ha (i : Bool) : 1+2*i.toNat ≤ g+2*u ∨ bernMass g u i=0 := by
    cases i <;> by_cases hu : u=0 <;> simp [bernMass,hu] <;> omega
  have hb (i : Bool) : i.toNat ≤ v ∨ bernMass g v i=0 := by
    cases i <;> by_cases hv : v=0 <;> simp [bernMass,hv]
    omega
  rw [show gain univ (fourMass g u v) (slots 1) (g+2*u+v) d =
      ∑ ij ∈ antidiagonal d, gain univ (bernMass g u) (fun i => 1+2*i.toNat) (g+2*u) ij.1 *
        gain univ (bernMass g v) Bool.toNat v ij.2 from
      gain_independent_layers _ _ _ _ _ _ _ ha hb]
  apply sum_congr rfl
  intro ij hij
  simp [gain, bernMass, coreGain, singleGain]
  ring

/-- The complete q=1 pointwise estimate. The proof covers all group sizes
uniformly by adjacent-degree contraction and independent-layer convolution. -/
theorem qOne_localGap_nonneg (g u v d : ℕ) (hg : 2≤ g) (hu : u≤ g) (hv : v≤ g) :
    0 ≤ localGap g (g+2*u+v) d 1 u v := by
  unfold localGap
  apply sub_nonneg.mpr
  rw [qOne_gain_convolution _ _ _ _ hg]
  have HG : (0:ℚ)< g := by positivity
  have HV : (v:ℚ)≤ g := by exact_mod_cast hv
  have Hm := misses_nonneg g (by omega)
  have hvp (k : ℕ) : 0≤ singleGain g v k := by
    have h : 0≤1-(v:ℚ)/g := sub_nonneg.mpr ((div_le_one HG).mpr HV)
    unfold singleGain
    positivity
  calc
    _ ≤ ∑ ij ∈ antidiagonal d, (((g+2*u).choose ij.1:ℚ)*(misses g)^ij.1)*
          ((v.choose ij.2:ℚ)*(misses g)^ij.2) := by
            apply sum_le_sum
            intro ij hij
            exact mul_le_mul (coreGain_le _ _ _ hg hu) (singleGain_le _ _ _ (by omega))
              (hvp _) (by positivity)
    _ = _ := by
      rw [Nat.add_choose_eq, Nat.cast_sum, sum_mul]
      apply sum_congr rfl
      intro ij hij
      have h := mem_antidiagonal.mp hij
      rw [← h, pow_add, Nat.cast_mul]
      ring

end MO121687.TopHinge

end

section


namespace MO121687.Full
open Finset MvPolynomial

def baseSlots (n s : ℕ) := 2*(n-1-s)
def baseline (n s : ℕ) := baseSlots n s / n
def singletons (n s : ℕ) := baseSlots n s % n

noncomputable def profile {σ : Type*} (n s : ℕ) (xs : List (Poly σ)) : Poly σ :=
  C (1/(n.choose (singletons n s):ℚ)) * component (baseline n s) s (singletons n s) xs

/-- All proper subsets grouped by cardinality, together with the second
empty-subset contribution from the full set. -/
noncomputable def mixture {σ : Type*} (n : ℕ) (xs : List (Poly σ)) : Poly σ :=
  C ((1/2:ℚ)^n) * (profile n 0 xs + ∑ s ∈ range n, profile n s xs)

theorem profile_three {σ : Type*} (n h s : ℕ) (a b c : Poly σ) :
    profile n s (a::b::List.replicate h c) =
      C (1/(n.choose (singletons n s):ℚ)) *
        ((a*b*c^h)^(baseline n s) * threeElem h s (a^2) (b^2) (c^2) *
          threeElem h (singletons n s) a b c) := by
  simp only [profile,component,List.prod_cons,List.prod_replicate,List.map_cons,List.map_replicate,
    elem_three,mul_assoc]

theorem qOne_cert (k g s b : ℕ) (hg : 2≤ g) : ComponentCertificate k g 1 s b := by
  intro d _ t ht _
  apply sum_nonneg
  intro i hi
  obtain ⟨⟨_,hu,_⟩,⟨_,hv,_⟩⟩ := mem_grid.mp (ht hi)
  apply mul_nonneg
  · dsimp [gridWeight,layerWeight]; positivity
  · simpa [totalSlots] using TopHinge.qOne_localGap_nonneg g i.1 i.2 d hg hu hv

theorem Below.add {σ : Type*} {p q u v : Poly σ} (h : Below p q) (g : Below u v) :
    Below (p+u) (q+v) := fun m => by simpa only [coeff_add] using add_le_add (h m) (g m)

theorem Below.sum {σ ι : Type*} (S : Finset ι) {f g : ι → Poly σ} (h : ∀ i∈S, Below (f i) (g i)) :
    Below (∑ i∈S,f i) (∑ i∈S,g i) := fun m => by
  simp only [coeff_sum]
  exact sum_le_sum fun i hi => h i hi m

theorem Below.scale {σ : Type*} {p q : Poly σ} {c : ℚ} (h : Below p q) (hc : 0 ≤ c) :
    Below (C c*p) (C c*q) := by simpa only [mul_comm] using h.mul_right (Positive.const hc)

/-- The only arithmetic hypothesis needed by componentwise top merges for
the entire rounded polynomial. Baseline-one profiles are closed analytically. -/
def ZeroCertificates (n cut : ℕ) : Prop :=
  ∀ k g s : ℕ, k+g=n → cut≤ k → 2≤ g → s< n → baseline n s=0 →
    ComponentCertificate k g 0 s (singletons n s)

theorem mixture_merge {σ : Type*} (n cut : ℕ) (hn : 0< n) (cert : ZeroCertificates n cut) :
    MergeUntil n cut (mixture (σ:=σ) n) := by
  intro pre a z h hlen hcut hh hpos hmax ha hz
  apply Below.scale _ (by positivity)
  have H (s : ℕ) (hs : s< n) :
      Below (profile n s (pre++a::List.replicate h (a+z)))
        (profile n s (pre++List.replicate (h+1) (a+C ((h:ℚ)/(h+1))*z))) := by
    apply Below.scale _ (by positivity)
    apply component_merge _ _ _ _ _ _ _ hpos hmax ha hz
    have hq : baseline n s < 2 := by
      rw [baseline,Nat.div_lt_iff_lt_mul hn]
      dsimp [baseSlots]; omega
    by_cases hzero : baseline n s = 0
    · rw [hzero]; exact cert _ _ _ hlen hcut (by omega) hs hzero
    · rw [show baseline n s = 1 by omega]
      exact qOne_cert _ _ _ _ (by omega)
  exact (H 0 hn).add (Below.sum _ (fun s hs => H s (mem_range.mp hs)))

private theorem sum_proper {α : Type*} [AddCommMonoid α] (n : ℕ) (f : Finset (Fin n) → α) :
    (∑ t ∈ (univ : Finset (Finset (Fin n))).erase univ, f t) =
      ∑ s∈range n, ∑ t ∈ (univ : Finset (Fin n)).powersetCard s, f t := by
  classical
  let S : Finset (Finset (Fin n)) := univ.erase univ
  have hcard (i : Finset (Fin n)) (hi : i ∈ S) : i.card < n := by
    simpa using Finset.card_lt_card (ssubset_of_subset_of_ne (subset_univ i) (mem_erase.mp hi).1)
  rw [← sum_fiberwise_of_maps_to (s:=S) (t:=range n)
    (g:=Finset.card) (fun i hi => mem_range.mpr (hcard i hi)) f]
  apply sum_congr rfl
  intro s hs
  congr 1
  ext t
  simp only [S,mem_filter,mem_erase,mem_univ,true_and,and_true,mem_powersetCard,subset_univ]
  constructor
  · exact And.right
  · intro ht
    refine ⟨?_,ht⟩
    rintro rfl
    have := mem_range.mp hs
    simp at ht; omega

/-- The expression before folding, identical to the contribution in R1.H2
for every proper subset. -/
noncomputable def rawRounded {n : ℕ} {σ : Type*} (A : Fin n → Poly σ) (t : Finset (Fin n)) :=
  (∏ i∈t,A i)^2 * (∏ i,A i)^(baseline n t.card) *
    (C (1/(n.choose (singletons n t.card):ℚ)) *
      ∑ T∈(univ : Finset (Fin n)).powersetCard (singletons n t.card), ∏ i∈T,A i)

theorem profile_eq_subset_sum {n : ℕ} {σ : Type*} (A : Fin n → Poly σ) (s : ℕ) :
    profile n s (List.ofFn A) =
    ∑ t ∈ (univ : Finset (Fin n)).powersetCard s, rawRounded A t := by
  classical
  rw [profile,component,List.prod_ofFn,List.map_ofFn,elem_ofFn,elem_ofFn]
  calc
    _ = ∑ t ∈ (univ : Finset (Fin n)).powersetCard s, (∏ i∈t,A i)^2 *
        (∏ i,A i)^(baseline n s) * (C (1/(n.choose (singletons n s):ℚ)) *
        ∑ T∈(univ : Finset (Fin n)).powersetCard (singletons n s), ∏ i∈T,A i) := by
      rw [←sum_mul,←sum_mul]
      simp only [Function.comp_apply,Finset.prod_pow]
      ring
    _ = _ := by
      apply sum_congr rfl
      intro t ht
      rw [rawRounded,(mem_powersetCard.mp ht).2]

/-- Exact algebraic bridge to the originally indexed rounded H2 polynomial. -/
theorem mixture_eq_indexed {n : ℕ} {σ : Type*} (A : Fin n → Poly σ) :
    mixture n (List.ofFn A) = C ((1/2:ℚ)^n) *
      ∑ S : Finset (Fin n), rawRounded A (if S=univ then ∅ else S) := by
  classical
  unfold mixture
  congr 1
  let f (S : Finset (Fin n)) := rawRounded A (if S=univ then ∅ else S)
  change _ = ∑ S, f S
  rw [←sum_erase_add _ f (mem_univ univ),add_comm _ (f univ)]
  congr 1
  · simp [f,profile_eq_subset_sum]
  · rw [sum_proper]
    apply sum_congr rfl
    intro s hs
    rw [profile_eq_subset_sum]
    apply sum_congr rfl
    intro t ht
    have hn : t ≠ univ := by
      rintro rfl
      have h := (mem_powersetCard.mp ht).2
      simp at h
      have := mem_range.mp hs
      omega
    simp [f,hn]

end MO121687.Full

end

section


namespace MO121687.Full
open Finset MvPolynomial

theorem profile_diag {σ : Type*} {n s : ℕ} (hn : 0< n) (hs : s< n) (u : Poly σ) :
    profile n s (List.replicate n u) = (n.choose s:Poly σ)*u^(2*n-2) := by
  let q := baseline n s
  let b := singletons n s
  have hbn : b< n := Nat.mod_lt _ hn
  have hsum : n*q+2*s+b = 2*n-2 := by
    have h : n*q+b=baseSlots n s := Nat.div_add_mod _ _
    dsimp [baseSlots] at h
    omega
  have hne : (n.choose b:ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hbn.le).ne'
  have hc : C (1/(n.choose b:ℚ))*(n.choose b:Poly σ)=1 := by
    rw [←MvPolynomial.C_eq_coe_nat,←map_mul]
    simp [hne]
  simp only [profile,component,List.prod_replicate,List.map_replicate,elem_replicate]
  change C (1/(n.choose b:ℚ))*((u^n)^q*((n.choose s:Poly σ)*(u^2)^s)*
    ((n.choose b:Poly σ)*u^b)) = _
  rw [←hsum,pow_add,pow_add,pow_mul,pow_mul]
  calc
    _ = (C (1/(n.choose b:ℚ))*(n.choose b:Poly σ))*((n.choose s:Poly σ)*
      (((u^n)^q*(u^2)^s)*u^b)) := by ring
    _ = _ := by rw [hc,one_mul]

theorem mixture_diag {σ : Type*} {n : ℕ} (hn : 0< n) (u : Poly σ) :
    mixture n (List.replicate n u)=u^(2*n-2) := by
  rw [mixture,profile_diag hn hn]
  rw [sum_congr rfl (fun s hs => profile_diag hn (mem_range.mp hs) u)]
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul]
  rw [←sum_mul]
  have h : 1 + (∑ s∈range n,n.choose s) = 2^n := by
    have hh := Nat.sum_range_choose n
    rw [sum_range_succ,Nat.choose_self] at hh
    omega
  have h' : (1:Poly σ) + (∑ s∈range n,(n.choose s:Poly σ)) = (2:Poly σ)^n := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_sum,Nat.cast_pow,Nat.cast_ofNat] using
      congrArg (fun t : ℕ => (t:Poly σ)) h
  have he (p z : Poly σ) : z+p*z=(1+p)*z := by ring
  rw [he,h',←mul_assoc,←map_ofNat C 2,←map_pow,←map_mul,←mul_pow]
  norm_num

private theorem aeval_elem {σ τ : Type*} (f : σ → Poly τ) (xs : List (Poly σ)) (s : ℕ) :
    aeval f (elem xs s) = elem (xs.map (aeval f)) s := by
  induction xs generalizing s with
  | nil => cases s <;> simp only [List.map_nil,elem,map_one,map_zero]
  | cons x xs ih =>
    cases s <;> simp only [List.map_cons,elem,map_one,map_add,map_mul,ih]

theorem mixture_subst {σ τ : Type*} (f : σ → Poly τ) (n : ℕ) (xs : List (Poly σ)) :
    aeval f (mixture n xs) = mixture n (xs.map (aeval f)) := by
  have h (s : ℕ) : aeval f (profile n s xs) = profile n s (xs.map (aeval f)) := by
    simp only [profile,component,map_mul,aeval_C,MvPolynomial.algebraMap_eq,map_pow,map_list_prod,
      aeval_elem,List.map_map,Function.comp_def]
  simp only [mixture,map_mul,aeval_C,MvPolynomial.algebraMap_eq,map_add,map_sum,h]

noncomputable def shape3 {σ : Type*} (n : ℕ) (a b c : Poly σ) :=
  a::(a+b)::List.replicate (n-2) (a+b+c)

/-- A single three-variable coefficient comparison, sufficient for every
ordered terminal chain with two exceptional terms. -/
def Endpoint (n : ℕ) : Prop :=
  let xs := shape3 n (X (0:Fin 3)) (X (1:Fin 3)) (X (2:Fin 3))
  Below (mixture n xs) ((C (1/(n:ℚ))*xs.sum)^(2*n-2))

theorem endpoint_terminal {σ : Type*} {n : ℕ} (hn : 2< n) (endpoint : Endpoint n) :
    TerminalBound n (2*n-2) 2 (mixture (σ:=σ) n) := by
  intro pre top h hlen hcut hh hp hs hb ht
  obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp hcut
  have hlen' : 2+h=n := by simpa using hlen
  have hh' : n-2=h := by omega
  have ha := hp a (by simp)
  have hab : Below a b := by simpa using hs
  have hbt := hb b (by simp)
  let f : Fin 3 → Poly σ := fun i => if i=0 then a else if i=1 then b-a else top-b
  have hf (i : Fin 3) : Positive (f i) := by
    dsimp [f]
    split
    · exact ha
    · split
      · exact (below_iff _ _).mp hab
      · exact (below_iff _ _).mp hbt
  have B := endpoint.subst f hf
  have hx : (shape3 n (X (0:Fin 3)) (X (1:Fin 3)) (X (2:Fin 3))).map (aeval f) =
      [a,b]++List.replicate h top := by
    simp [shape3,f,hh',show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]
  rw [mixture_subst,hx,map_pow,map_mul,aeval_C,map_list_sum,hx] at B
  exact B

/-- The exact indexed rounded comparison in R1.H2, in arbitrary target
variables. The small and large local certificates may be supplied independently. -/
theorem h2_from_certificates {σ : Type*}
    (four : ∀ (A : Fin 4 → Poly σ), (∀ i, Positive (A i)) →
      (∀ i j, i≤ j → Below (A i) (A j)) →
      Below (mixture 4 (List.ofFn A)) ((C (1/4:ℚ)*∑ i,A i)^6))
    (small : ∀ n, 5≤ n → n<40 → ZeroCertificates n 2)
    (ends : ∀ n, 4≤ n → n<40 → Endpoint n)
    (large : ∀ n, 40≤ n → ZeroCertificates n 0)
    (n : ℕ) (hn : 4≤ n) (A : Fin n → Poly σ)
    (hp : ∀ i, Positive (A i)) (hs : ∀ i j, i≤ j → Below (A i) (A j)) :
    Below (C ((1/2:ℚ)^n)* ∑ S : Finset (Fin n), rawRounded A (if S=univ then ∅ else S))
      ((C (1/(n:ℚ))*∑ i,A i)^(2*n-2)) := by
  by_cases hn4 : n=4
  · subst n
    rw [←mixture_eq_indexed]
    exact four A hp hs
  let xs := List.ofFn A
  have hlen : xs.length=n := List.length_ofFn
  have hpos : ∀ x∈xs, Positive x := by
    simpa [xs] using hp
  have hord : xs.Pairwise Below := List.pairwise_ofFn.mpr fun _ _ hij => hs _ _ hij.le
  rw [←mixture_eq_indexed,←List.sum_ofFn]
  by_cases hsmall : n<40
  · exact global_average_until (mixture_merge _ _ (by omega) (small n (by omega) hsmall))
      (endpoint_terminal (by omega) (ends n hn hsmall)) xs hlen (by omega) hpos hord
  · have step := mixture_merge (σ:=σ) _ _ (by omega) (large n (by omega))
    exact global_average (fun pre a z h hn hh => step pre a z h hn (by omega) hh)
      (mixture_diag (by omega)) xs hlen (by omega) hpos hord

end MO121687.Full

end

section


namespace MO121687.Full
open Finset MvPolynomial

noncomputable def fourList : List (Poly (Fin 4)) :=
  let a := X (0:Fin 4)
  let b := a+X 1
  let c := b+X 2
  [a,b,c,c+X 3]

/-- The finite certificate consists of 84 coefficients of a homogeneous
quartic-variable polynomial of degree six. -/
def EndpointFour : Prop :=
  Below (mixture 4 fourList) ((C (1/4:ℚ)*fourList.sum)^6)

theorem endpointFour_apply {σ : Type*} (endpoint : EndpointFour) (A : Fin 4 → Poly σ)
    (hp : ∀ i, Positive (A i)) (hchain : ∀ i j, i≤ j → Below (A i) (A j)) :
    Below (mixture 4 (List.ofFn A)) ((C (1/4:ℚ)*∑ i,A i)^6) := by
  let f (i : Fin 4) := if i=0 then A 0 else if i=1 then A 1-A 0 else
    if i=2 then A 2-A 1 else A 3-A 2
  have hf (i : Fin 4) : Positive (f i) := by
    dsimp [f]
    split
    · exact hp 0
    · split
      · exact (below_iff _ _).mp (hchain 0 1 (by decide))
      · split
        · exact (below_iff _ _).mp (hchain 1 2 (by decide))
        · exact (below_iff _ _).mp (hchain 2 3 (by decide))
  have H := endpoint.subst f hf
  have hlist : fourList.map (aeval f) = List.ofFn A := by
    simp [fourList,f,List.ofFn_succ,
      show (1:Fin 4) ≠ 0 by decide,show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide,
      show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide]
  rw [mixture_subst,hlist,map_pow,map_mul,aeval_C,map_list_sum,hlist,List.sum_ofFn] at H
  exact H

end MO121687.Full

end

section


namespace MO121687.Full
open Finset MvPolynomial

private theorem pow_below {σ : Type*} {x y : Poly σ} (hx : Positive x) (hy : Positive y)
    (h : Below x y) (k : ℕ) : Below (x^k) (y^k) := by
  induction k with
  | zero => exact Below.refl _
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact (ih.mul_right hx).trans (by simpa [mul_comm] using h.mul_right (hy.pow k))

/-- Positive differences of two ordered powers prove one symmetric
degree-preserving transfer without any general Muirhead machinery. -/
theorem transfer_pair {σ : Type*} (x y : Poly σ) (l d : ℕ)
    (hx : Positive x) (hy : Positive y) (h : Below x y ∨ Below y x) :
    Below (x^(l+d+1)*y^(l+1)+y^(l+d+1)*x^(l+1))
      (x^(l+d+2)*y^l+y^(l+d+2)*x^l) := by
  have H (a b : Poly σ) (ha : Positive a) (hb : Positive b) (hab : Below a b) :
      Positive ((b-a)*(b^(d+1)-a^(d+1))) :=
    ((below_iff _ _).mp hab).mul ((below_iff _ _).mp (pow_below ha hb hab (d+1)))
  have hpos : Positive ((y-x)*(y^(d+1)-x^(d+1))) := by
    rcases h with h|h
    · exact H x y hx hy h
    · convert H y x hy hx h using 1; ring
  rw [below_iff]
  convert ((hx.mul hy).pow l).mul hpos using 1
  simp only [pow_add,pow_one,pow_two,mul_pow]
  ring

abbrev PermN (n : ℕ) := Equiv.Perm (Fin n)
noncomputable def orbitTerm {n : ℕ} {σ : Type*} (A : Fin n → Poly σ)
    (e : Fin n → ℕ) (p : PermN n) := ∏ i, (A (p i))^(e i)

noncomputable def orbitSum {n : ℕ} {σ : Type*} (A : Fin n → Poly σ) (e : Fin n → ℕ) :=
  ∑ p : PermN n, orbitTerm A e p

def move {n : ℕ} (e : Fin n → ℕ) (i j : Fin n) :=
  Function.update (Function.update e i (e i-1)) j (e j+1)

private theorem pair_prod {n : ℕ} {R : Type*} [CommMonoid R] (f : Fin n → R)
    {i j : Fin n} (h : i≠j) :
    (∏ k,f k) = (∏ k ∈ (univ.erase i).erase j,f k) * (f i*f j) := by
  rw [← prod_erase_mul _ f (mem_univ i),
    ← prod_erase_mul _ f (mem_erase.mpr ⟨h.symm,mem_univ j⟩)]
  ac_rfl

private theorem sum_swap {n : ℕ} {R : Type*} [AddCommMonoid R] (f : PermN n → R)
    (i j : Fin n) : (∑ p : PermN n, f (p * Equiv.swap i j)) = ∑ p, f p := by
  exact Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) f

theorem orbit_transfer {n : ℕ} {σ : Type*} (A : Fin n → Poly σ)
    (hp : ∀ i, Positive (A i)) (hchain : ∀ i j, i≤ j → Below (A i) (A j))
    (e : Fin n → ℕ) (i j : Fin n) (hgap : e j+2 ≤ e i) :
    Below (orbitSum A (move e i j)) (orbitSum A e) := by
  classical
  have hij : i≠j := by rintro rfl; omega
  let t := Equiv.swap i j
  let s : Finset (Fin n) := (univ.erase i).erase j
  have pair (p : PermN n) : Below
      (orbitTerm A (move e i j) p + orbitTerm A (move e i j) (p*t))
      (orbitTerm A e p + orbitTerm A e (p*t)) := by
    let x := A (p i)
    let y := A (p j)
    let l := e j
    let d := e i-e j-2
    let rest := ∏ k∈s,(A (p k))^(e k)
    have he : e i=l+d+2 := by dsimp [l,d]; omega
    have he' : e i-1=l+d+1 := by omega
    have hm : move e i j i=l+d+1 := by simp [move,hij,he']
    have hm' : move e i j j=l+1 := by simp [move,l]
    have H (v : Fin n → ℕ) (hv : ∀ k∈s, v k = e k) :
        orbitTerm A v p = rest*(x^(v i)*y^(v j)) ∧
        orbitTerm A v (p*t) = rest*(y^(v i)*x^(v j)) := by
      have hrest : (∏ k∈s,(A (p k))^(v k)) = rest :=
        prod_congr rfl fun k hk => by rw [hv k hk]
      have hswap : (∏ k∈s,(A ((p*t) k))^(v k)) = rest := by
        apply prod_congr rfl
        intro k hk
        obtain ⟨hkj,hki,_⟩ := (show k ≠ j ∧ k ≠ i ∧ k∈(univ:Finset (Fin n)) from
          by simpa only [s,mem_erase] using hk)
        simp [t,Equiv.swap_apply_of_ne_of_ne hki hkj,hv k hk]
      constructor
      · exact (pair_prod _ hij).trans (by rw [hrest])
      · exact (pair_prod _ hij).trans (by rw [hswap]; simp [t,x,y])
    have H₀ := H e (fun _ _ => rfl)
    have H₁ := H (move e i j) (fun k hk => by
      obtain ⟨hkj,hki,_⟩ := (show k ≠ j ∧ k ≠ i ∧ k∈(univ:Finset (Fin n)) from
        by simpa only [s,mem_erase] using hk)
      simp [move,hki,hkj])
    have hr : Positive rest := Positive.prod _ _ fun k _ => (hp _).pow _
    have ord : Below x y ∨ Below y x := (le_total (p i) (p j)).imp (hchain _ _) (hchain _ _)
    have B := (transfer_pair x y l d (hp _) (hp _) ord).mul_right hr
    rw [H₁.1,H₁.2,H₀.1,H₀.2,hm,hm',he]
    simpa only [add_mul,mul_comm rest] using B
  intro m
  have H := sum_le_sum (fun p (_ : p ∈ (univ:Finset (PermN n))) => pair p m)
  simp only [coeff_add,sum_add_distrib] at H
  rw [sum_swap (fun p => (orbitTerm A (move e i j) p).coeff m) i j,
    sum_swap (fun p => (orbitTerm A e p).coeff m) i j] at H
  simp only [orbitSum,coeff_sum]
  linarith

end MO121687.Full

end

section


namespace MO121687.Full
open Finset MvPolynomial

private theorem sum_pair {n : ℕ} (f : Fin n → ℕ) {i j : Fin n} (h : i≠j) :
    (∑ k,f k) = (∑ k ∈ (univ.erase i).erase j,f k) + (f i+f j) := by
  rw [←sum_erase_add _ f (mem_univ i), ←sum_erase_add _ f (mem_erase.mpr ⟨h.symm,mem_univ j⟩)]
  omega

private theorem move_pair {n : ℕ} (f : ℕ → ℕ) (e : Fin n → ℕ) {i j : Fin n} (h : i≠j) :
    (∑ k, f (move e i j k)) =
      (∑ k∈(univ.erase i).erase j,f (e k)) + (f (e i-1) + f (e j+1)) := by
  rw [sum_pair _ h]
  congr 1
  · apply sum_congr rfl
    intro k hk
    obtain ⟨hkj,hki,_⟩ := (show k ≠ j ∧ k ≠ i ∧ k∈(univ:Finset (Fin n)) from
      by simpa only [mem_erase] using hk)
    simp [move,hki,hkj]
  · simp [move,h]

private theorem both_sides {n r : ℕ} (e : Fin n → ℕ) (hm : ∑ k,e k = n*r)
    (hne : ¬ ∀ i, e i = r) : (∃ i, r< e i) ∧ ∃ j, e j< r := by
  classical
  obtain ⟨k,hk⟩ := not_forall.mp hne
  have hconst : ∑ _ : Fin n, r = n*r := by simp
  constructor
  · by_contra! h
    have hs := sum_lt_sum (g:=fun _ : Fin n => r) (s:=univ) (fun i _ => h i)
      ⟨k,mem_univ k,lt_of_le_of_ne (h k) hk⟩
    omega
  · by_contra! h
    have hs := sum_lt_sum (f:=fun _ : Fin n => r) (s:=univ) (fun i _ => h i)
      ⟨k,mem_univ k,lt_of_le_of_ne (h k) (Ne.symm hk)⟩
    omega

/-- Any exponent vector with average r dominates the balanced orbit. -/
theorem orbit_balanced {n : ℕ} {σ : Type*} (A : Fin n → Poly σ)
    (hp : ∀ i, Positive (A i)) (hchain : ∀ i j, i≤ j → Below (A i) (A j))
    (r : ℕ) (e : Fin n → ℕ) (hm : ∑i,e i=n*r) :
    Below (orbitSum A (fun _=> r)) (orbitSum A e) := by
  classical
  by_cases he : ∀ i, e i=r
  · rw [show e=(fun _=> r) from funext he]; exact Below.refl _
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := both_sides e hm he
  have hij : i≠j := by rintro rfl; omega
  have hsum : ∑ k, move e i j k = n*r := by
    have h := move_pair id e hij
    simp only [id_eq] at h
    rw [h,←hm,sum_pair e hij]
    omega
  have hdec : (∑ k,(move e i j k-r)) < ∑ k,(e k-r) := by
    rw [move_pair (fun l=> l-r) e hij,sum_pair (fun k=> e k-r) hij]
    omega
  exact (orbit_balanced A hp hchain r (move e i j) hsum).trans
    (orbit_transfer A hp hchain e i j (by omega))
termination_by ∑ k,(e k-r)
decreasing_by exact hdec

private theorem elem_perm {n : ℕ} {σ : Type*} (A : Fin n → Poly σ) (p : PermN n) (r : ℕ) :
    elem (List.ofFn fun i => A (p i)) r = elem (List.ofFn A) r := by
  rw [←selector_coeff,←selector_coeff]
  congr 1
  simp only [selector,List.map_ofFn,List.prod_ofFn,Function.comp_apply]
  exact Equiv.prod_comp p (fun i => 1+Polynomial.C (A i)*Polynomial.X)

private theorem sym_const {n : ℕ} {σ : Type*} (A : Fin n → Poly σ) (r : ℕ) :
    orbitSum A (fun _ => r) = (Fintype.card (PermN n):Poly σ)*(∏ i,A i)^r := by
  have H (p : PermN n) : orbitTerm A (fun _ => r) p = (∏ i,A i)^r := by
    unfold orbitTerm
    rw [Finset.prod_pow,Equiv.prod_comp p A]
  simp only [orbitSum,H,sum_const,card_univ,nsmul_eq_mul]

private theorem orbit_rectangles {n : ℕ} {σ : Type*} (A : Fin n → Poly σ) (r : ℕ) :
    (∑ t∈(univ : Finset (Fin n)).powersetCard r, orbitSum A (fun i=> if i∈t then n else 0)) =
      (Fintype.card (PermN n):Poly σ) * elem (List.ofFn fun i=> A i^n) r := by
  classical
  unfold orbitSum
  rw [sum_comm]
  have H (p : PermN n) :
      (∑ t∈(univ : Finset (Fin n)).powersetCard r,
        orbitTerm A (fun i => if i∈t then n else 0) p) =
      elem (List.ofFn fun i=> A i^n) r := by
    rw [←elem_perm (fun i=> A i^n) p,elem_ofFn]
    apply sum_congr rfl
    intro t _
    unfold orbitTerm
    calc
      _ = ∏ i, if i∈t then A (p i)^n else 1 := by
        apply prod_congr rfl; intro i _; split <;> simp_all
      _ = _ := by rw [←prod_filter]; simp
  simp only [H,sum_const,card_univ,nsmul_eq_mul]

/-- Rectangular Muirhead inequality for arbitrary coefficientwise ordered
nonnegative polynomial inputs, in the exact normalization required by H1. -/
theorem rectangular {n r : ℕ} {σ : Type*} (A : Fin n → Poly σ)
    (hp : ∀ i, Positive (A i)) (hchain : ∀ i j, i≤ j → Below (A i) (A j)) (hr : r≤ n) :
    Below ((∏ i,A i)^r)
      (C (1/(n.choose r:ℚ)) * ∑ t∈(univ : Finset (Fin n)).powersetCard r, ∏ i∈t,A i^n) := by
  classical
  let S := (univ : Finset (Fin n)).powersetCard r
  have H (t : Finset (Fin n)) (ht : t∈S) :
      Below (orbitSum A (fun _=> r)) (orbitSum A (fun i=> if i∈t then n else 0)) := by
    apply orbit_balanced A hp hchain
    rw [←sum_filter]
    simp [(mem_powersetCard.mp ht).2,Nat.mul_comm]
  have Htot (m) := sum_le_sum (fun t (ht : t∈S) => H t ht m)
  have Hpoly : Below (∑ _t∈S,orbitSum A (fun _=> r))
      (∑ t∈S,orbitSum A (fun i=> if i∈t then n else 0)) := by
    intro m; simpa only [coeff_sum] using Htot m
  rw [show S=(univ : Finset (Fin n)).powersetCard r from rfl,orbit_rectangles,sym_const,
    sum_const,card_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul] at Hpoly
  intro m
  have h := Hpoly m
  simp only [←MvPolynomial.C_eq_coe_nat,coeff_C_mul] at h
  rw [coeff_C_mul,←elem_ofFn]
  have hcard : (0:ℚ) < Fintype.card (PermN n) := by exact_mod_cast Fintype.card_pos
  have hchoose : (0:ℚ) < n.choose r := by exact_mod_cast Nat.choose_pos hr
  rw [one_div,←div_eq_inv_mul,le_div_iff₀ hchoose]
  apply le_of_mul_le_mul_right (a:= (Fintype.card (PermN n):ℚ)) _ hcard
  linarith only [h]

end MO121687.Full

end

section


namespace MO121687.Full
open Finset MvPolynomial

/-- Coefficientwise rectangular rounding on the cumulative variables of the
original problem. Its type is definitionally the R1.H1 premise. -/
theorem h1_original (n r : ℕ) (_ : 4≤ n) (hr : r< n) :
    let x : Fin n → Poly (Fin n) := fun k => ∑ i ∈ univ.filter (fun i => i≤ k),X i
    ∀ m, ((∏ i,x i)^r).coeff m ≤
      (C (1/(n.choose r:ℚ))* ∑ t ∈ univ.powersetCard r, ∏ i∈t,(x i)^n).coeff m := by
  let x : Fin n → Poly (Fin n) := fun k => ∑ i ∈ univ.filter (fun i => i≤ k),X i
  have hp (i) : Positive (x i) := Positive.sum _ _ fun k _ => Positive.var k
  have hchain (i j : Fin n) (hij : i≤ j) : Below (x i) (x j) := by
    intro m
    simp only [x,coeff_sum]
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2.trans hij⟩
    · exact fun k _ _ => Positive.var k m
  exact rectangular x hp hchain hr.le

/-- Complete H2 reduction to arithmetical q=0 grid certificates and
three/four-variable finite endpoints. The target matches the R1.H2 premise. -/
theorem h2_original (four : EndpointFour)
    (small : ∀ n, 5≤ n → n<40 → ZeroCertificates n 2)
    (ends : ∀ n, 4≤ n → n<40 → Endpoint n)
    (large : ∀ n, 40≤ n → ZeroCertificates n 0)
    (n : ℕ) (hn : 4≤ n) (A : Fin n → Poly (Fin n))
    (hpos : ∀ i m, 0 ≤ (A i).coeff m) (hchain : ∀ i j, i≤ j → ∀ m, (A i).coeff m ≤ (A j).coeff m) :
    let rounded := fun S : Finset (Fin n) =>
      let U : Finset (Fin n) := if S=univ then ∅ else S
      let b := 2*(n-1-U.card)
      (∏ i∈U,A i)^2 * (∏ i,A i)^(b/n) * (C (1/(n.choose (b%n):ℚ)) *
        ∑ T∈univ.powersetCard (b%n),∏ i∈T,A i)
    ∀ m, (C ((1/2:ℚ)^n)* ∑ S, rounded S).coeff m ≤ ((C (1/(n:ℚ))*∑ i,A i)^(2*n-2)).coeff m :=
  h2_from_certificates (fun A hp hc => endpointFour_apply four A hp hc) small ends large n hn A hpos hchain

end MO121687.Full

end

section

/- Imported R1 proofs are from the existing @UlteriorAI reduction, commit
047ae02. The type below is copied from the registered MO 121687 statement. -/

/-!
# Rounding the product exponents in Delanoy's coefficient conjecture

Choose the first summand in the factors indexed by a proper subset S. The resulting monomial
has a common exponent b = 2(n - 1 - |S|) and an extra 2n at each index of S.
Choosing every first summand gives the same monomial as choosing none.

Write b = nq + r. H1 is the rectangular Muirhead comparison that bounds the common
remainder by the average over r-subsets. The rounded product then has degree 2n - 2 in
the ordered inputs A_i = x_i^n. H2 compares this smaller polynomial with the ordinary
power of their arithmetic mean. In dimension three the rounded right side at A = (0, 1, 1)
is 5/24, exceeding the left side 16/81. The proof therefore expands the original polynomial
directly in that dimension.

Ewan Delanoy posed the original question at https://mathoverflow.net/questions/121687.
The desk note by @MMexicann describes the two possible exponent levels of a product term.
H1 uses the exponent comparison from R. F. Muirhead's symmetric-mean inequality.
See https://doi.org/10.1017/S001309150003460X.
-/

namespace OMA.R_mo_121687_R1
open MvPolynomial
open scoped BigOperators

/-- Round the equal exponents r to n on a uniformly chosen r-subset. -/
def H1 : Prop :=
  ∀ (n r : ℕ), 4 ≤ n → r < n →
    let x : Fin n → MvPolynomial (Fin n) ℚ :=
      fun k => ∑ i ∈ Finset.univ.filter (fun i => i ≤ k), X i
    ∀ m, ((∏ i, x i)^r).coeff m ≤
      (C (1 / (n.choose r : ℚ)) *
        ∑ T ∈ Finset.univ.powersetCard r, ∏ i ∈ T, (x i)^n).coeff m

/-- The degree-(2n-2) coefficient comparison on a coefficientwise increasing chain. -/
def H2 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ A : Fin n → MvPolynomial (Fin n) ℚ,
    (∀ i m, 0 ≤ (A i).coeff m) →
    (∀ i j, i ≤ j → ∀ m, (A i).coeff m ≤ (A j).coeff m) →
    let rounded := fun S : Finset (Fin n) =>
      let U : Finset (Fin n) := if S = Finset.univ then ∅ else S
      let b := 2 * (n - 1 - U.card)
      (∏ i ∈ U, A i)^2 * (∏ i, A i)^(b/n) *
        (C (1 / (n.choose (b%n) : ℚ)) *
          ∑ T ∈ Finset.univ.powersetCard (b%n), ∏ i ∈ T, A i)
    ∀ m, (C ((1/2 : ℚ)^n) * ∑ S, rounded S).coeff m ≤
      ((C (1/(n : ℚ)) * ∑ i, A i)^(2*n-2)).coeff m

section CoefficientCalculations

private theorem component {R : Type*} [CommMonoid R] {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → R) (S : Finset (Fin n)) :
    let U : Finset (Fin n) := if S = Finset.univ then ∅ else S
    (∏ i ∈ S, x i^(2*n-2)) * (∏ i ∈ Sᶜ, (∏ j ∈ Finset.univ.erase i, x j)^2) =
      (∏ i ∈ U, x i^n)^2 * (∏ i, x i)^(2*(n-1-U.card)) := by
  classical
  dsimp only
  by_cases hall : S = Finset.univ
  · subst S
    simp only [Finset.compl_univ, Finset.prod_empty, mul_one, if_true, Finset.card_empty,
      tsub_zero, one_pow, one_mul, Finset.prod_pow]
    congr 1
    omega
  rw [if_neg hall]
  have hs : S.card < n := by
    simpa using Finset.card_lt_card (ssubset_of_subset_of_ne (Finset.subset_univ _) hall)
  have hex (i : Fin n) :
      (∏ j ∈ Finset.univ.erase i, x j)^2 = ∏ j, if j ≠ i then x j^2 else 1 := by
    rw [← Finset.prod_pow, ← Finset.prod_filter]
    congr 1
    ext j
    simp
  simp_rw [hex]
  rw [Finset.prod_comm (s := Sᶜ)]
  have inner (j : Fin n) :
      (∏ i ∈ Sᶜ, if j ≠ i then x j^2 else 1) = x j ^ (2 * (Sᶜ.erase j).card) := by
    rw [← Finset.prod_filter, Finset.prod_const, ← pow_mul]
    have hf : Sᶜ.filter (fun i => j ≠ i) = Sᶜ.erase j := by
      ext i
      simp [ne_comm, and_comm]
    rw [hf]
  simp_rw [inner]
  have prod_on (T : Finset (Fin n)) (f : Fin n → R) :
      (∏ j ∈ T, f j) = ∏ j, if j ∈ T then f j else 1 := by
    rw [← Finset.prod_filter]; simp
  rw [prod_on S (fun i => x i ^ (2*n-2)), prod_on S (fun i => x i^n),
    ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · have hc : i ∉ Sᶜ := by simpa
    simp only [hi, if_true, Finset.erase_eq_of_notMem hc, Finset.card_compl, Fintype.card_fin,
      ← pow_mul, ← pow_add]
    congr 1
    omega
  · have hc : i ∈ Sᶜ := by simpa
    simp only [hi, if_false, one_pow, one_mul, Finset.card_erase_of_mem hc, Finset.card_compl,
      Fintype.card_fin]
    congr 1
    omega

private theorem with_coeff_order {σ : Type*} {target : Prop}
    (work : ∀ [PartialOrder (MvPolynomial σ ℚ)] [IsOrderedRing (MvPolynomial σ ℚ)],
      (∀ p q : MvPolynomial σ ℚ, p ≤ q ↔ ∀ d, p.coeff d ≤ q.coeff d) → target) : target := by
  classical
  let _ : PartialOrder (MvPolynomial σ ℚ) :=
    PartialOrder.lift (fun p d => p.coeff d) (fun _ _ h => MvPolynomial.ext _ _ (congrFun h))
  have hmul {a b c : MvPolynomial σ ℚ} (ha : 0 ≤ a) (h : b ≤ c) : a*b ≤ a*c := by
    intro d
    simp only [coeff_mul]
    apply Finset.sum_le_sum
    intro e _
    refine mul_le_mul_of_nonneg_left (h e.2) ?_
    simpa only [coeff_zero] using ha e.1
  let _ : IsOrderedRing (MvPolynomial σ ℚ) := {
    add_le_add_left := fun a b h c => by
      intro d
      simpa only [coeff_add] using add_le_add_left (h d) (c.coeff d)
    zero_le_one := by intro d; simp only [coeff_zero, coeff_one]; split <;> norm_num
    mul_le_mul_of_nonneg_left := fun {_} h {_ _} hab => hmul h hab
    mul_le_mul_of_nonneg_right := fun {c} h {a b} hab => by simpa only [mul_comm c] using hmul h hab }
  exact work (fun _ _ => Iff.rfl)

set_option maxHeartbeats 4000000 in
private theorem three_numerator {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    (a b c : R) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ 8*(a^3 + (a+b)^3 + (a+b+c)^3)^4 -
      81*((a^4 + ((a+b)*(a+b+c))^2) * ((a+b)^4 + (a*(a+b+c))^2) *
        ((a+b+c)^4 + (a*(a+b))^2)) := by
  ring_nf
  repeat' apply add_nonneg
  all_goals repeat' apply mul_nonneg
  all_goals first
    | assumption
    | exact pow_nonneg ha _
    | exact pow_nonneg hb _
    | exact pow_nonneg hc _
    | exact Nat.ofNat_nonneg _

set_option maxHeartbeats 4000000 in
private theorem three_nonneg
    (m : Fin 3 →₀ ℕ) :
    let x : Fin 3 → MvPolynomial (Fin 3) ℚ :=
      fun k => ∑ i ∈ Finset.univ.filter (fun i => i ≤ k), X i
    0 ≤ ((C (1/3 : ℚ) * ∑ i, x i^3)^4 -
      ∏ i, C (1/2 : ℚ) * (x i^4 + (∏ j ∈ Finset.univ.erase i, x j)^2)).coeff m := by
  classical
  apply with_coeff_order (σ := Fin 3)
  intro _ _ cmp
  let P := MvPolynomial (Fin 3) ℚ
  have hX (i : Fin 3) : (0 : P) ≤ X i := by
    apply (cmp _ _).2
    intro d
    simp only [coeff_zero, coeff_X]
    split <;> norm_num
  let a : P := X (0 : Fin 3)
  let b : P := X (1 : Fin 3)
  let c : P := X (2 : Fin 3)
  have ha : 0 ≤ a := hX 0
  have hb : 0 ≤ b := hX 1
  have hc : 0 ≤ c := hX 2
  let L := a^3 + (a+b)^3 + (a+b+c)^3
  let R := (a^4 + ((a+b)*(a+b+c))^2) *
    ((a+b)^4 + (a*(a+b+c))^2) * ((a+b+c)^4 + (a*(a+b))^2)
  have hnum : (0 : P) ≤ 8*L^4 - 81*R := three_numerator a b c ha hb hc
  have hrat : (0 : P) ≤ C (1/648 : ℚ) := by
    apply (cmp _ _).2
    intro d
    simp only [coeff_zero, coeff_C]
    split <;> norm_num
  have hscaled := mul_nonneg hrat hnum
  have hpoly : C (1/648 : ℚ) * (8*L^4 - 81*R) =
      (C (1/3 : ℚ)*L)^4 - C (1/2 : ℚ)^3 * R := by
    have h8 : (8 : P) = C (8 : ℚ) := (map_ofNat MvPolynomial.C 8).symm
    have h81 : (81 : P) = C (81 : ℚ) := (map_ofNat MvPolynomial.C 81).symm
    rw [h8, h81, mul_sub, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_pow,
      ← map_pow, ← map_pow]
    norm_num
  rw [hpoly] at hscaled
  dsimp only
  have low0 : Finset.univ.filter (fun i : Fin 3 => i ≤ 0) = {0} := by decide
  have low1 : Finset.univ.filter (fun i : Fin 3 => i ≤ 1) = {0,1} := by decide
  have low2 : Finset.univ.filter (fun i : Fin 3 => i ≤ 2) = {0,1,2} := by decide
  have e0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1,2} := by decide
  have e1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0,2} := by decide
  have e2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0,1} := by decide
  have h10 : (0 : Fin 3) ≠ 1 := by decide
  have h20 : (0 : Fin 3) ≠ 2 := by decide
  have h21 : (1 : Fin 3) ≠ 2 := by decide
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [Fin.sum_univ_three, Fin.prod_univ_three, e0, e1, e2, low0, low1, low2,
    Finset.sum_insert, Finset.prod_insert, Finset.sum_singleton, Finset.prod_singleton,
    Finset.mem_insert, Finset.mem_singleton, h10, h20, h21, or_self, not_false_eq_true, ← add_assoc]
  simpa only [coeff_zero] using (cmp _ _).1 hscaled m

end CoefficientCalculations

def RootStatement : Prop :=
  ∀ (n : ℕ) (hn : 3 ≤ n),
    let x : Fin n → MvPolynomial (Fin n) ℚ :=
      fun k => ∑ i ∈ Finset.univ.filter (fun i => i ≤ k), MvPolynomial.X i
    let g : MvPolynomial (Fin n) ℚ :=
      (MvPolynomial.C (1 / (n : ℚ)) * ∑ k, x k ^ n) ^ (2 * n - 2) -
        ∏ k, MvPolynomial.C (1 / 2 : ℚ) * (x k ^ (2 * n - 2) + (∏ j ∈ Finset.univ.erase k, x j) ^ 2)
    ∀ m, 0 ≤ g.coeff m

theorem main : H1 → H2 → RootStatement := by
  classical
  intro hround hmean n hn
  by_cases hthree : n = 3
  · subst n
    dsimp only
    intro m
    exact three_nonneg m
  have hn4 : 4 ≤ n := by omega
  apply with_coeff_order (σ := Fin n)
  intro _ _ cmp
  let x (k : Fin n) : MvPolynomial (Fin n) ℚ :=
    ∑ i ∈ Finset.univ.filter (fun i => i ≤ k), X i
  let A (k : Fin n) := x k^n
  have hX (i : Fin n) : (0 : MvPolynomial (Fin n) ℚ) ≤ X i := by
    apply (cmp _ _).2
    intro m
    simp only [coeff_zero, coeff_X]
    split <;> norm_num
  have hx (i : Fin n) : 0 ≤ x i := Finset.sum_nonneg fun a _ => hX a
  have hmono : Monotone x := by
    intro i j hij
    dsimp only [x]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.trans hij⟩
    · exact fun a _ _ => hX a
  have ha (i : Fin n) : 0 ≤ A i := pow_nonneg (hx i) _
  have haord : Monotone A := fun i _ hij => pow_le_pow_left₀ (hx i) (hmono hij) _
  let rounded := fun S : Finset (Fin n) =>
    let U : Finset (Fin n) := if S = Finset.univ then ∅ else S
    let b := 2 * (n - 1 - U.card)
    (∏ i ∈ U, A i)^2 * (∏ i, A i)^(b/n) *
      (C (1 / (n.choose (b%n) : ℚ)) *
        ∑ T ∈ Finset.univ.powersetCard (b%n), ∏ i ∈ T, A i)
  have step (S : Finset (Fin n)) :
      (∏ i ∈ S, x i^(2*n-2)) * (∏ i ∈ Sᶜ, (∏ j ∈ Finset.univ.erase i, x j)^2) ≤
        rounded S := by
    rw [component (by omega : 1 ≤ n) x S]
    let U : Finset (Fin n) := if S = Finset.univ then ∅ else S
    let b := 2*(n-1-U.card)
    change (∏ i ∈ U, A i)^2 * (∏ i, x i)^b ≤
      (∏ i ∈ U, A i)^2 * (∏ i, A i)^(b/n) * _
    have hsplit : (∏ i, x i)^b = (∏ i, A i)^(b/n) * (∏ i, x i)^(b%n) := by
      dsimp only [A]
      rw [Finset.prod_pow, ← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [hsplit, ← mul_assoc]
    apply mul_le_mul_of_nonneg_left
    · exact (cmp _ _).2 (hround n (b%n) hn4 (Nat.mod_lt _ (by omega)))
    · exact mul_nonneg (pow_nonneg (Finset.prod_nonneg fun i _ => ha i) _)
        (pow_nonneg (Finset.prod_nonneg fun i _ => ha i) _)
  have havg := hmean n hn4 A (fun i m => by simpa only [coeff_zero] using (cmp _ _).1 (ha i) m)
    (fun i j hij => (cmp _ _).1 (haord hij))
  dsimp only
  intro m
  rw [coeff_sub, sub_nonneg, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← map_pow, Fintype.prod_add]
  refine le_trans ?_ (havg m)
  simp only [coeff_C_mul, coeff_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum fun S _ => (cmp _ _).1 (step S) m

end OMA.R_mo_121687_R1

namespace MO121687.Full

/-- The registered MO 121687 assertion reduced to the finite endpoints and
the baseline-zero arithmetic. No assumptions about the original polynomial
or the rectangular rounding inequality remain. -/
theorem root_from_certificates (four : EndpointFour)
    (small : ∀ n, 5 ≤ n → n < 40 → ZeroCertificates n 2)
    (ends : ∀ n, 4 ≤ n → n < 40 → Endpoint n)
    (large : ∀ n, 40 ≤ n → ZeroCertificates n 0) :
    OMA.R_mo_121687_R1.RootStatement :=
  OMA.R_mo_121687_R1.main h1_original (h2_original four small ends large)

end MO121687.Full

end

section


namespace MO121687.Full
open Finset MO121687.TopHinge MO121687.TopOrder

private def denseCheck (g d : ℕ) : Bool := decide (
  17*d*(d-1)*g^d + 2*g*g^d*(17+31*(g-1)) ≤
  2*(g*(g-1)^d+d*g^d)*(17+31*(g-1)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private def denseTable :
    (List.range 38).all (fun i => (List.range (2*(i+2)-1)).all
      (fun j => denseCheck (i+2) (j+2))) = true := by decide

private theorem denseCheck_true (g d : ℕ) (hg : 2≤ g) (hg' : g<40) (hd : 2≤ d) (hd' : d≤2*g) :
    denseCheck g d = true := by
  have h := List.all_eq_true.mp denseTable (g-2) (List.mem_range.mpr (by omega))
  have he : g-2+2=g := by omega
  rw [he] at h
  have h' := List.all_eq_true.mp h (d-2) (List.mem_range.mpr (by omega))
  simpa [show d-2+2=d by omega] using h'

/-- The unnormalized slope g p^d - g + d. -/
def denseSlope (g d : ℕ) : ℚ := (g:ℚ)*(misses g)^d-g+d

theorem twice_choose (n : ℕ) (hn : 1≤ n) :
    ((n.choose 2:ℚ)*2) = (n:ℚ)*(n-1) := by
  have h := Nat.add_one_mul_choose_eq (n-1) 1
  rw [Nat.sub_add_cancel hn,Nat.choose_one_right] at h
  have hh : (n.choose 2:ℚ)*2=(n:ℚ)*((n-1:ℕ):ℚ) := by exact_mod_cast h.symm
  simpa only [Nat.cast_sub hn,Nat.cast_one] using hh

theorem denseSlope_bound (g d : ℕ) (hg : 2≤ g) (hg' : g<40) (hd : 2≤ d) (hd' : d≤2*g) :
    (d.choose 2:ℚ)*17 ≤ denseSlope g d*(17+31*((g:ℚ)-1)) := by
  have h := of_decide_eq_true (denseCheck_true g d hg hg' hd hd')
  have hd1 : 1≤ d := by omega
  have hg1 : 1≤ g := by omega
  have HH : 17*(d:ℚ)*(d-1)*(g:ℚ)^d + 2*g*(g:ℚ)^d*(17+31*(g-1)) ≤
      2*(g*((g:ℚ)-1)^d + d*(g:ℚ)^d)*(17+31*(g-1)) := by
    have HH := (Nat.cast_le (α:=ℚ)).mpr h
    push_cast [Nat.cast_sub hd1,Nat.cast_sub hg1] at HH
    exact HH
  have HG : (0:ℚ)< g := by positivity
  have Hgp : (0:ℚ)<(g:ℚ)^d := pow_pos HG _
  have HM : misses g * (g:ℚ)=g-1 := by unfold misses hit; field_simp
  have hm : (misses g)^d*(g:ℚ)^d=((g:ℚ)-1)^d := by rw [←mul_pow,HM]
  apply le_of_mul_le_mul_right (a:=(g:ℚ)^d) _ Hgp
  unfold denseSlope
  have h₂ := twice_choose d hd1
  linear_combination (norm := ring_nf) HH/2 + (17/2)*(g:ℚ)^d*h₂ -
    (g:ℚ)*(17+31*(g-1))*hm
  exact le_rfl

/-- An increasing scalar factor with nonnegative total signed mass
gives nonnegative mass to every upper set of a linearly ordered grid. -/
theorem upperMass_one_crossing {α : Type*} [LinearOrder α] (s : Finset α) (w f : α → ℚ)
    (hw : ∀ i∈s,0≤ w i) (hf : MonotoneOn f (s:Set α)) (htot : 0≤∑i∈s,w i*f i) :
    UpperMass s (fun i=> w i*f i) := by
  classical
  intro t ht hu
  by_cases h : ∃ i∈t,f i<0
  · obtain ⟨i,hi,hneg⟩ := h
    have H : ∑j∈s\t,w j*f j ≤ 0 := by
      apply sum_nonpos
      intro j hj
      obtain ⟨hjs,hjt⟩ := mem_sdiff.mp hj
      have hji : j ≤ i := le_of_not_ge fun hij => hjt (hu hi hjs hij)
      exact mul_nonpos_of_nonneg_of_nonpos (hw _ hjs) ((hf hjs (ht hi) hji).trans hneg.le)
    have hsum := sum_sdiff ht (f:=fun j=> w j*f j)
    linarith
  · push Not at h
    exact sum_nonneg fun i hi => mul_nonneg (hw _ (ht hi)) (h i hi)

end MO121687.Full

end

section


namespace MO121687.Full
open Finset MO121687.TopHinge MO121687.TopOrder

def doubleGain (g u d : ℕ) : ℚ :=
  (1-(u:ℚ)/g)*((2*u).choose d:ℚ) + ((u:ℚ)/g)*((2*u-2).choose d:ℚ)

def doubleGap (g u d : ℕ) : ℚ :=
  ((2*u).choose d:ℚ)*(misses g)^d-doubleGain g u d

private theorem doubleGain_convolution (g u v d : ℕ) :
    TopHinge.gain univ (fourMass g u v) (slots 0) (2*u+v) d =
      ∑ ij ∈ antidiagonal d, doubleGain g u ij.1*singleGain g v ij.2 := by
  have ha (i : Bool) : 2*i.toNat≤2*u ∨ bernMass g u i=0 := by
    cases i <;> by_cases hu : u=0 <;> simp [bernMass,hu] <;> omega
  have hb (i : Bool) : i.toNat ≤ v ∨ bernMass g v i=0 := by
    cases i <;> by_cases hv : v=0 <;> simp [bernMass,hv] <;> omega
  rw [show TopHinge.gain univ (fourMass g u v) (slots 0) (2*u+v) d =
      ∑ ij ∈ antidiagonal d, TopHinge.gain univ (bernMass g u) (fun i => 2*i.toNat) (2*u) ij.1 *
        TopHinge.gain univ (bernMass g v) Bool.toNat v ij.2 from
      gain_independent_layers _ _ _ _ _ _ _ ha hb]
  apply sum_congr rfl
  intro ij hij
  simp [TopHinge.gain,bernMass,doubleGain,singleGain]
  ring

theorem doubleGap_zero_one (g u d : ℕ) (hg : 0< g) (hd : d<2) : doubleGap g u d=0 := by
  by_cases hu : u=0
  · subst u
    interval_cases d <;> simp [doubleGap,doubleGain]
  have hu2 : 2≤2*u := by omega
  interval_cases d
  · unfold doubleGap doubleGain; simp
  · simp only [doubleGap,doubleGain,pow_one,Nat.choose_one_right,Nat.cast_mul,Nat.cast_ofNat,
      Nat.cast_sub hu2]
    unfold misses hit
    field_simp
    ring

private theorem pascal_twice (m k : ℕ) :
    (m+2).choose (k+2)+m.choose k = m.choose (k+2)+2*(m+1).choose (k+1) := by
  simp only [Nat.choose_succ_succ,Nat.succ_eq_add_one]
  rw [show k+1+1=k+2 by omega]
  omega

theorem doubleGap_factor (g u d : ℕ) (hg : 0< g) (hd : 2≤ d) :
    (g:ℚ)*(d.choose 2:ℚ)*doubleGap g u d =
      ((2*u-2).choose (d-2):ℚ)*(u:ℚ)*((2*u-1)*denseSlope g d-(d.choose 2:ℚ)) := by
  by_cases hu : u=0
  · subst u
    have H : Nat.choose 0 d=0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [doubleGap,doubleGain,H]
  have hu2 : 2≤2*u := by omega
  have hpas : ((2*u).choose d:ℚ) + ((2*u-2).choose (d-2):ℚ) =
      ((2*u-2).choose d:ℚ)+2*((2*u-1).choose (d-1):ℚ) := by
    have h := pascal_twice (2*u-2) (d-2)
    rw [show 2*u-2+2=2*u by omega,show d-2+2=d by omega,show 2*u-2+1=2*u-1 by omega,
      show d-2+1=d-1 by omega] at h
    exact_mod_cast h
  have hder : 2*(u:ℚ)*((2*u-1).choose (d-1):ℚ) = ((2*u).choose d:ℚ)*(d:ℚ) := by
    have h := Nat.add_one_mul_choose_eq (2*u-1) (d-1)
    rw [show 2*u-1+1=2*u by omega,show d-1+1=d by omega] at h
    exact_mod_cast h
  have hdelta : (u:ℚ)*(((2*u).choose d:ℚ)-((2*u-2).choose d:ℚ)) =
      (d:ℚ)*((2*u).choose d:ℚ)-u*((2*u-2).choose (d-2):ℚ) := by
    linear_combination (u:ℚ)*hpas+hder
  have hstep : (g:ℚ)*doubleGap g u d = denseSlope g d*((2*u).choose d:ℚ) -
      u*((2*u-2).choose (d-2):ℚ) := by
    calc
      _ = (g:ℚ)*((misses g)^d-1)*((2*u).choose d:ℚ) +
        (u:ℚ)*(((2*u).choose d:ℚ)-((2*u-2).choose d:ℚ)) := by
          unfold doubleGap doubleGain
          field_simp
          ring
      _ = _ := by rw [hdelta]; unfold denseSlope; ring
  have HC : ((2*u).choose d:ℚ)*(d.choose 2:ℚ) = (u:ℚ)*(2*u-1)*((2*u-2).choose (d-2):ℚ) := by
    have h : ((2*u).choose d:ℚ)*(d.choose 2:ℚ) =
      ((2*u).choose 2:ℚ)*((2*u-2).choose (d-2):ℚ) := by exact_mod_cast Nat.choose_mul (n:=2*u) hd
    have htwo := twice_choose (2*u) (by omega)
    push_cast at htwo
    rw [h]
    linear_combination ((2*u-2).choose (d-2):ℚ)*htwo/2
  linear_combination (d.choose 2:ℚ)*hstep+denseSlope g d*HC

/-- Pointwise convolution lifts the one-dimensional double-layer upper-set
comparison to the two independent layers of a complete q=0 component. -/
theorem joint_of_double {k g s b : ℕ} (hg : 2≤ g)
    (hdbl : ∀ d, UpperMass (layerSupport k g s) (fun u=> layerWeight k g s u*doubleGap g u d)) :
    ComponentCertificate k g 0 s b := by
  intro d _ t ht hupper
  let U := layerSupport k g s
  let V := layerSupport k g b
  let W := layerWeight k g s
  let Z := layerWeight k g b
  let p := misses g
  have hW (u) : 0≤ W u := by dsimp [W,layerWeight]; positivity
  have hZ (v) : 0≤ Z v := by dsimp [Z,layerWeight]; positivity
  have hp := misses_nonneg g (by omega)
  have hg' : (0:ℚ)< g := by positivity
  have hOne (e) : UpperMass V (fun v=> Z v*((v.choose e:ℚ)*p^e)-Z v*singleGain g v e) := by
    intro T hT _
    exact sum_nonneg fun v _ => sub_nonneg.mpr
      (mul_le_mul_of_nonneg_left (singleGain_le g v e (by omega)) (hZ _))
  have hD (e) : UpperMass U (fun u=> W u*(((2*u).choose e:ℚ)*p^e)-W u*doubleGain g u e) := by
    simpa only [doubleGap,mul_sub] using hdbl e
  let A (ij : ℕ × ℕ) (z : ℕ × ℕ) :=
    (W z.1*(((2*z.1).choose ij.1:ℚ)*p^ij.1))*(Z z.2*((z.2.choose ij.2:ℚ)*p^ij.2)) -
    (W z.1*doubleGain g z.1 ij.1)*(Z z.2*singleGain g z.2 ij.2)
  have hA (ij : ℕ × ℕ) : UpperMass (grid k g s b) (A ij) := by
    apply upperMass_product (hD _) (hOne _)
    · intro u hu
      have hgu : u≤ g := (Finset.mem_filter.mp hu).2.1
      have huq : (u:ℚ)≤ g := by exact_mod_cast hgu
      have h : 0≤1-(u:ℚ)/g := sub_nonneg.mpr ((div_le_one hg').mpr huq)
      apply mul_nonneg (hW u)
      unfold doubleGain
      positivity
    · intro v _
      exact mul_nonneg (hZ v) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _))
  have he (z : ℕ × ℕ) : gridWeight k g s b z * localGap g (totalSlots 0 g z.1 z.2) d 0 z.1 z.2 =
      ∑ ij∈antidiagonal d,A ij z := by
    rw [localGap,show totalSlots 0 g z.1 z.2=2*z.1+z.2 by simp [totalSlots],
      doubleGain_convolution,Nat.add_choose_eq,Nat.cast_sum,sum_mul,mul_sub,mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro ij hij
    have h := mem_antidiagonal.mp hij
    rw [←h,pow_add,Nat.cast_mul]
    dsimp [A,W,Z,p,gridWeight]
    ring
  simp_rw [he]
  rw [sum_comm]
  exact sum_nonneg fun ij _ => hA ij t ht hupper

end MO121687.Full

end

section


namespace MO121687.Full
open Finset MO121687.TopHinge MO121687.TopOrder

/-- First and second factorial moments of the unnormalized doubled-subset law. -/
def denseMoment (k g s : ℕ) : Prop :=
  let S := layerSupport k g s
  let W := layerWeight k g s
  (∑ u∈S,W u*u*((u:ℚ)-1))*((k:ℚ)+g-1) =
    (∑ u∈S,W u*u)*((g:ℚ)-1)*((s:ℚ)-1)

/-- The sharp dense threshold gives the one-dimensional double-layer
certificate for every k,s and each of the finitely many small top sizes. -/
theorem dense_double_upper (k g s d : ℕ) (hg : 2≤ g) (hsmall : g<40)
    (hs : 1≤ s) (hdensity : 31*(k+g-1)≤34*(s-1)) (hmoment : denseMoment k g s) :
    UpperMass (layerSupport k g s) (fun u=> layerWeight k g s u*doubleGap g u d) := by
  let U := layerSupport k g s
  let W := layerWeight k g s
  have hW (u) : 0≤ W u := by dsimp [W,layerWeight]; positivity
  by_cases hd : d<2
  · intro t ht hu
    simp [doubleGap_zero_one g _ d (by omega) hd]
  by_cases high : 2*g< d
  · intro t ht _
    apply sum_nonneg
    intro u hu
    have hug : u≤ g := (mem_filter.mp (ht hu)).2.1
    have h0 : (2*u).choose d=0 := Nat.choose_eq_zero_of_lt (by omega)
    have h1 : (2*u-2).choose d=0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [doubleGap,doubleGain,h0,h1]
  let a := denseSlope g d
  let c : ℚ := d.choose 2
  let G : ℚ := (g:ℚ)-1
  let N : ℚ := (k:ℚ)+g-1
  let K : ℚ := (s:ℚ)-1
  let P := ∑ u∈U, W u*u
  let Q := ∑ u∈U, W u*u*((u:ℚ)-1)
  have hP : 0≤ P := sum_nonneg fun u _ => mul_nonneg (hW u) (Nat.cast_nonneg u)
  have hG : 0≤ G := by dsimp [G]; exact_mod_cast (show (0:ℤ)≤ g-1 by omega)
  have hN : 0< N := by dsimp [N]; exact_mod_cast (show (0:ℤ)< k+g-1 by omega)
  have hC : 0< c := by dsimp [c]; exact_mod_cast Nat.choose_pos (show 2≤ d by omega)
  have hF := denseSlope_bound g d hg hsmall (by omega) (by omega)
  change c*17 ≤ a*(17+31*G) at hF
  have ha : 0≤ a := nonneg_of_mul_nonneg_left ((by positivity : 0≤ c*17).trans hF)
    (by positivity : 0<17+31*G)
  have hR : 31*N≤34*K := by
    have h := (Nat.cast_le (α:=ℚ)).mpr hdensity
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (show 1≤ k+g by omega),
      Nat.cast_sub hs,Nat.cast_add,Nat.cast_one,N,K] using h
  have hm : Q*N=P*G*K := hmoment
  have hQ : 31*P*G ≤ 34*Q := by
    apply le_of_mul_le_mul_right (a:=N) _ hN
    have h := mul_le_mul_of_nonneg_right hR (mul_nonneg hP hG)
    linear_combination h - 34*hm
  have hmass : 0≤∑ u∈U,(W u*(u:ℚ))*((2*u-1)*a-c) := by
    have htotal : (∑ u∈U,(W u*(u:ℚ))*((2*u-1)*a-c)) = (P+2*Q)*a-P*c := by
      dsimp [P,Q]
      simp only [add_mul,sub_mul,sum_mul,mul_sum,←sum_add_distrib,←sum_sub_distrib]
      apply sum_congr rfl
      intro u _
      ring
    rw [htotal]
    have h1 := mul_le_mul_of_nonneg_left hF hP
    have h2 := mul_le_mul_of_nonneg_right hQ ha
    linarith only [h1,h2]
  let B (u : ℕ) := (W u*(u:ℚ))*((2*u-1)*a-c)
  have HB : UpperMass U B := by
    apply upperMass_one_crossing U (fun u=> W u*u) (fun u=>(2*u-1)*a-c)
    · intro u _; exact mul_nonneg (hW u) (Nat.cast_nonneg _)
    · intro u _ v _ huv
      have h : (u:ℚ)≤ v := by exact_mod_cast huv
      exact sub_le_sub_right (mul_le_mul_of_nonneg_right (by linarith) ha) _
    · exact hmass
  let F (u : ℕ) : ℚ := ((2*u-2).choose (d-2):ℚ)/((g:ℚ)*c)
  have hgc : (0:ℚ)< g*c := by positivity
  have H := upperMass_mul (r:=F) HB (fun u _ => by dsimp [F]; positivity)
    (by
      intro u _ v _ huv
      apply (div_le_div_iff_of_pos_right hgc).mpr
      exact_mod_cast Nat.choose_le_choose (d-2) (show 2*u-2≤2*v-2 by omega))
  intro t ht hu
  refine (H t ht hu).trans_eq (sum_congr rfl ?_)
  intro u _
  have hf := doubleGap_factor g u d (by omega) (by omega)
  change (g:ℚ)*c*doubleGap g u d = _ at hf
  change F u*B u=W u*doubleGap g u d
  calc
    _ = W u*(((2*u-2).choose (d-2):ℚ)*(u:ℚ)*((2*u-1)*a-c))/((g:ℚ)*c) := by
      dsimp [F,B]; ring
    _ = W u*((g:ℚ)*c*doubleGap g u d)/((g:ℚ)*c) := by rw [hf]
    _ = _ := by field_simp

theorem dense_component_cert (k g s b : ℕ) (hg : 2≤ g) (hsmall : g<40)
    (hs : 1≤ s) (hdensity : 31*(k+g-1)≤34*(s-1)) (hmoment : denseMoment k g s) :
    ComponentCertificate k g 0 s b :=
  joint_of_double hg (dense_double_upper k g s · hg hsmall hs hdensity hmoment)

end MO121687.Full

end

section


namespace MO121687.Full
open Finset

private theorem range_vandermonde (k g s : ℕ) :
    (∑ i ∈ range (s+1), (g.choose i:ℚ)*(k.choose (s-i):ℚ)) = ((k+g).choose s:ℚ) := by
  have H := Nat.add_choose_eq g k s
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => g.choose i*k.choose j)] at H
  rw [Nat.add_comm] at H
  exact_mod_cast H.symm

/-- Every factorial moment of the unnormalized top-group hypergeometric law. -/
theorem layerWeight_moment (k g s j : ℕ) (hj : j≤ s) (hg : j≤ g) :
    (∑ i ∈ layerSupport k g s, layerWeight k g s i*(i.choose j:ℚ)) =
      (g.choose j:ℚ)*((k+g-j).choose (s-j):ℚ) := by
  have hsub : layerSupport k g s ⊆ range (s+1) := filter_subset _ _
  rw [sum_subset hsub]
  swap
  · intro i hi hn
    have h : g < i ∨ k < s-i := by
      by_contra! hc
      exact hn (mem_filter.mpr ⟨hi,hc.1,hc.2⟩)
    rcases h with h | h <;> simp [layerWeight,Nat.choose_eq_zero_of_lt h]
  let l := s-j
  have hct : s+1=j+(l+1) := by dsimp [l]; omega
  rw [hct, sum_range_add]
  have hz : (∑ i ∈ range j, layerWeight k g s i*(i.choose j:ℚ)) = 0 :=
    sum_eq_zero (fun i hi => by simp [Nat.choose_eq_zero_of_lt (mem_range.mp hi)])
  rw [hz,zero_add]
  have hterm (i : ℕ) : layerWeight k g s (j+i)*((j+i).choose j:ℚ) =
      (g.choose j:ℚ)*(((g-j).choose i:ℚ)*(k.choose (l-i):ℚ)) := by
    have H := Nat.choose_mul (n:=g) (k:=j+i) (s:=j) (by omega)
    rw [show j+i-j=i by omega] at H
    have H' : (g.choose (j+i):ℚ)*((j+i).choose j:ℚ) =
      (g.choose j:ℚ)*((g-j).choose i:ℚ) := by exact_mod_cast H
    unfold layerWeight
    rw [show s-(j+i)=l-i by dsimp [l]; omega]
    linear_combination (k.choose (l-i):ℚ)*H'
  simp_rw [hterm]
  rw [←mul_sum, range_vandermonde, show k+(g-j)=k+g-j by omega]

def layerProb (k g s i : ℕ) : ℚ := layerWeight k g s i/((k+g).choose s:ℚ)

theorem layerProb_nonneg (k g s i : ℕ) : 0≤ layerProb k g s i := by
  unfold layerProb layerWeight
  positivity

theorem layerProb_mass (k g s : ℕ) (hs : s≤ k+g) :
    ∑ i ∈ layerSupport k g s, layerProb k g s i = 1 := by
  have H := layerWeight_moment k g s 0 (by omega) (by omega)
  simp at H
  unfold layerProb
  simp_rw [div_eq_mul_inv]
  rw [←sum_mul,H,mul_inv_cancel₀ (by exact_mod_cast (Nat.choose_pos hs).ne')]

theorem layerProb_mean (k g s : ℕ) (hg : 0< g) (hs : s≤ k+g) :
    (∑ i ∈ layerSupport k g s, layerProb k g s i*((i:ℚ)/g)) = (s:ℚ)/(k+g) := by
  by_cases h0 : s=0
  · subst s
    rw [Nat.cast_zero,zero_div]
    apply sum_eq_zero
    intro i hi
    have hh := mem_range_succ_iff.mp (mem_filter.mp hi).1
    have hz : i=0 := by omega
    simp [hz]
  have H := layerWeight_moment k g s 1 (by omega) hg
  simp only [Nat.choose_one_right] at H
  have hchoose : ((k+g:ℕ):ℚ)*((k+g-1).choose (s-1):ℚ) = ((k+g).choose s:ℚ)*s := by
    have hr := Nat.add_one_mul_choose_eq (k+g-1) (s-1)
    rw [Nat.sub_add_cancel (show 1≤ k+g by omega),Nat.sub_add_cancel (show 1≤ s by omega)] at hr
    exact_mod_cast hr
  have hd : ((k+g).choose s:ℚ)≠0 := by exact_mod_cast (Nat.choose_pos hs).ne'
  calc
    _ = (∑ i ∈ layerSupport k g s, layerWeight k g s i*(i:ℚ)) / (((k+g).choose s:ℚ)*g) := by
      rw [div_eq_mul_inv, sum_mul]
      exact sum_congr rfl fun i _ => by unfold layerProb; simp only [div_eq_mul_inv,mul_inv_rev]; ring
    _ = _ := by
      rw [H]
      push_cast at hchoose
      field_simp
      linear_combination hchoose

end MO121687.Full

end

section


namespace MO121687.Full
open Finset

theorem layer_denseMoment (k g s : ℕ) (hg : 2≤ g) (hs : 2≤ s) : denseMoment k g s := by
  let n := k+g
  let W := layerWeight k g s
  let U := layerSupport k g s
  let H := (n-1).choose (s-1)
  let K := (n-2).choose (s-2)
  have h1 : (∑u∈U,W u*(u:ℚ)) = (g:ℚ)*H := by
    simpa only [Nat.choose_one_right] using (layerWeight_moment k g s 1 (by omega) (by omega))
  have h2 := layerWeight_moment k g s 2 hs hg
  have hQ : (∑u∈U,W u*(u:ℚ)*((u:ℚ)-1)) = (g:ℚ)*(g-1)*K := by
    have hterm (u : ℕ) : W u*(u:ℚ)*((u:ℚ)-1) = (W u*(u.choose 2:ℚ))*2 := by
      cases u with
      | zero => simp
      | succ u => linear_combination -(W (u+1))*twice_choose (u+1) (by omega)
    simp_rw [hterm]
    change (∑ u∈layerSupport k g s,layerWeight k g s u*(u.choose 2:ℚ)*2) = _
    rw [←sum_mul,h2]
    linear_combination (K:ℚ)*twice_choose g (by omega)
  have hrat : ((n:ℚ)-1)*(K:ℚ) = (H:ℚ)*((s:ℚ)-1) := by
    have h := Nat.add_one_mul_choose_eq (n-2) (s-2)
    have hn : 2≤ n := by dsimp [n]; omega
    rw [show n-2+1=n-1 by omega, show s-2+1=s-1 by omega] at h
    have hz : ((n-1:ℕ):ℚ)*(K:ℚ) = (H:ℚ)*((s-1:ℕ):ℚ) := by exact_mod_cast h
    simpa only [Nat.cast_sub (show 1≤ n by omega),Nat.cast_sub (show 1≤ s by omega),
      Nat.cast_one] using hz
  change (∑u∈U,W u*(u:ℚ)*((u:ℚ)-1))*((k:ℚ)+g-1) =
    (∑u∈U,W u*(u:ℚ))*((g:ℚ)-1)*((s:ℚ)-1)
  rw [hQ,h1]
  have hN : (n:ℚ) = (k:ℚ)+g := by simp [n]
  rw [←hN]
  linear_combination (g:ℚ)*((g:ℚ)-1)*hrat

theorem dense_zero_certificate {k g s b : ℕ} (hg : 2≤ g) (hsmall : g<40)
    (hdensity : 31*(k+g-1) ≤ 34*(s-1)) : ComponentCertificate k g 0 s b := by
  have hs : 2≤ s := by omega
  exact dense_component_cert k g s b hg hsmall (by omega) hdensity (layer_denseMoment k g s hg hs)

end MO121687.Full

end

section


namespace MO121687.TopHinge

open Finset

/-- The expected loss above level two in L iid Bernoulli trials. -/
def binCall (g L : ℕ) : ℚ :=
  2*misses g^L + (L:ℚ)*hit g*misses g^(L-1) - 2 + (L:ℚ)*hit g

/-- Its forward slope at L. -/
def binSlope (g L : ℕ) : ℚ :=
  hit g * (1-misses g^L - (L:ℚ)*hit g*misses g^(L-1))

theorem putGap_two_eq_call (g u v : ℕ) :
    putGap g (2*u+v) 0 u v 2 = binCall g (2*u+v) - ((u:ℚ)/g)*((v:ℚ)/g) := by
  rw [putGap_two]
  unfold binCall hit
  push_cast
  ring

theorem binCall_succ (g L : ℕ) :
    binCall g (L+1) = binCall g L + binSlope g L := by
  cases L with
  | zero => simp [binCall,binSlope,misses]; ring
  | succ L =>
    simp only [binCall,binSlope,Nat.cast_add,Nat.cast_one,
      Nat.add_sub_cancel, pow_succ, misses]
    ring

theorem binSlope_mono (g : ℕ) (hg : 0< g) : Monotone (binSlope g) := by
  apply monotone_nat_of_le_succ
  intro L
  cases L with
  | zero => simp [binSlope,misses]
  | succ L =>
    have hpos : 0 ≤ ((L:ℚ)+1)*(hit g)^3*(misses g)^L := by
      have h := misses_nonneg _ hg
      have hu : 0 ≤ hit g := by unfold hit; positivity
      positivity
    apply sub_nonneg.mp
    calc
      (0:ℚ) ≤ _ := hpos
      _ = _ := by
        simp only [binSlope,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ,misses]
        ring

private theorem seq_tangent (F S : ℕ → ℚ) (hF : ∀ k, F (k+1)=F k+S k)
    (hS : Monotone S) (m k : ℕ) :
    F m + ((k:ℚ)-m)*S m ≤ F k := by
  have hpair (j l : ℕ) :
      F j + (l:ℚ)*S j ≤ F (j+l) ∧ F (j+l) ≤ F j + (l:ℚ)*S (j+l) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [←Nat.add_assoc, hF]
      push_cast
      constructor
      · linarith only [ih.1, hS (show j ≤ j+l by omega)]
      · have htop := hS (show j+l ≤ j+l+1 by omega)
        have hl := mul_le_mul_of_nonneg_left htop (show 0≤(l:ℚ) by positivity)
        linarith only [ih.2, htop, hl]
  by_cases hm : m≤ k
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hm
    simpa using (hpair m l).1
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show k≤ m by omega)
    have H := (hpair k l).2
    push_cast
    linarith only [H]

def callA (g : ℕ) : ℚ := (misses g)^(2*g)*(2+2/(misses g))

def callB (g : ℕ) : ℚ := 1-(misses g)^(2*g)*(1+2/(misses g))

theorem binCall_tangent (g k : ℕ) (hg : 2≤ g) :
    callA g + callB g*((k:ℚ)/g-2) ≤ binCall g k := by
  have HG : (1:ℚ)< g := by exact_mod_cast hg
  have hp : misses g≠0 := ne_of_gt (sub_pos.mpr ((div_lt_one (by positivity)).mpr HG))
  have hmem : (misses g)^(2*g-1) = (misses g)^(2*g)/(misses g) := by
    apply (eq_div_iff hp).mpr
    rw [← pow_succ, show 2*g-1+1=2*g by omega]
  have ha : binCall g (2*g)=callA g := by
    unfold binCall callA
    rw [hmem]
    push_cast
    unfold hit
    field_simp
    ring
  have hb : binSlope g (2*g)=callB g/(g:ℚ) := by
    unfold binSlope callB
    rw [hmem]
    push_cast
    unfold hit
    field_simp
    ring
  have H := seq_tangent (binCall g) (binSlope g) (binCall_succ g) (binSlope_mono g (by omega)) (2*g) k
  rw [ha,hb] at H
  push_cast at H
  convert H using 1
  field_simp


/-- The classical monotonicity follows by a single Bernoulli estimate. -/
theorem misses_self_pow_step (g : ℕ) (hg : 2≤ g) :
    (misses g)^g ≤ (misses (g+1))^(g+1) := by
  have HG : (1:ℚ)< g := by exact_mod_cast hg
  have hp : 0< misses g := sub_pos.mpr ((div_lt_one (by positivity)).mpr HG)
  have hp' : 0< misses (g+1) := by
    unfold misses hit
    push_cast
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  have hgm : (0:ℚ)< g-1 := by linarith
  let x := 1/(((g:ℚ)-1)*(g+1))
  have hx : 0< x := by dsimp [x]; positivity
  have hb := one_add_mul_le_pow (show (-2:ℚ)≤ x by linarith) g
  have hratio : misses g*(1+x)=misses (g+1) := by
    unfold misses hit x
    push_cast
    field_simp
    ring
  have hbase : 1 ≤ (1+(g:ℚ)*x)*misses (g+1) := by
    unfold x misses hit
    push_cast
    field_simp
    linarith
  calc
    _ = (misses g)^g*1 := by ring
    _ ≤ (misses g)^g*((1+(g:ℚ)*x)*misses (g+1)) :=
      mul_le_mul_of_nonneg_left hbase (pow_nonneg hp.le _)
    _ ≤ (misses g)^g*((1+x)^g*misses (g+1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hp'.le) (pow_nonneg hp.le _)
    _ = _ := by rw [←mul_assoc,←mul_pow,hratio,pow_succ]

private theorem second_order_bernoulli (x : ℚ) (hx : 0≤ x) (n : ℕ) :
    1+(n:ℚ)*x+(n:ℚ)*(n-1)*x^2/2 ≤ (1+x)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0≤(n:ℚ)*(n-1) := by
      cases n with
      | zero => norm_num
      | succ n =>
        push_cast
        rw [add_sub_cancel_right]
        positivity
    have hC := mul_nonneg hp (pow_nonneg hx 3)
    push_cast
    rw [pow_succ (1+x) n]
    linarith only [mul_le_mul_of_nonneg_right ih (show 0≤1+x by linarith),hC]

theorem misses_self_pow_le (g : ℕ) (hg : 2≤ g) : (misses g)^g ≤ 2/5 := by
  have HG : (1:ℚ)< g := by exact_mod_cast hg
  have hp : 0< misses g := sub_pos.mpr ((div_lt_one (by positivity)).mpr HG)
  have hgm : (0:ℚ)< g-1 := by linarith
  let x := 1/((g:ℚ)-1)
  have hx : 0< x := by dsimp [x]; positivity
  have ha := second_order_bernoulli x hx.le g
  have hbase : (5:ℚ)/2 ≤ 1+(g:ℚ)*x+g*(g-1)*x^2/2 := by
    unfold x
    field_simp
    linarith
  have hB := le_trans hbase ha
  have hratio : (1+x)*misses g=1 := by
    unfold x misses hit
    field_simp
    ring
  have H := mul_le_mul_of_nonneg_right hB (pow_nonneg hp.le g)
  rw [← mul_pow, hratio,one_pow] at H
  linarith

theorem call_bounds (g : ℕ) (hg : 40≤ g) :
    13/25 ≤ callA g ∧ 1/2 ≤ callB g ∧ callB g ≤ 61/100 := by
  have HG : (40:ℚ)≤ g := by exact_mod_cast hg
  have hp : 0< misses g := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  have hlow (k : ℕ) : 40≤ k → (misses 40)^40≤(misses k)^k := by
    intro hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ih.trans (misses_self_pow_step n (by omega))
  have hpow : (13:ℚ)/100 ≤ (misses g)^(2*g) := by
    rw [Nat.mul_comm, pow_mul]
    have h := pow_le_pow_left₀ (pow_nonneg (misses_nonneg 40 (by decide)) 40) (hlow g hg) 2
    exact le_trans (by norm_num [misses,hit] : (13:ℚ)/100 ≤ ((misses 40)^40)^2) h
  have hpow' : (misses g)^(2*g) ≤ (4:ℚ)/25 := by
    rw [Nat.mul_comm,pow_mul]
    exact le_trans (pow_le_pow_left₀ (pow_nonneg hp.le g) (misses_self_pow_le g (by omega)) 2)
      (by norm_num)
  have hrat : (2:ℚ) ≤ 2/(misses g) := by
    apply (le_div_iff₀ hp).mpr
    unfold misses hit
    have : (0:ℚ)≤1/g := by positivity
    linarith
  have hrat' : 2/(misses g) ≤ (80:ℚ)/39 := by
    apply (div_le_iff₀ hp).mpr
    unfold misses hit
    field_simp
    linarith
  unfold callA callB
  constructor
  · linarith only [mul_le_mul hpow (show 4≤2+2/misses g by linarith)
        (by norm_num : (0:ℚ)≤4) (pow_nonneg hp.le (2*g))]
  · constructor
    · linarith only [mul_le_mul hpow' (show 1+2/misses g≤1+(80:ℚ)/39 by linarith)
          (by linarith : 0≤1+2/misses g) (by norm_num : (0:ℚ)≤4/25)]
    · linarith only [mul_le_mul hpow (show 3≤1+2/misses g by linarith)
          (by norm_num : (0:ℚ)≤3) (pow_nonneg hp.le (2*g))]


/-- Weighted covariance on any finite subset of a chain. -/
theorem centered_mono_nonneg {α : Type*} [LinearOrder α] (I : Finset α)
    (w f x : α → ℚ) (t : ℚ) (hw : ∀ i ∈ I, 0≤ w i)
    (h1 : ∑ i ∈ I, w i = 1) (ht : ∑ i ∈ I, w i*x i=t)
    (hf : MonotoneOn f (I : Set α)) (hx : MonotoneOn x (I : Set α)) :
    0 ≤ ∑ i ∈ I, w i*f i*(x i-t) := by
  classical
  have hzero : ∑ i ∈ I, w i*(x i-t)=0 := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib,←sum_mul,h1,ht]
    ring
  have sep (a b : α → ℚ) :
      (∑ i ∈ I, ∑ j ∈ I, (w i*a i)*(w j*b j)) =
        (∑ i ∈ I, w i*a i)*(∑ j ∈ I, w j*b j) := by
    rw [sum_mul]
    exact sum_congr rfl fun i _ => (mul_sum ..).symm
  have hpair (i j : α) (hi : i∈I) (hj : j∈I) :
      0≤(w i*w j)*((f i-f j)*(x i-x j)) := by
    apply mul_nonneg (mul_nonneg (hw i hi) (hw j hj))
    rcases le_total i j with hij | hji
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf hi hj hij))
        (sub_nonpos.mpr (hx hi hj hij))
    · exact mul_nonneg (sub_nonneg.mpr (hf hj hi hji)) (sub_nonneg.mpr (hx hj hi hji))
  have H := sum_nonneg (fun i hi => sum_nonneg (fun j hj => hpair i j hi hj))
  have expand (i j : α) : (w i*w j)*((f i-f j)*(x i-x j)) =
      (w i*(f i*(x i-t)))*(w j*1) - (w i*f i)*(w j*(x j-t)) -
      (w i*(x i-t))*(w j*f j) + (w i*1)*(w j*(f j*(x j-t))) := by ring
  simp_rw [expand,sum_add_distrib,sum_sub_distrib] at H
  rw [sep _ (fun _ => 1),sep _ (fun j => x j-t),sep (fun i => x i-t),
    sep (fun _ => 1)] at H
  simp only [mul_one,hzero,h1,one_mul,mul_zero,zero_mul,sub_zero,←mul_assoc] at H
  linarith only [H]

private theorem strike_two_scalar (A B t z yn : ℚ)
    (hA : 13/25≤ A) (hB : 1/2≤ B) (hB' : B≤61/100)
    (hy : 0≤ yn) (hy' : yn≤1/40) (hz : z=2-2*t-2*yn) :
    (t≤ B → 0≤ A-2*B+2*B*t+(B-t)*z) ∧
      (B≤ t → 0≤ A-2*B+2*B*t+(B-t)) := by
  constructor
  · intro h
    rw [hz]
    have hprod := mul_le_mul_of_nonneg_right hB' hy
    have hs : yn^2≤(1/40:ℚ)^2 := pow_le_pow_left₀ hy hy' 2
    nlinarith only [sq_nonneg (t-(1-yn)/2), hA, hprod, hy, hy', hs]
  · intro h
    have := mul_nonneg (show 0≤2*B-1 by linarith) (sub_nonneg.mpr h)
    nlinarith only [this, sq_nonneg (B-1/2), hA]

/-- Rational coefficient bounds sufficient for the second put. -/
def CallBounds (g : ℕ) := 13/25 ≤ callA g ∧ 1/2 ≤ callB g ∧ callB g ≤ 61/100

/-- A covariance proof of the second strike on any independent pair of
finite laws with the specified normalized means. Only monotonicity of the
test on the actual support rectangle is used. -/
theorem second_put_of_bounds (g : ℕ) (hg : 2≤ g) (hbounds : CallBounds g) (I J : Finset ℕ) (w v : ℕ → ℚ)
    (t z yn : ℚ) (hy : 0≤ yn) (hy' : yn≤1/40) (hz : z=2-2*t-2*yn)
    (hw : ∀ i ∈ I, 0≤ w i) (hv : ∀ j ∈ J, 0≤ v j)
    (hw1 : ∑ i ∈ I, w i = 1) (hv1 : ∑ j ∈ J, v j = 1)
    (ht : ∑ i ∈ I, w i*((i:ℚ)/g)=t) (hzm : ∑ j ∈ J, v j*((j:ℚ)/g)=z)
    (hJ : ∀ j ∈ J, j≤ g)
    (f : ℕ → ℕ → ℚ) (hf : ∀ i ∈ I, ∀ j ∈ J, 0≤ f i j)
    (hfi : ∀ j ∈ J, MonotoneOn (fun i => f i j) (I : Set ℕ))
    (hfj : ∀ i ∈ I, MonotoneOn (f i) (J : Set ℕ)) :
    0 ≤ ∑ j ∈ J, v j * ∑ i ∈ I, w i * f i j * putGap g (2*i+j) 0 i j 2 := by
  let X := fun i : ℕ => (i:ℚ)/g
  let A := callA g
  let B := callB g
  obtain ⟨hA,hB,hB'⟩ := hbounds
  have hco := strike_two_scalar A B t z yn hA hB hB' hy hy' hz
  have HG : (0:ℚ)< g := by positivity
  have hXm : Monotone X := fun _ _ hij => div_le_div_of_nonneg_right (by exact_mod_cast hij) HG.le
  have hXu (j : ℕ) (hj : j∈J) : X j≤1 := by
    exact (div_le_one HG).mpr (by exact_mod_cast hJ j hj)
  let F := fun j => ∑ i ∈ I, w i*f i j
  have hF (j : ℕ) (hj : j∈J) : 0≤ F j := sum_nonneg fun i hi => mul_nonneg (hw i hi) (hf i hi j hj)
  have hFm : MonotoneOn F (J : Set ℕ) := by
    intro j hj k hk hjk
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hfj i hi hj hk hjk) (hw i hi)
  have hrow (j : ℕ) (hj : j∈J) :
      F j*(A-2*B+2*B*t+(B-t)*X j) ≤
        ∑ i ∈ I, w i*f i j*putGap g (2*i+j) 0 i j 2 := by
    have H := centered_mono_nonneg I w (fun i => f i j) X t hw hw1 ht (hfi j hj) (hXm.monotoneOn _)
    have hfac : 0≤2*B-X j := by linarith only [hB,hXu j hj]
    have hl (i : ℕ) :
        (A-2*B+2*B*t+(B-t)*X j)+(2*B-X j)*(X i-t) ≤ putGap g (2*i+j) 0 i j 2 := by
      rw [putGap_two_eq_call]
      have h := binCall_tangent g (2*i+j) (by omega)
      push_cast at h
      dsimp [A,B,X]
      simp only [div_eq_mul_inv] at h ⊢
      linarith only [h]
    calc
      _ ≤ F j*(A-2*B+2*B*t+(B-t)*X j)+(∑ i ∈ I, w i*f i j*(X i-t))*(2*B-X j) :=
        le_add_of_nonneg_right (mul_nonneg H hfac)
      _ = ∑ i ∈ I, w i*f i j*((A-2*B+2*B*t+(B-t)*X j)+(2*B-X j)*(X i-t)) := by
        dsimp [F]
        rw [sum_mul,sum_mul,←sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      _ ≤ _ := sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (hl i) (mul_nonneg (hw i hi) (hf i hi j hj))
  have hsum :
      0≤∑ j ∈ J, v j*F j*(A-2*B+2*B*t+(B-t)*X j) := by
    rcases le_total t B with hh | hh
    · have H := centered_mono_nonneg J v F X z hv hv1 hzm hFm (hXm.monotoneOn _)
      have hs := add_nonneg
        (mul_nonneg (sum_nonneg (fun j hj => mul_nonneg (hv j hj) (hF j hj))) (hco.1 hh))
        (mul_nonneg H (sub_nonneg.mpr hh))
      calc
        (0:ℚ) ≤ _ := hs
        _ = _ := by
          rw [sum_mul,sum_mul,←sum_add_distrib]
          exact sum_congr rfl fun j _ => by ring
    · apply sum_nonneg
      intro j hj
      apply mul_nonneg (mul_nonneg (hv j hj) (hF j hj))
      have h := mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr (hXu j hj))
      linarith only [h,hco.2 hh]
  exact hsum.trans (sum_le_sum fun j hj => by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hrow j hj) (hv j hj))

theorem large_second_put (g : ℕ) (hg : 40≤ g) (I J : Finset ℕ) (w v : ℕ → ℚ)
    (t z yn : ℚ) (hy : 0≤ yn) (hy' : yn≤1/40) (hz : z=2-2*t-2*yn)
    (hw : ∀ i ∈ I, 0≤ w i) (hv : ∀ j ∈ J, 0≤ v j)
    (hw1 : ∑ i ∈ I, w i = 1) (hv1 : ∑ j ∈ J, v j = 1)
    (ht : ∑ i ∈ I, w i*((i:ℚ)/g)=t) (hzm : ∑ j ∈ J, v j*((j:ℚ)/g)=z)
    (hJ : ∀ j ∈ J, j≤ g)
    (f : ℕ → ℕ → ℚ) (hf : ∀ i ∈ I, ∀ j ∈ J, 0≤ f i j)
    (hfi : ∀ j ∈ J, MonotoneOn (fun i => f i j) (I : Set ℕ))
    (hfj : ∀ i ∈ I, MonotoneOn (f i) (J : Set ℕ)) :
    0 ≤ ∑ j ∈ J, v j * ∑ i ∈ I, w i * f i j * putGap g (2*i+j) 0 i j 2 :=
  second_put_of_bounds g (by omega) (call_bounds g hg) I J w v t z yn hy hy' hz hw hv
    hw1 hv1 ht hzm hJ f hf hfi hfj

end MO121687.TopHinge

end

section


namespace MO121687.TopHinge

open Finset

noncomputable def logMiss (g : ℕ) := (g:ℝ)*Real.log ((misses g:ℚ):ℝ)

private theorem logMiss_ge (g : ℕ) (hg : 40≤ g) : logMiss 40 ≤ logMiss g := by
  have H (k : ℕ) : 40≤ k → (misses 40)^40≤(misses k)^k := by
    intro hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ih.trans (misses_self_pow_step n (by omega))
  have hp : (0:ℚ)< misses g := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by exact_mod_cast (show 1< g by omega)))
  apply Real.exp_le_exp.mp
  unfold logMiss
  rw [Real.exp_nat_mul, Real.exp_nat_mul,Real.exp_log (by norm_num [misses,hit]),
    Real.exp_log (by exact_mod_cast hp)]
  exact_mod_cast H g hg

/-- Joint scalar bound for any pair of tilted means T,Z with combined count
at least 39/20. The half-exponential tangent avoids differentiation. -/
theorem first_scalar (g : ℕ) (hg : 40≤ g) (T Z : ℝ)
    (hT : T≤1) (hZ : Z≤1) (hW : 39/20≤2*T+Z) :
    (1-T)*(1-Z) ≤ Real.exp (logMiss g*(2*T+Z)) := by
  let W := 2*T+Z
  let c : ℝ := 39/20
  let a := logMiss 40
  have hW0 : c≤ W := hW
  have hW1 : W≤3 := by dsimp [W]; linarith
  have ha : -(40:ℝ)/39 ≤ a := by
    have h := Real.log_le_sub_one_of_pos (x := (40:ℝ)/39) (by norm_num)
    rw [show (40:ℝ)/39=(39/40:ℝ)⁻¹ by norm_num, Real.log_inv] at h
    change -40/39 ≤ (40:ℝ)*Real.log (↑(misses 40):ℝ)
    norm_num [misses,hit] at h ⊢
    linarith
  have hhalf : (3-W)/(3-c) ≤ Real.exp (a*(W-c)/2) := by
    have ht := Real.add_one_le_exp (a*(W-c)/2)
    have hm := mul_nonneg (show 0≤ a+40/39 by linarith) (sub_nonneg.mpr hW0)
    rw [show 3-c=(21:ℝ)/20 by norm_num [c]]
    apply (div_le_iff₀ (by norm_num)).mpr
    dsimp [c] at hm ht hW0 ⊢
    linarith only [hm,ht,hW0]
  have heq : Real.exp (a*c) = (39/40:ℝ)^78 := by
    have h : a*c = (78:ℕ)*Real.log ((39:ℝ)/40) := by norm_num [a,c,logMiss,misses,hit]; ring
    rw [h,Real.exp_nat_mul,Real.exp_log (by norm_num)]
  have hs : ((3-W)/(3-c))^2 ≤ Real.exp (a*(W-c)) := by
    have hpos : 0 ≤ (3-W)/(3-c) := div_nonneg (sub_nonneg.mpr hW1) (by norm_num [c])
    have he := pow_le_pow_left₀ hpos hhalf 2
    rw [← Real.exp_nat_mul] at he
    calc
      _ ≤ _ := he
      _ = _ := by congr 1; push_cast; ring
  have hc : (3-c)^2/8 ≤ Real.exp (a*c) := by
    rw [heq]
    norm_num [c]
  calc
    _ ≤ (3-W)^2/8 := by dsimp [W]; nlinarith only [sq_nonneg (2*(1-T)-(1-Z))]
    _ = ((3-c)^2/8)*(((3-W)/(3-c))^2) := by norm_num [c]; ring
    _ ≤ Real.exp (a*c)*Real.exp (a*(W-c)) :=
      mul_le_mul hc hs (sq_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (a*W) := by rw [←Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (logMiss_ge _ hg)
      (by dsimp [W]; linarith))

/-- Scalar comparison for a lower bound on the total tilted mean. -/
def FirstCurve (g : ℕ) (c : ℚ) := ∀ T Z : ℝ, T≤1 → Z≤1 → (c:ℝ)≤2*T+Z →
    (1-T)*(1-Z) ≤ Real.exp (logMiss g*(2*T+Z))

theorem large_first_curve (g : ℕ) (hg : 40≤ g) : FirstCurve g (39/20) := by
  intro T Z hT hZ hW
  apply first_scalar g hg T Z hT hZ
  push_cast at hW
  exact hW

private def mass (I : Finset ℕ) (w f : ℕ → ℚ) := ∑ i ∈ I, w i*f i

private def numOne (I : Finset ℕ) (w f : ℕ → ℚ) (g : ℕ) :=
  ∑ i ∈ I, w i*f i*(1-(i:ℚ)/g)

private def denOne (I : Finset ℕ) (w f : ℕ → ℚ) (g a : ℕ) :=
  ∑ i ∈ I, w i*f i*misses g^(a*i)

private theorem tilt_bound (I : Finset ℕ) (w f : ℕ → ℚ) (g a : ℕ) (hg : 2≤ g)
    (hw : ∀ i ∈ I, 0≤ w i) (hf : ∀ i ∈ I, 0≤ f i) (hI : ∀ i ∈ I, i≤ g)
    (hfm : MonotoneOn f (I : Set ℕ)) (hw1 : ∑ i ∈ I, w i=1)
    (t : ℚ) (ht : ∑ i ∈ I, w i*((i:ℚ)/g)=t) (hpos : 0< mass I w f) :
    ∃ T : ℚ, t≤ T ∧ T≤1 ∧ numOne I w f g=mass I w f*(1-T) ∧
      (mass I w f:ℝ)*Real.exp (logMiss g*(a:ℝ)*(T:ℝ)) ≤ (denOne I w f g a:ℝ) := by
  let M := mass I w f
  let X := fun i : ℕ => (i:ℚ)/g
  let T := (∑ i ∈ I, w i*f i*X i)/M
  have hg' : (0:ℚ)< g := by positivity
  have hX (i : ℕ) (hi : i∈I) : X i≤1 := (div_le_one hg').mpr (by exact_mod_cast hI i hi)
  have hXm : Monotone X := fun _ _ hij => div_le_div_of_nonneg_right (by exact_mod_cast hij) hg'.le
  have hsum : ∑ i ∈ I, w i*f i*X i=M*T := by dsimp [T]; field_simp [ne_of_gt hpos,M]
  have hM : 0< M := hpos
  have ht' : t≤ T := by
    have H := centered_mono_nonneg I w f X t hw hw1 ht hfm (hXm.monotoneOn _)
    simp_rw [mul_sub] at H
    rw [sum_sub_distrib,←sum_mul,hsum] at H
    change 0≤ M*T-M*t at H
    exact le_of_mul_le_mul_left (sub_nonneg.mp H) hM
  have hT : T≤1 := by
    apply le_of_mul_le_mul_left _ hM
    rw [←hsum,mul_one]
    exact sum_le_sum fun i hi => mul_le_of_le_one_right (mul_nonneg (hw i hi) (hf i hi)) (hX _ hi)
  refine ⟨T,ht',hT,?_,?_⟩
  · unfold numOne
    simp_rw [mul_sub,mul_one]
    rw [sum_sub_distrib]
    change M - (∑ i ∈ I, w i*f i*X i)=M-M*T
    rw [hsum]
  let C := logMiss g*(a:ℝ)
  have hp : 0<(misses g:ℚ) := sub_pos.mpr ((div_lt_one hg').mpr (by exact_mod_cast (show 1< g by omega)))
  have hpower (i : ℕ) : Real.exp (C*(X i:ℝ))=((misses g:ℚ):ℝ)^(a*i) := by
    have h : C*(X i:ℝ) = ((a*i:ℕ):ℝ)*Real.log ((misses g:ℚ):ℝ) := by
      dsimp [C,X,logMiss]
      push_cast
      field_simp
    rw [h,Real.exp_nat_mul,Real.exp_log (by exact_mod_cast hp)]
  have hj (i : ℕ) :
      Real.exp (C*(T:ℝ))*(1+C*((X i:ℝ)-T)) ≤ ((misses g:ℚ):ℝ)^(a*i) := by
    rw [←hpower,show C*(X i:ℝ)=C*(T:ℝ)+C*((X i:ℝ)-T) by ring,Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    linarith only [Real.add_one_le_exp (C*((X i:ℝ)-T))]
  have H (i : ℕ) (hi : i∈I) := mul_le_mul_of_nonneg_left (hj i)
      (show 0≤((w i*f i:ℚ):ℝ) by exact_mod_cast mul_nonneg (hw i hi) (hf i hi))
  have H' := sum_le_sum H
  have hcenter : ∑ i ∈ I, w i*f i*(X i-T)=0 := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib,←sum_mul,hsum]
    change M*T-M*T=0
    ring
  have hcent' : ∑ i ∈ I, ((w i*f i:ℚ):ℝ)*((X i:ℝ)-T)=0 := by exact_mod_cast hcenter
  have hmass' : ∑ i ∈ I, ((w i*f i:ℚ):ℝ)=(M:ℝ) := by exact_mod_cast (rfl : (∑ i ∈ I,w i*f i)=M)
  have hid (i : ℕ) : ((w i*f i:ℚ):ℝ)*(Real.exp (C*T)*(1+C*((X i:ℝ)-T))) =
      ((w i*f i:ℚ):ℝ)*Real.exp (C*T) + (((w i*f i:ℚ):ℝ)*((X i:ℝ)-T))*(Real.exp (C*T)*C) := by ring
  simp_rw [hid] at H'
  rw [sum_add_distrib,←sum_mul,←sum_mul,hcent',hmass',zero_mul,add_zero] at H'
  calc
    _ ≤ _ := H'
    _ = _ := by unfold denOne; push_cast; rfl


private theorem num_bounds (I : Finset ℕ) (w f : ℕ → ℚ) (g : ℕ) (hg : 0< g)
    (hw : ∀ i ∈ I, 0≤ w i) (hf : ∀ i ∈ I, 0≤ f i) (hI : ∀ i ∈ I, i≤ g) :
    0≤ numOne I w f g ∧ numOne I w f g≤ mass I w f := by
  constructor
  · exact sum_nonneg fun i hi => mul_nonneg (mul_nonneg (hw i hi) (hf i hi))
      (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast hI i hi)))
  · exact sum_le_sum fun i hi => mul_le_of_le_one_right (mul_nonneg (hw i hi) (hf i hi))
      (sub_le_self _ (by positivity))

private theorem den_nonneg (I : Finset ℕ) (w f : ℕ → ℚ) (g a : ℕ) (hg : 0< g)
    (hw : ∀ i ∈ I, 0≤ w i) (hf : ∀ i ∈ I, 0≤ f i) : 0≤ denOne I w f g a :=
  sum_nonneg fun i hi => mul_nonneg (mul_nonneg (hw i hi) (hf i hi)) (pow_nonneg (misses_nonneg _ hg) _)

private theorem pair_first_put (g : ℕ) (hg : 2≤ g) (c : ℚ) (hcurve : FirstCurve g c) (I J : Finset ℕ) (w v : ℕ → ℚ)
    (t z : ℚ) (htz : c≤2*t+z)
    (hw : ∀ i ∈ I, 0≤ w i) (hv : ∀ j ∈ J, 0≤ v j)
    (hw1 : ∑ i ∈ I, w i=1) (hv1 : ∑ j ∈ J, v j=1)
    (ht : ∑ i ∈ I, w i*((i:ℚ)/g)=t) (hz : ∑ j ∈ J, v j*((j:ℚ)/g)=z)
    (hI : ∀ i ∈ I, i≤ g) (hJ : ∀ j ∈ J, j≤ g)
    (f h : ℕ → ℚ) (hf : ∀ i ∈ I, 0≤ f i) (hh : ∀ j ∈ J, 0≤ h j)
    (hfm : MonotoneOn f (I : Set ℕ)) (hhm : MonotoneOn h (J : Set ℕ)) :
    numOne I w f g*numOne J v h g ≤ denOne I w f g 2*denOne J v h g 1 := by
  have ⟨hn,hnu⟩ := num_bounds I w f g (by omega) hw hf hI
  have ⟨hn',hnu'⟩ := num_bounds J v h g (by omega) hv hh hJ
  have hd := den_nonneg I w f g 2 (by omega) hw hf
  have hd' := den_nonneg J v h g 1 (by omega) hv hh
  by_cases hM : 0< mass I w f
  swap
  · rw [show numOne I w f g=0 by linarith,zero_mul]
    exact mul_nonneg hd hd'
  by_cases hN : 0< mass J v h
  swap
  · rw [show numOne J v h g=0 by linarith,mul_zero]
    exact mul_nonneg hd hd'
  obtain ⟨T,hT0,hT1,hTn,hTd⟩ := tilt_bound I w f g 2 hg hw hf hI hfm hw1 t ht hM
  obtain ⟨Z,hZ0,hZ1,hZn,hZd⟩ := tilt_bound J v h g 1 hg hv hh hJ hhm hv1 z hz hN
  have hW : (c:ℝ)≤2*(T:ℝ)+Z := by
    have h : (c:ℝ) ≤ ((2*T+Z:ℚ):ℝ) := Rat.cast_le.mpr (by linarith)
    push_cast at h
    exact h
  have H := hcurve T Z (by exact_mod_cast hT1) (by exact_mod_cast hZ1) hW
  have hmn : (0:ℝ)≤(mass I w f:ℝ)*(mass J v h:ℝ) := by exact_mod_cast mul_nonneg hM.le hN.le
  have hc := mul_le_mul_of_nonneg_left H hmn
  have hmd : (0:ℝ) ≤ (denOne I w f g 2:ℝ) := by exact_mod_cast hd
  have hnd : (0:ℝ) ≤ (mass J v h:ℝ)*Real.exp (logMiss g*1*(Z:ℝ)) :=
    mul_nonneg (by exact_mod_cast hN.le) (Real.exp_pos _).le
  norm_num only [Nat.cast_one,Nat.cast_ofNat] at hTd hZd
  have H' := mul_le_mul hTd hZd hnd hmd
  rw [hTn,hZn]
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  calc
    _ = ((mass I w f:ℝ)*(mass J v h:ℝ))*((1-T)*(1-Z)) := by ring
    _ ≤ _ := hc
    _ = ((mass I w f:ℝ)*Real.exp (logMiss g*2*(T:ℝ)))*
         ((mass J v h:ℝ)*Real.exp (logMiss g*1*(Z:ℝ))) := by
           rw [show logMiss g*(2*(T:ℝ)+Z)=logMiss g*2*T+logMiss g*1*Z by ring,Real.exp_add]
           ring
    _ ≤ _ := H'


/-- The first put on an independent pair with normalized means satisfying
the top-group count condition. Both one-dimensional tilted tests are allowed
to vary; the final tensor argument uses the actual increasing test f. -/
theorem first_put_of_curve (g : ℕ) (hg : 2≤ g) (c : ℚ) (hcurve : FirstCurve g c) (I J : Finset ℕ) (w v : ℕ → ℚ)
    (t z : ℚ) (htz : c≤2*t+z)
    (hw : ∀ i ∈ I, 0≤ w i) (hv : ∀ j ∈ J, 0≤ v j)
    (hw1 : ∑ i ∈ I, w i=1) (hv1 : ∑ j ∈ J, v j=1)
    (ht : ∑ i ∈ I, w i*((i:ℚ)/g)=t) (hz : ∑ j ∈ J, v j*((j:ℚ)/g)=z)
    (hI : ∀ i ∈ I, i≤ g) (hJ : ∀ j ∈ J, j≤ g)
    (f : ℕ → ℕ → ℚ) (hf : ∀ i ∈ I, ∀ j ∈ J, 0≤ f i j)
    (hfi : ∀ j ∈ J, MonotoneOn (fun i => f i j) (I : Set ℕ))
    (hfj : ∀ i ∈ I, MonotoneOn (f i) (J : Set ℕ)) :
    0 ≤ ∑ j ∈ J, v j * ∑ i ∈ I, w i * f i j * putGap g (2*i+j) 0 i j 1 := by
  let N := fun j => numOne I w (fun i => f i j) g
  let D := fun j => denOne I w (fun i => f i j) g 2
  let A := numOne J v D g
  let B := denOne J v D g 1
  let F := numOne J v N g
  have hg' : (0:ℚ)< g := by positivity
  have hp : (0:ℚ)< misses g := sub_pos.mpr ((div_lt_one hg').mpr (by exact_mod_cast (show 1< g by omega)))
  have hp' : misses g≤1 := sub_le_self _ (by unfold hit; positivity)
  have hn j hj := (num_bounds I w (fun i => f i j) g (by omega) hw (fun i hi => hf i hi j hj) hI).1
  have hd j hj := den_nonneg I w (fun i => f i j) g 2 (by omega) hw (fun i hi => hf i hi j hj)
  have hDm : MonotoneOn D (J : Set ℕ) := by
    intro j hj k hk hjk
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hfj i hi hj hk hjk) (hw _ hi)) (pow_nonneg hp.le _)
  have hrow (j : ℕ) (hj : j∈J) : N j*A≤ D j*B :=
    pair_first_put g hg c hcurve I J w v t z htz hw hv hw1 hv1 ht hz hI hJ
      (fun i => f i j) D (fun i hi => hf i hi j hj) hd (hfi j hj) hDm
  have hV (j : ℕ) (hj : j∈J) : 0≤ v j*(1-(j:ℚ)/g) :=
    mul_nonneg (hv _ hj) (sub_nonneg.mpr ((div_le_one hg').mpr (by exact_mod_cast hJ j hj)))
  have fold (q : ℕ → ℚ) (c : ℚ) : numOne J v q g*c =
      ∑ j ∈ J, (q j*c)*(v j*(1-(j:ℚ)/g)) := by
    unfold numOne
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by ring
  have hab : F*A ≤ A*B := by
    change numOne J v N g*A ≤ numOne J v D g*B
    rw [fold,fold]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hrow j hj) (hV j hj)
  have hA : 0≤ A := (num_bounds J v D g (by omega) hv hd hJ).1
  have hB : 0≤ B := den_nonneg J v D g 1 (by omega) hv hd
  have hFB : F≤ B := by
    by_cases hA' : 0< A
    · rw [mul_comm A B] at hab
      exact le_of_mul_le_mul_right hab hA'
    · have hzA : A=0 := by linarith
      have Hrow (j : ℕ) (hj : j∈J) : N j*misses g^(2*g)≤ D j := by
        change (∑ i ∈ I, w i*f i j*(1-(i:ℚ)/g))*misses g^(2*g)≤ _
        rw [sum_mul]
        apply sum_le_sum
        intro i hi
        have hm := mul_le_of_le_one_left (pow_nonneg hp.le (2*g))
          (sub_le_self 1 (show 0≤(i:ℚ)/g by positivity))
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw i hi) (hf i hi j hj))
        exact hm.trans (pow_le_pow_of_le_one hp.le hp' (by have := hI i hi; omega))
      have H : F*misses g^(2*g)≤ A := by
        change numOne J v N g*misses g^(2*g)≤ numOne J v D g
        rw [fold]
        apply sum_le_sum
        intro j hj
        have h := mul_le_mul_of_nonneg_right (Hrow j hj) (hV j hj)
        calc
          _ ≤ _ := h
          _ = _ := by ring
      rw [hzA] at H
      exact (nonpos_of_mul_nonpos_left H (pow_pos hp _)).trans hB
  have he (j : ℕ) : (∑ i ∈ I, w i*f i j*putGap g (2*i+j) 0 i j 1) =
      D j*misses g^j-N j*(1-(j:ℚ)/g) := by
    simp_rw [putGap_one,pow_add]
    dsimp [D,N,denOne,numOne]
    rw [sum_mul,sum_mul,←sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  simp_rw [he,mul_sub]
  rw [sum_sub_distrib]
  have final : (∑ j ∈ J, v j*(D j*misses g^j))-(∑ j ∈ J, v j*(N j*(1-(j:ℚ)/g)))=B-F := by
    simp [B,F,numOne,denOne,mul_assoc]
  simp only [mul_sub] at final
  rw [final]
  exact sub_nonneg.mpr hFB


/-- Every degree of the q=0 local gain under any nonnegative increasing
exterior test and independent marginals with the stated means. -/
theorem qZero_grid_of_curves (g d : ℕ) (hg : 2≤ g) (c : ℚ) (hcurve : FirstCurve g c) (hbounds : CallBounds g) (I J : Finset ℕ) (w v : ℕ → ℚ)
    (t z yn : ℚ) (htz : c≤2*t+z) (hy : 0≤ yn) (hy' : yn≤1/40) (hz : z=2-2*t-2*yn)
    (hw : ∀ i ∈ I, 0≤ w i) (hv : ∀ j ∈ J, 0≤ v j)
    (hw1 : ∑ i ∈ I, w i=1) (hv1 : ∑ j ∈ J, v j=1)
    (ht : ∑ i ∈ I, w i*((i:ℚ)/g)=t) (hzm : ∑ j ∈ J, v j*((j:ℚ)/g)=z)
    (hI : ∀ i ∈ I, i≤ g) (hJ : ∀ j ∈ J, j≤ g)
    (f : ℕ×ℕ → ℚ) (hf : ∀ i ∈ I×ˢJ, 0≤ f i) (hfm : MonotoneOn f (↑(I×ˢJ) : Set (ℕ×ℕ))) :
    0 ≤ ∑ x ∈ I×ˢJ, (w x.1*v x.2)*f x*localGap g (2*x.1+x.2) d 0 x.1 x.2 := by
  apply localGap_nonneg_of_two_puts (I×ˢJ) (fun x => w x.1*v x.2) f g (3*g)
    (by omega) Prod.fst Prod.snd (fun x => 2*x.1+x.2)
    (fun _ _ => rfl) _ _ _ hf hfm _ d
  · intro x hx
    have ⟨hi,hj⟩ := mem_product.mp hx
    have := hI _ hi
    have := hJ _ hj
    omega
  · intro x _ y _ hxy
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 hxy.1) hxy.2
  · intro x hx
    have ⟨hi,hj⟩ := mem_product.mp hx
    exact mul_nonneg (hw _ hi) (hv _ hj)
  · intro k hk F hF hFm
    let H := fun i j => F (i,j)
    have hHp (i : ℕ) (hi : i∈I) (j : ℕ) (hj : j∈J) : 0≤ H i j :=
      hF _ (mem_product.mpr ⟨hi,hj⟩)
    have hHi (j : ℕ) (hj : j∈J) : MonotoneOn (fun i => H i j) (I : Set ℕ) := by
      intro i hi i' hi' hii
      exact hFm (mem_product.mpr ⟨hi,hj⟩) (mem_product.mpr ⟨hi',hj⟩) (Prod.mk_le_mk.mpr ⟨hii,le_rfl⟩)
    have hHj (i : ℕ) (hi : i∈I) : MonotoneOn (H i) (J : Set ℕ) := by
      intro j hj j' hj' hjj
      exact hFm (mem_product.mpr ⟨hi,hj⟩) (mem_product.mpr ⟨hi,hj'⟩) (Prod.mk_le_mk.mpr ⟨le_rfl,hjj⟩)
    have test : 0 ≤ ∑ j ∈ J, v j * ∑ i ∈ I, w i * H i j * putGap g (2*i+j) 0 i j k := by
      rcases (by simpa using hk : k=1 ∨ k=2) with rfl | rfl
      · exact first_put_of_curve g hg c hcurve I J w v t z htz hw hv hw1 hv1 ht hzm hI hJ H hHp hHi hHj
      · exact second_put_of_bounds g hg hbounds I J w v t z yn hy hy' hz hw hv hw1 hv1 ht hzm hJ H hHp hHi hHj
    calc
      (0:ℚ) ≤ _ := test
      _ = _ := by
        rw [sum_product,sum_comm]
        apply sum_congr rfl
        intro j hj
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by dsimp [H]; ring

theorem large_first_put (g : ℕ) (hg : 40≤ g) (I J : Finset ℕ) (w v : ℕ → ℚ)
    (t z : ℚ) (htz : 39/20≤2*t+z)
    (hw : ∀ i ∈ I, 0≤ w i) (hv : ∀ j ∈ J, 0≤ v j)
    (hw1 : ∑ i ∈ I, w i=1) (hv1 : ∑ j ∈ J, v j=1)
    (ht : ∑ i ∈ I, w i*((i:ℚ)/g)=t) (hz : ∑ j ∈ J, v j*((j:ℚ)/g)=z)
    (hI : ∀ i ∈ I, i≤ g) (hJ : ∀ j ∈ J, j≤ g)
    (f : ℕ → ℕ → ℚ) (hf : ∀ i ∈ I, ∀ j ∈ J, 0≤ f i j)
    (hfi : ∀ j ∈ J, MonotoneOn (fun i => f i j) (I : Set ℕ))
    (hfj : ∀ i ∈ I, MonotoneOn (f i) (J : Set ℕ)) :
    0 ≤ ∑ j ∈ J, v j * ∑ i ∈ I, w i * f i j * putGap g (2*i+j) 0 i j 1 :=
  first_put_of_curve g (by omega) (39/20) (large_first_curve g hg) I J w v t z htz hw hv hw1 hv1
    ht hz hI hJ f hf hfi hfj

theorem large_qZero_grid (g d : ℕ) (hg : 40≤ g) (I J : Finset ℕ) (w v : ℕ → ℚ)
    (t z yn : ℚ) (hy : 0≤ yn) (hy' : yn≤1/40) (hz : z=2-2*t-2*yn)
    (hw : ∀ i ∈ I, 0≤ w i) (hv : ∀ j ∈ J, 0≤ v j)
    (hw1 : ∑ i ∈ I, w i=1) (hv1 : ∑ j ∈ J, v j=1)
    (ht : ∑ i ∈ I, w i*((i:ℚ)/g)=t) (hzm : ∑ j ∈ J, v j*((j:ℚ)/g)=z)
    (hI : ∀ i ∈ I, i≤ g) (hJ : ∀ j ∈ J, j≤ g)
    (f : ℕ×ℕ → ℚ) (hf : ∀ i ∈ I×ˢJ, 0≤ f i) (hfm : MonotoneOn f (↑(I×ˢJ) : Set (ℕ×ℕ))) :
    0 ≤ ∑ x ∈ I×ˢJ, (w x.1*v x.2)*f x*localGap g (2*x.1+x.2) d 0 x.1 x.2 :=
  qZero_grid_of_curves g d (by omega) (39/20) (large_first_curve g hg) (call_bounds g hg)
    I J w v t z yn (by linarith) hy hy' hz hw hv hw1 hv1 ht hzm hI hJ f hf hfm

end MO121687.TopHinge

end

section


namespace MO121687.Full
open Finset
open MO121687.TopHinge

/-- Sufficient first-put and second-put scalar estimates on the true hypergeometric grid. -/
theorem qZero_cert_of_curves (k g n s : ℕ) (hn : k+g=n) (hg : 2≤ g) (hn40 : 40≤ n)
    (c : ℚ) (hcurve : FirstCurve g c) (hbounds : CallBounds g) (hc : c≤2-2/(n:ℚ)) (hs : s< n)
    (hq : baseline n s=0) : ComponentCertificate k g 0 s (singletons n s) := by
  classical
  subst n
  let n := k+g
  let b := singletons n s
  have hn0 : 0< n := by dsimp [n]; omega
  have hbform : b=2*(n-1-s) := by
    have H := Nat.mod_add_div (baseSlots n s) n
    change (baseSlots n s)/n=0 at hq
    rw [hq, Nat.mul_zero, Nat.add_zero] at H
    exact H
  have hb : b≤ n := (Nat.mod_lt _ hn0).le
  have hs' : s≤ n := hs.le
  have hrel : (b:ℚ)/n = 2-2*((s:ℚ)/n)-2*(1/n) := by
    have H : b+2*s+2=2*n := by omega
    have H' : (b:ℚ)+2*s+2=2*n := by exact_mod_cast H
    field_simp
    linarith
  let I := layerSupport k g s
  let J := layerSupport k g b
  let w := layerProb k g s
  let v := layerProb k g b
  intro d _ T hT hUp
  change T⊆I×ˢJ at hT
  let f := fun x : ℕ×ℕ => if x∈T then (1:ℚ) else 0
  have hf : ∀ x ∈ I×ˢJ, 0≤ f x := by intro x _; dsimp [f]; split <;> norm_num
  have hfm : MonotoneOn f (↑(I×ˢJ):Set (ℕ×ℕ)) := by
    intro x hx y hy hxy
    by_cases hx' : x∈T
    · rw [show f x=1 by simp [f,hx'], show f y=1 by simp [f,hUp hx' hy hxy]]
    · simpa [f,hx'] using hf y hy
  have hI (i : ℕ) (hi : i∈I) : i≤ g := (mem_filter.mp hi).2.1
  have hJ (j : ℕ) (hj : j∈J) : j≤ g := (mem_filter.mp hj).2.1
  have hy : (1:ℚ)/n≤1/40 := by
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast (show 40≤ n by dsimp [n];omega)
  have H := qZero_grid_of_curves g d hg c hcurve hbounds I J w v ((s:ℚ)/n) ((b:ℚ)/n) (1/n)
    (by rw [hrel];
        have hc' : c≤2-2/(n:ℚ) := hc; simp only [div_eq_mul_inv] at hc' ⊢; linarith only [hc'])
    (by positivity) hy hrel
    (fun i _ => layerProb_nonneg k g s i) (fun j _ => layerProb_nonneg k g b j)
    (layerProb_mass _ _ _ hs') (layerProb_mass _ _ _ hb)
    (by simpa [I,w,n] using layerProb_mean k g s (by omega) hs')
    (by simpa [J,v,n] using layerProb_mean k g b (by omega) hb)
    hI hJ f hf hfm
  let term := fun x : ℕ×ℕ => w x.1*v x.2*localGap g (2*x.1+x.2) d 0 x.1 x.2
  have restrict :
      (∑ x ∈ I×ˢJ, w x.1*v x.2*f x*localGap g (2*x.1+x.2) d 0 x.1 x.2) =
        ∑ x ∈ T, term x := by
    rw [←sum_subset hT]
    · apply sum_congr rfl
      intro x hx
      simp [f,hx,term]
    · intro x _ hx
      simp [f,hx]
  rw [restrict] at H
  have hn1 : (n.choose s:ℚ)≠0 := by exact_mod_cast (Nat.choose_pos hs').ne'
  have hn2 : (n.choose b:ℚ)≠0 := by exact_mod_cast (Nat.choose_pos hb).ne'
  calc
    (0:ℚ) ≤ (∑ x ∈ T, term x)*((n.choose s:ℚ)*(n.choose b:ℚ)) :=
      mul_nonneg H (by positivity)
    _ = _ := by
      rw [sum_mul]
      apply sum_congr rfl
      intro x hx
      change ((layerWeight k g s x.1/(n.choose s:ℚ))*(layerWeight k g b x.2/(n.choose b:ℚ))*
          localGap g (2*x.1+x.2) d 0 x.1 x.2)*((n.choose s:ℚ)*(n.choose b:ℚ)) =
        (layerWeight k g s x.1*layerWeight k g b x.2)*localGap g (totalSlots 0 g x.1 x.2) d 0 x.1 x.2
      simp only [totalSlots, Nat.zero_mul, Nat.zero_add]
      field_simp

theorem large_qZero_cert (k g n s : ℕ) (hn : k+g=n) (hg : 40≤ g) (hs : s< n)
    (hq : baseline n s=0) : ComponentCertificate k g 0 s (singletons n s) := by
  have hn40 : 40≤ n := by omega
  have hy : (1:ℚ)/n≤1/40 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn40)
  apply qZero_cert_of_curves k g n s hn (by omega) hn40 (39/20)
    (large_first_curve g hg) (call_bounds g hg) _ hs hq
  rw [show (2:ℚ)/n=2*(1/n) by ring]
  linarith

end MO121687.Full

end

section


namespace MO121687.Full

/-- Non-dense, small-top arithmetic. A partial cut is allowed below
40; at and above 40 every top group is covered. -/
def RemainingGrid : Prop :=
  ∀ k g n s : ℕ, 5≤ n → k+g=n → (n<40 → 2≤ k) → 2≤ g → g<40 → s< n →
    baseline n s=0 → 34*(s-1)<31*(n-1) →
    ComponentCertificate k g 0 s (singletons n s)

private theorem zero_of_remaining (remaining : RemainingGrid) (k g n s : ℕ) (hn : 5≤ n)
    (hng : k+g=n) (hcut : n<40 → 2≤ k) (hg : 2≤ g) (hs : s< n) (hq : baseline n s=0) :
    ComponentCertificate k g 0 s (singletons n s) := by
  by_cases hbig : 40≤ g
  · exact large_qZero_cert k g n s hng hbig hs hq
  by_cases hdense : 31*(n-1)≤34*(s-1)
  · exact dense_zero_certificate hg (by omega) (by simpa only [hng] using hdense)
  exact remaining k g n s hn hng hcut hg (by omega) hs hq (by omega)

/-- Exact registered root after closing rectangular rounding, baseline-one,
large-top and dense-doubled cases. Remaining hypotheses are concrete
small-top upper-set weights and low-dimensional endpoint coefficients. -/
theorem root_from_remaining (four : EndpointFour)
    (ends : ∀ n, 4≤ n → n<40 → Endpoint n) (remaining : RemainingGrid) :
    OMA.R_mo_121687_R1.RootStatement := by
  refine root_from_certificates four ?_ ends ?_
  · intro n hn _ k g s hng hcut hg hs hq
    exact zero_of_remaining remaining k g n s hn hng (fun _=> hcut) hg hs hq
  · intro n hn k g s hng _ hg hs hq
    exact zero_of_remaining remaining k g n s (by omega) hng (by omega) hg hs hq

end MO121687.Full

end

section


namespace MO121687.Full
open MvPolynomial Finset

private def eTwo {R : Type*} [CommRing R] (a b c d : R) :=
  a*b+a*c+a*d+b*c+b*d+c*d

private def eThree {R : Type*} [CommRing R] (a b c d : R) :=
  a*b*c+a*b*d+a*c*d+b*c*d

private def rawFour {R : Type*} [CommRing R] (a b c d : R) :=
  2*(a*b*c*d)*eTwo a b c d +
  6*(a*b*c*d)*(a^2+b^2+c^2+d^2) +
  eTwo (a^2) (b^2) (c^2) (d^2)*eTwo a b c d +
  6*eThree (a^2) (b^2) (c^2) (d^2)

/-- Factor selected-subset contributions before expanding in the gaps. -/
private theorem mixture4_formula {σ : Type*} (a b c d : Poly σ) :
    mixture 4 [a,b,c,d] = C (1/96:ℚ)*rawFour a b c d := by
  have hsix : C (1/6:ℚ)*(6:Poly σ)=1 := by
    rw [show (6:Poly σ)=C (6:ℚ) by exact (C_eq_coe_nat 6).symm,←map_mul]
    norm_num
  have h16 : (C (1/16:ℚ):Poly σ)=C (1/96:ℚ)*6 := by
    rw [show (6:Poly σ)=C (6:ℚ) by exact (C_eq_coe_nat 6).symm,←map_mul]
    norm_num
  norm_num [mixture,profile,baseSlots,baseline,singletons,sum_range_succ,component,elem,
    Nat.choose,rawFour,eTwo,eThree]
  rw [h16]
  linear_combination (norm:=(unfold eTwo; ring)) C (1/96:ℚ)*
    ((a*b*c*d*eTwo a b c d)*2 + eTwo (a^2) (b^2) (c^2) (d^2)*eTwo a b c d)*hsix

/-- The positive homogeneous slices of the degree-six numerator. -/
private def fourNumerator {R : Type*} [CommSemiring R] (a b c d : R) : R :=
  a^4*b^2*1536 +
  a^4*b*(2048*c + 1024*d) +
  a^4*(2048*c^2 + 2048*c*d + 1536*d^2) +
  a^3*b^3*4224 +
  a^3*b^2*(8448*c + 4224*d) +
  a^3*b*(10240*c^2 + 10240*c*d + 6016*d^2) +
  a^3*(4096*c^3 + 6144*c^2*d + 5888*c*d^2 + 1920*d^3) +
  a^2*b^4*4176 +
  a^2*b^3*(11136*c + 5568*d) +
  a^2*b^2*(16896*c^2 + 16896*c*d + 8544*d^2) +
  a^2*b*(12288*c^3 + 18432*c^2*d + 15744*c*d^2 + 4800*d^3) +
  a^2*(3072*c^4 + 6144*c^3*d + 6912*c^2*d^2 + 3840*c*d^3 + 720*d^4) +
  a*b^5*1752 +
  a*b^4*(5840*c + 2920*d) +
  a*b^3*(10944*c^2 + 10944*c*d + 5104*d^2) +
  a*b^2*(11392*c^3 + 17088*c^2*d + 13536*c*d^2 + 3920*d^3) +
  a*b*(5632*c^4 + 11264*c^3*d + 11712*c^2*d^2 + 6080*c*d^3 + 1080*d^4) +
  a*(1024*c^5 + 2560*c^4*d + 3200*c^3*d^2 + 2240*c^2*d^3 + 720*c*d^4 + 72*d^5) +
  b^6*267 +
  b^5*(1068*c + 534*d) +
  b^4*(2420*c^2 + 2420*c*d + 1085*d^2) +
  b^3*(3232*c^3 + 4848*c^2*d + 3832*c*d^2 + 1108*d^3) +
  b^2*(2256*c^4 + 4512*c^3*d + 4728*c^2*d^2 + 2472*c*d^3 + 405*d^4) +
  b*(704*c^5 + 1760*c^4*d + 2272*c^3*d^2 + 1648*c^2*d^3 + 540*c*d^4 + 54*d^5) +
  (64*c^6 + 192*c^5*d + 336*c^4*d^2 + 352*c^3*d^3 + 180*c^2*d^4 + 36*c*d^5 + 3*d^6)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem fourNumerator_eq {R : Type*} [CommRing R] (a b c d : R) :
    3*(a+(a+b)+(a+b+c)+(a+b+c+d))^6-128*rawFour a (a+b) (a+b+c) (a+b+c+d) =
      fourNumerator a b c d := by
  unfold rawFour eTwo eThree fourNumerator
  ring

private theorem fourNumerator_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (a b c d : R) :
    φ (fourNumerator a b c d) = fourNumerator (φ a) (φ b) (φ c) (φ d) := by
  simp only [fourNumerator,map_add,map_mul,map_pow,map_ofNat]

private noncomputable def positiveSubsemiring (σ : Type*) : Subsemiring (Poly σ) where
  carrier := {p | Positive p}
  zero_mem' := Positive.zero
  one_mem' := Positive.one
  add_mem' := fun h k => h.add k
  mul_mem' := fun h k => h.mul k

private theorem fourNumerator_positive {σ : Type*} {a b c d : Poly σ}
    (ha : Positive a) (hb : Positive b) (hc : Positive c) (hd : Positive d) :
    Positive (fourNumerator a b c d) := by
  let a' : positiveSubsemiring σ := ⟨a,ha⟩
  let b' : positiveSubsemiring σ := ⟨b,hb⟩
  let c' : positiveSubsemiring σ := ⟨c,hc⟩
  let d' : positiveSubsemiring σ := ⟨d,hd⟩
  have h := (fourNumerator a' b' c' d').property
  change Positive ((positiveSubsemiring σ).subtype (fourNumerator a' b' c' d')) at h
  rw [fourNumerator_map] at h
  exact h

/-- All 84 coefficients of the full rounded four-input endpoint. -/
theorem four_endpoint : EndpointFour := by
  unfold EndpointFour fourList
  rw [below_iff]
  let a : Poly (Fin 4) := X 0
  let b : Poly (Fin 4) := X 1
  let c : Poly (Fin 4) := X 2
  let d : Poly (Fin 4) := X 3
  change Positive ((C (1/4:ℚ)*[a,a+b,a+b+c,a+b+c+d].sum)^6-
       mixture 4 [a,a+b,a+b+c,a+b+c+d])
  rw [mixture4_formula]
  simp only [List.sum_cons,List.sum_nil,add_zero,mul_pow,←map_pow]
  have h3 : (C ((1/4:ℚ)^6):Poly (Fin 4))=C (1/12288:ℚ)*3 := by
    rw [show (3:Poly (Fin 4))=C (3:ℚ) by exact (C_eq_coe_nat 3).symm,←map_mul]
    norm_num
  have h128 : (C (1/96:ℚ):Poly (Fin 4))=C (1/12288:ℚ)*128 := by
    rw [show (128:Poly (Fin 4))=C (128:ℚ) by exact (C_eq_coe_nat 128).symm,←map_mul]
    norm_num
  rw [h3,h128]
  convert (Positive.const (σ:=Fin 4) (show 0≤(1/12288:ℚ) by norm_num)).mul
      (fourNumerator_positive (a:=a) (b:=b) (c:=c) (d:=d)
        (Positive.var _) (Positive.var _) (Positive.var _) (Positive.var _)) using 1
  rw [←fourNumerator_eq]
  ring

end MO121687.Full

end

section


namespace MO121687.TopHinge

private theorem moderate_log_bounds (g : ℕ) (hg : 15≤ g) :
    -(15:ℝ)/14 ≤ logMiss g ∧ logMiss g≤-1 := by
  have HG : (15:ℝ)≤ g := by exact_mod_cast hg
  have hg' : (0:ℝ)< g := by linarith
  have hgm : (0:ℝ)< g-1 := by linarith
  have hp : (((misses g:ℚ):ℝ))=((g:ℝ)-1)/g := by
    unfold misses hit
    push_cast
    field_simp
  have hp0 : (0:ℝ)<(misses g:ℚ) := by rw [hp]; positivity
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp0)
  have hu := Real.log_le_sub_one_of_pos hp0
  rw [Real.log_inv] at hl
  unfold logMiss
  constructor
  · have H := mul_le_mul_of_nonneg_left hl hg'.le
    have hr : (g:ℝ)*((((misses g:ℚ):ℝ))⁻¹-1) ≤ (15:ℝ)/14 := by
      rw [hp]
      field_simp
      linarith
    linarith only [H,hr]
  · have H := mul_le_mul_of_nonneg_left hu hg'.le
    have hr : (g:ℝ)*(((misses g:ℚ):ℝ)-1) = -1 := by rw [hp]; field_simp; ring
    linarith only [H,hr]

/-- The global mean and merge size enter the first-put argument only through
this rational binomial probability inequality. -/
theorem moderate_first_curve (g n : ℕ) (hg : 15≤ g) (hn : 40≤ n)
    (hP : (1+2/(n:ℚ))/8 ≤ (misses g)^(2*g)) : FirstCurve g (2-2/(n:ℚ)) := by
  let a := logMiss g
  let c : ℝ := 2-2/(n:ℝ)
  let P : ℝ := ((misses g:ℚ):ℝ)^(2*g)
  obtain ⟨ha,ha'⟩ := moderate_log_bounds g hg
  have HN : (40:ℝ)≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ)< n := by linarith
  have hsmall : (2:ℝ)/n≤1/20 := by apply (div_le_iff₀ hn').mpr; linarith
  have hc1 : (39:ℝ)/20≤ c := by dsimp [c]; linarith
  have hc2 : c≤2 := by dsimp [c]; exact sub_le_self _ (by positivity)
  have hp : (0:ℚ)< misses g := by
    unfold misses hit
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by exact_mod_cast (show 1< g by omega)))
  have hp' : 0< P := pow_pos (by exact_mod_cast hp) _
  have heq : Real.exp (2*a)=P := by
    have hh : 2*a=((2*g:ℕ):ℝ)*Real.log ((misses g:ℚ):ℝ) := by dsimp [a,logMiss]; push_cast; ring
    rw [hh,Real.exp_nat_mul,Real.exp_log (by exact_mod_cast hp)]
  have hc : (3-c)^2/8 ≤ Real.exp (a*c) := by
    have hpR : (1+2/(n:ℝ))/8 ≤ P := by
      have h := (Rat.cast_le (K:=ℝ)).mpr hP
      push_cast at h
      exact h
    have hb : 1+2/(n:ℝ) ≤ Real.exp (-(2/(n:ℝ))*a) := by
      have hh := mul_le_mul_of_nonneg_left ha' (show 0≤(2:ℝ)/n by positivity)
      linarith only [Real.add_one_le_exp (-(2/(n:ℝ))*a),hh]
    calc
      _ = ((1+2/(n:ℝ))/8)*(1+2/(n:ℝ)) := by dsimp [c]; ring
      _ ≤ P*Real.exp (-(2/(n:ℝ))*a) :=
        mul_le_mul hpR hb (by positivity) hp'.le
      _ = _ := by rw [←heq,←Real.exp_add]; congr 1; dsimp [c]; ring
  intro T Z hT hZ hW
  let W := 2*T+Z
  have hW0 : c≤ W := by push_cast at hW; exact hW
  have hW1 : W≤3 := by dsimp [W]; linarith
  have hc3 : 0<3-c := by linarith
  have hhalf : (3-W)/(3-c) ≤ Real.exp (a*(W-c)/2) := by
    have hinv : (3:ℝ)/4 ≤ 1/(3-c) := (le_div_iff₀ hc3).mpr (by linarith)
    have hsum : 0≤1/(3-c)+a/2 := by dsimp [a]; linarith only [hinv,ha]
    have hh := mul_nonneg (sub_nonneg.mpr hW0) hsum
    calc
      _ = 1-(W-c)*(1/(3-c)) := by field_simp; ring
      _ ≤ _ := by linarith only [hh,Real.add_one_le_exp (a*(W-c)/2)]
  have hs : ((3-W)/(3-c))^2 ≤ Real.exp (a*(W-c)) := by
    have hh := pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hW1) hc3.le) hhalf 2
    rw [←Real.exp_nat_mul] at hh
    calc
      _ ≤ _ := hh
      _ = _ := by congr 1; push_cast; ring
  calc
    _ ≤ (3-W)^2/8 := by dsimp [W]; nlinarith only [sq_nonneg (2*(1-T)-(1-Z))]
    _ = ((3-c)^2/8)*(((3-W)/(3-c))^2) := by field_simp
    _ ≤ Real.exp (a*c)*Real.exp (a*(W-c)) :=
      mul_le_mul hc hs (sq_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [←Real.exp_add]; congr 1; ring

def moderate_call_bounds (g : ℕ) (hg : 15≤ g) : CallBounds g := by
  by_cases h : 40≤ g
  · exact call_bounds g h
  have h39 : g≤39 := by omega
  interval_cases g <;> norm_num [CallBounds,callA,callB,misses,hit]

end MO121687.TopHinge

namespace MO121687.Full
open MO121687.TopHinge

/-- Analytic component certificate applicable even in finite-dimensional
ranges when the displayed rational comparison holds. -/
theorem moderate_qZero_cert (k g n s : ℕ) (hn : k+g=n) (hg : 15≤ g) (hn40 : 40≤ n)
    (hP : (1+2/(n:ℚ))/8 ≤ (misses g)^(2*g))
    (hs : s< n) (hq : baseline n s=0) : ComponentCertificate k g 0 s (singletons n s) :=
  qZero_cert_of_curves k g n s hn (by omega) hn40 (2-2/(n:ℚ))
    (moderate_first_curve g n hg hn40 hP) (moderate_call_bounds g hg) le_rfl hs hq

theorem moderate_qZero_nat (k g n s : ℕ) (hn : k+g=n) (hg : 15≤ g) (hn40 : 40≤ n)
    (hP : (n+2)*g^(2*g)≤8*n*(g-1)^(2*g))
    (hs : s< n) (hq : baseline n s=0) : ComponentCertificate k g 0 s (singletons n s) := by
  apply moderate_qZero_cert k g n s hn hg hn40 _ hs hq
  have h : ((n:ℚ)+2)*(g:ℚ)^(2*g) ≤ 8*n*((g:ℚ)-1)^(2*g) := by
    have h' := (Nat.cast_le (α:=ℚ)).mpr hP
    push_cast [Nat.cast_sub (show 1≤ g by omega)] at h'
    exact h'
  have hm : misses g=((g:ℚ)-1)/g := by unfold misses hit; field_simp
  rw [hm,div_pow]
  field_simp
  linarith only [h]

theorem infinite_moderate_qZero (k g n s : ℕ) (hn : k+g=n) (hg : 15≤ g) (hn229 : 229≤ n)
    (hs : s< n) (hq : baseline n s=0) : ComponentCertificate k g 0 s (singletons n s) := by
  apply moderate_qZero_cert k g n s hn hg (by omega) _ hs hq
  have hlow (j : ℕ) : 15≤ j → (misses 15)^15≤(misses j)^j := by
    intro hj
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j h ih => exact ih.trans (misses_self_pow_step j (by omega))
  have hP := pow_le_pow_left₀ (pow_nonneg (misses_nonneg 15 (by decide)) 15) (hlow g hg) 2
  have hN : (229:ℚ)≤ n := by exact_mod_cast hn229
  have hy : (2:ℚ)/n≤2/229 := by apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN
  rw [Nat.mul_comm,pow_mul]
  apply le_trans _ hP
  have hh : ((1:ℚ)+2/229)/8≤((misses 15)^15)^2 := by norm_num [misses,hit]
  linarith

end MO121687.Full

end

section


namespace MO121687.Full

theorem endpoint_three_four : Endpoint 4 := by
  let f (i : Fin 4) : Poly (Fin 3) := if i=0 then MvPolynomial.X 0 else
    if i=1 then MvPolynomial.X 1 else if i=2 then MvPolynomial.X 2 else 0
  have hf (i : Fin 4) : Positive (f i) := by
    dsimp [f]
    split
    · exact Positive.var _
    · split
      · exact Positive.var _
      · split
        · exact Positive.var _
        · exact Positive.zero
  have H := four_endpoint.subst f hf
  have he : fourList.map (MvPolynomial.aeval f)=shape3 4 (MvPolynomial.X (0:Fin 3))
      (MvPolynomial.X (1:Fin 3)) (MvPolynomial.X (2:Fin 3)) := by
    simp [fourList,shape3,f,List.replicate_succ,
      show (1:Fin 4)≠0 by decide,show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide,
      show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide]
  rw [mixture_subst,he,map_pow,map_mul,MvPolynomial.aeval_C,map_list_sum,he] at H
  exact H

/-- The finite arithmetic on top groups below 40, after the dense and
moderate ranges have been closed. -/
def FiniteMiddleGrids : Prop :=
  ∀ e g n s : ℕ, 5≤ n → n≤228 → e+g=n → (n<40 → 2≤ e) →
    2≤ g → g<40 → s< n → baseline n s=0 → 34*(s-1)<31*(n-1) →
    (15≤ g → 40≤ n → 8*n*(g-1)^(2*g)<(n+2)*g^(2*g)) →
    ComponentCertificate e g 0 s (singletons n s)

/-- The remaining uniform reference-grid range, namely the thirteen smallest
top sizes at n≥229. -/
def InfiniteSmallGrids : Prop :=
  ∀ n s g : ℕ, 229≤ n → s≤ n-1 → n≤2*s+1 → 34*(s-1)<31*(n-1) → 2≤ g → g<15 →
    ComponentCertificate (n-g) g 0 s (2*n-2-2*s)

def ThreeEndpoints : Prop := ∀ n, 5≤ n → n<40 → Endpoint n

/-- A connected three-premise reduction to the exact registered root.
The endpoint proof in dimension four is already unconditional. -/
theorem root_three_obligations (ends : ThreeEndpoints) (finite : FiniteMiddleGrids)
    (inf : InfiniteSmallGrids) : OMA.R_mo_121687_R1.RootStatement := by
  apply root_from_remaining four_endpoint
  · intro n hn hn'
    by_cases h : n=4
    · subst n; exact endpoint_three_four
    · exact ends n (by omega) hn'
  · intro e g n s hn he hcut hg hg' hs hq hd
    by_cases hfinite : n≤228
    · by_cases hmod : 15≤ g ∧ 40≤ n ∧ (n+2)*g^(2*g)≤8*n*(g-1)^(2*g)
      · exact moderate_qZero_nat e g n s he hmod.1 hmod.2.1 hmod.2.2 hs hq
      · exact finite e g n s hn hfinite he hcut hg hg' hs hq hd (by omega)
    · by_cases hmod : 15≤ g
      · exact infinite_moderate_qZero e g n s he hmod (by omega) hs hq
      · have hbase : n*baseline n s+singletons n s=baseSlots n s := Nat.div_add_mod _ _
        rw [hq,mul_zero,zero_add] at hbase
        dsimp [baseSlots] at hbase
        have hbound : singletons n s< n := Nat.mod_lt _ (by omega)
        rw [show e=n-g by omega,show singletons n s=2*n-2-2*s by omega]
        exact inf n s g (by omega) (by omega) (by omega) hd hg (by omega)

end MO121687.Full

end

section


/-! Integer certificates for signed upper-set mass on finite rectangular grids. -/

namespace MO121687.GridDP

open MO121687.TopOrder
open scoped BigOperators

abbrev Grid := ℕ → ℕ → ℤ

/-- Weight of a row suffix, including the empty suffix when the cutoff is the width. -/
def suffix (b : ℕ) (w : Grid) (i c : ℕ) : ℤ :=
  ∑ j ∈ Finset.range b, if c ≤ j then w i j else 0

/-- Local Bellman inequalities. A candidate potential can be computed or supplied. -/
def Valid (a b : ℕ) (w p : Grid) : Prop :=
  (∀ j ∈ Finset.range (b+1), p 0 j ≤ 0) ∧
  (∀ i ∈ Finset.range a, ∀ j ∈ Finset.range b, p (i+1) j ≤ p (i+1) (j+1)) ∧
  (∀ i ∈ Finset.range a, ∀ j ∈ Finset.range (b+1),
    p (i+1) j ≤ p i j + suffix b w i j) ∧
  0 ≤ p a 0

instance (a b : ℕ) (w p : Grid) : Decidable (Valid a b w p) := by
  unfold Valid
  infer_instance

/-- A verified potential dominates the contribution of every nonincreasing
sequence of row cutoffs. -/
theorem path_nonneg {a b : ℕ} {w p : Grid} (hp : Valid a b w p) {c : ℕ → ℕ}
    (hb : ∀ i < a, c i ≤ b) (hc : ∀ k i, k < i → i < a → c i ≤ c k) :
    0 ≤ ∑ i ∈ Finset.range a, suffix b w i (c i) := by
  obtain ⟨h0,hm,hs,hfin⟩ := hp
  have aux : ∀ n ≤ a, ∀ j ≤ b, (∀ k < n, j ≤ c k) →
      p n j ≤ ∑ k ∈ Finset.range n, suffix b w k (c k) := by
    intro n
    induction n with
    | zero =>
      intro hn j hj _
      simpa using h0 j (Finset.mem_range.mpr (by omega))
    | succ n ih =>
      intro hn j hj hprev
      have hna : n < a := by omega
      have hcb := hb n hna
      have hjc := hprev n (by omega)
      have inc : ∀ v, j ≤ v → v ≤ b → p (n+1) j ≤ p (n+1) v := by
        intro v hjv
        induction v, hjv using Nat.le_induction with
        | base => intro _; exact le_rfl
        | succ v hjv ih =>
          intro hv
          exact (ih (by omega)).trans (hm n (Finset.mem_range.mpr hna) v
            (Finset.mem_range.mpr (by omega)))
      have hinc := inc (c n) hjc hcb
      rw [Finset.sum_range_succ]
      refine hinc.trans ((hs n (Finset.mem_range.mpr hna) (c n)
        (Finset.mem_range.mpr (by omega))).trans ?_)
      exact add_le_add (ih hna.le (c n) hcb (fun k hk => hc k n hk hna)) le_rfl
  exact hfin.trans (aux a le_rfl 0 (Nat.zero_le _) (fun k _ => Nat.zero_le _))

/-- Every upper subset has a suffix cutoff in every row; these cutoffs decrease
with the first coordinate. This connects the executable verifier to UpperMass. -/
theorem upperMass_of_valid {a b : ℕ} {w p : Grid} (hp : Valid a b w p) :
    UpperMass (Finset.range a ×ˢ Finset.range b) (fun z => w z.1 z.2) := by
  classical
  intro t hts ht
  let c : ℕ → ℕ := fun i => Nat.find (show ∃ j, j = b ∨ (i,j) ∈ t from ⟨b, Or.inl rfl⟩)
  have spec (i) : c i = b ∨ (i,c i) ∈ t := Nat.find_spec (p := fun j => j = b ∨ (i,j) ∈ t) _
  have lecut (i j) (h : j = b ∨ (i,j) ∈ t) : c i ≤ j := Nat.find_min' _ h
  have hcb (i) : c i ≤ b := lecut i b (Or.inl rfl)
  have hanti (k i : ℕ) (_hki : k < i) (hia : i < a) : c i ≤ c k := by
    rcases spec k with he | hmem
    · rw [he]; exact hcb _
    · apply lecut i (c k) (Or.inr ?_)
      exact ht hmem (Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hia, (Finset.mem_product.mp (hts hmem)).2⟩) ⟨_hki.le, le_rfl⟩
  have hiff {i j : ℕ} (hi : i < a) (hj : j < b) : (i,j) ∈ t ↔ c i ≤ j := by
    refine ⟨fun h => lecut i j (Or.inr h), ?_⟩
    intro hle
    rcases spec i with he | hmem
    · omega
    · exact ht hmem (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi,
        Finset.mem_range.mpr hj⟩) ⟨le_rfl,hle⟩
  have heq : (Finset.range a ×ˢ Finset.range b).filter (· ∈ t) = t := by
    ext z
    exact Finset.mem_filter.trans (and_iff_right_of_imp (@hts z))
  rw [← heq, Finset.sum_filter, Finset.sum_product]
  have hsum := path_nonneg hp (c := c) (fun i _ => hcb i) hanti
  refine hsum.trans_eq (Finset.sum_congr rfl ?_)
  intro i hi
  refine Finset.sum_congr rfl ?_
  intro j hj
  simp only [hiff (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)]

/-- Compute the next row of lower bounds by one backwards scan, carrying both
the previous suffix cost and the best available cutoff. -/
def nextBounds (b : ℕ) (w : ℕ → ℤ) (prev : Array ℤ) : Array ℤ := Id.run do
  let mut suf : ℤ := 0
  let mut best : ℤ := prev[b]?.getD 0
  let mut rev : Array ℤ := #[best]
  for k in [:b] do
    let j := b - 1 - k
    suf := suf + w j
    best := min best (prev[j]?.getD 0 + suf)
    rev := rev.push best
  return rev.reverse

/-- The dynamic program, kept independent of the certificate soundness proof. -/
def bounds (a b : ℕ) (w : Grid) : Array (Array ℤ) := Id.run do
  let mut prev : Array ℤ := Array.replicate (b+1) 0
  let mut table := #[prev]
  for i in [:a] do
    prev := nextBounds b (w i) prev
    table := table.push prev
  return table

def entry (table : Array (Array ℤ)) (i j : ℕ) : ℤ := ((table[i]?.getD #[])[j]?).getD 0

/-- Audited computation validates every Bellman inequality for the generated
potential. Even a different or inefficient potential generator would be sound. -/
def check (a b : ℕ) (w : Grid) : Bool := decide (Valid a b w (entry (bounds a b w)))

theorem upperMass_of_check {a b : ℕ} {w : Grid} (h : check a b w = true) :
    UpperMass (Finset.range a ×ˢ Finset.range b) (fun z => w z.1 z.2) :=
  upperMass_of_valid (of_decide_eq_true h)

/-- An integer grid accepted by the verifier yields a rational signed-mass theorem. -/
theorem upperMass_rat_of_check {a b : ℕ} {w : Grid} (h : check a b w = true) :
    UpperMass (Finset.range a ×ˢ Finset.range b) (fun z => (w z.1 z.2 : ℚ)) := by
  intro t hts ht
  have hZ : 0 ≤ ∑ z ∈ t, w z.1 z.2 := upperMass_of_check h t hts ht
  change 0 ≤ ∑ z ∈ t, (w z.1 z.2 : ℚ)
  exact_mod_cast hZ

end MO121687.GridDP

end

section


/-! Directly verified row scan for fast computation of an upper-set minimum. -/

namespace MO121687.GridDP.Fast

open MO121687.TopOrder
open Finset

def read (a : Array ℤ) (j : ℕ) := a[j]?.getD 0

structure State where
  cost : ℤ
  values : Array ℤ

/-- Column k in the state uses the reversed column index b-k. -/
def scan (b : ℕ) (w : ℕ → ℤ) (prev : Array ℤ) : ℕ → State
  | 0 => ⟨0,#[read prev 0]⟩
  | k+1 =>
    let st := scan b w prev k
    let cost := st.cost + w (b-1-k)
    ⟨cost,st.values.push (min (read st.values k) (read prev (k+1)+cost))⟩

theorem scan_size (b : ℕ) (w : ℕ → ℤ) (p : Array ℤ) (k : ℕ) :
    (scan b w p k).values.size = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [scan,ih]

theorem scan_stable (b : ℕ) (w : ℕ → ℤ) (p : Array ℤ) {i k : ℕ} (h : i ≤ k) :
    read (scan b w p k).values i = read (scan b w p i).values i := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k hik ih =>
    simp only [scan,read,Array.getElem?_push,scan_size,show i ≠ k+1 by omega,ite_false]
    exact ih

theorem scan_last (b : ℕ) (w : ℕ → ℤ) (p : Array ℤ) (k : ℕ) :
    read (scan b w p (k+1)).values (k+1) =
      min (read (scan b w p k).values k)
        (read p (k+1)+(scan b w p (k+1)).cost) := by
  simp only [scan,read,Array.getElem?_push,scan_size,ite_true,Option.getD_some]

theorem suffix_end (b : ℕ) (w : Grid) (i : ℕ) : suffix b w i b = 0 := by
  unfold suffix
  apply sum_eq_zero
  intro j hj
  simp [Nat.not_le.mpr (mem_range.mp hj)]

theorem suffix_adj (b : ℕ) (w : Grid) (i j : ℕ) (hj : j < b) :
    suffix b w i j = suffix b w i (j+1)+w i j := by
  unfold suffix
  have hone : (∑ k ∈ range b, if j=k then w i k else 0) = w i j := by simp [hj]
  rw [← hone, ← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  by_cases he : j=k
  · subst k; simp
  · by_cases h : j ≤ k
    · have h' : j+1 ≤ k := by omega
      simp [h,h',he]
    · have h' : ¬j+1 ≤ k := by omega
      simp [h,h',he]

theorem scan_cost (b : ℕ) (w : Grid) (p : Array ℤ) (i : ℕ) {k : ℕ} (hk : k ≤ b) :
    (scan b (w i) p k).cost = suffix b w i (b-k) := by
  induction k with
  | zero => simp [scan,suffix_end]
  | succ k ih =>
    change (scan b (w i) p k).cost + w i (b-1-k) = _
    rw [ih (by omega), suffix_adj b w i (b-(k+1)) (by omega)]
    rw [show b-(k+1)+1=b-k by omega,show b-1-k=b-(k+1) by omega]

def rows (b : ℕ) (w : Grid) : ℕ → Array ℤ
  | 0 => Array.replicate (b+1) 0
  | i+1 => (scan b (w i) (rows b w i) b).values

/-- Only the final lower bound needs to be tested. -/
def check (a b : ℕ) (w : Grid) : Bool := decide (0 ≤ read (rows b w a) b)

theorem valid_of_check {a b : ℕ} {w : Grid} (h : check a b w = true) :
    Valid a b w (fun i j => read (rows b w i) (b-j)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    simp [rows,read,show b-j < b+1 by omega]
  · intro i _ j hj
    have hj' := mem_range.mp hj
    let k := b-(j+1)
    have he : b-j = k+1 := by dsimp [k]; omega
    change read (scan b (w i) (rows b w i) b).values (b-j) ≤
      read (scan b (w i) (rows b w i) b).values (b-(j+1))
    rw [he,scan_stable _ _ _ (show k+1 ≤ b by omega),scan_last,
      scan_stable _ _ _ (show b-(j+1) ≤ b by omega)]
    exact min_le_left _ _
  · intro i _ j hj
    have hle : j ≤ b := mem_range_succ_iff.mp hj
    change read (scan b (w i) (rows b w i) b).values (b-j) ≤
      read (rows b w i) (b-j) + suffix b w i j
    rw [scan_stable _ _ _ (Nat.sub_le _ _)]
    rcases hj' : b-j with _ | k
    · have je : j = b := by omega
      simp [scan,read,je,suffix_end]
    · rw [scan_last,scan_cost _ _ _ _ (by omega)]
      rw [show b-(k+1)=j by omega]
      exact min_le_right _ _
  · simpa [Nat.sub_zero] using (of_decide_eq_true h : 0 ≤ read (rows b w a) b)

theorem upperMass_rat_of_check {a b : ℕ} {w : Grid} (h : check a b w = true) :
    UpperMass (range a ×ˢ range b) (fun z => (w z.1 z.2 : ℚ)) := by
  intro t hts ht
  have hh : 0 ≤ ∑ z ∈ t, w z.1 z.2 := upperMass_of_valid (valid_of_check h) t hts ht
  change 0 ≤ ∑ z ∈ t, (w z.1 z.2 : ℚ)
  exact_mod_cast hh

end MO121687.GridDP.Fast

end

section


/-! Executable integer checks for the direct gaps in the two-subset top group. -/

namespace MO121687.TopBox

open MO121687.TopOrder MO121687.GridDP
open scoped BigOperators

/-- The factorial implementation avoids expanding Pascal recursion in the kernel. -/
def binom (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial*(n-k).factorial) else 0

theorem binom_eq_choose (n k : ℕ) : binom n k = n.choose k := by
  by_cases hk : k ≤ n
  · simp [binom, hk, Nat.choose_eq_factorial_div_factorial hk]
  · simp [binom, hk, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]

/-- Denominator-cleared degree-d gain for one top-group count pair.
For d ≥ 2 the natural subtraction at L < 3 agrees with the zero convention. -/
def gap (g d u v : ℕ) : ℤ :=
  let L := 2*u+v
  (((g-1)^d*g^2*binom L d : ℕ) : ℤ) -
    ((g^d*((g-u)*(g-v)*binom L d + u*(g-v)*binom (L-2) d +
      (g-u)*v*binom (L-1) d + u*v*binom (L-3) d) : ℕ) : ℤ)

def weight (a : Array ℕ) (i : ℕ) : ℕ := a[i]?.getD 0

def signedGap (g d : ℕ) (us vs : Array ℕ) (i j : ℕ) : ℤ :=
  (weight us i : ℤ) * weight vs j * gap g d i j

/-- Test a single signed grid, using pointwise positivity when available. -/
def certGrid (a b : ℕ) (w : Grid) : Bool :=
  decide (∀ i ∈ Finset.range a, ∀ j ∈ Finset.range b, 0 ≤ w i j) || check a b w

theorem upperMass_of_certGrid {a b : ℕ} {w : Grid} (h : certGrid a b w = true) :
    UpperMass (Finset.range a ×ˢ Finset.range b) (fun z => (w z.1 z.2 : ℚ)) := by
  rcases Bool.or_eq_true_iff.mp h with hw | hc
  · have hpos : ∀ i ∈ Finset.range a, ∀ j ∈ Finset.range b, 0 ≤ w i j := of_decide_eq_true hw
    intro t hts _
    apply Finset.sum_nonneg
    intro z hz
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp (hts hz)
    exact_mod_cast hpos z.1 hi z.2 hj
  · exact upperMass_rat_of_check hc

/-- One reference pair, checked simultaneously in every active gap degree. -/
def checkRef (g : ℕ) (us vs : Array ℕ) : Bool :=
  (List.range (3*g-1)).all (fun k =>
    certGrid (g+1) (g+1) (signedGap g (k+2) us vs))

theorem upperMass_of_checkRef {g d : ℕ} {us vs : Array ℕ} (hd : 2 ≤ d) (hdeg : d ≤ 3*g)
    (h : checkRef g us vs = true) :
    UpperMass (Finset.range (g+1) ×ˢ Finset.range (g+1))
      (fun z => (signedGap g d us vs z.1 z.2 : ℚ)) := by
  have hk : d-2 ∈ List.range (3*g-1) := List.mem_range.mpr (by omega)
  have hs := List.all_eq_true.mp h (d-2) hk
  rw [Nat.sub_add_cancel hd] at hs
  exact upperMass_of_certGrid hs

/-- Full likelihood transport from a checked integer reference. -/
theorem upperMass_of_reference {g d : ℕ} {us vs : Array ℕ} {U V : ℕ → ℚ}
    (hd : 2 ≤ d) (hdeg : d ≤ 3*g) (h : checkRef g us vs = true)
    (hu : ∀ i ∈ Finset.range (g+1), 0 < (weight us i : ℚ))
    (hv : ∀ j ∈ Finset.range (g+1), 0 < (weight vs j : ℚ))
    (hU : ∀ i ∈ Finset.range (g+1), 0 ≤ U i)
    (hV : ∀ j ∈ Finset.range (g+1), 0 ≤ V j)
    (hxu : MonotoneOn (fun i => U i / (weight us i : ℚ)) (↑(Finset.range (g+1)) : Set ℕ))
    (hxv : MonotoneOn (fun j => V j / (weight vs j : ℚ)) (↑(Finset.range (g+1)) : Set ℕ)) :
    UpperMass (Finset.range (g+1) ×ˢ Finset.range (g+1))
      (fun z => U z.1 * V z.2 * (gap g d z.1 z.2 : ℚ)) := by
  apply upperMass_product_reweight hu hv hU hV hxu hxv
  simpa only [signedGap, Int.cast_mul, Int.cast_natCast] using upperMass_of_checkRef hd hdeg h

/-- The N = 229 universal g = 2 reference marginals, with all five gap degrees checked. -/
def checkRef_two : checkRef 2 #[13225,26220,12882] #[3505683,1405300,137150] = true := by
  decide +kernel

end MO121687.TopBox

end

section


/-! Likelihood comparison of finite hypergeometric marginals with reference weights. -/

namespace MO121687.TopBox
open MO121687.TopOrder
open scoped BigOperators

/-- Unnormalized mass for g draws without replacement, with s of n successes. -/
def hyp (n s g i : ℕ) : ℕ := s.choose i * (n-s).choose (g-i)

/-- The adjacent hypergeometric recurrence, restricted to the positive lower
support, has no truncated-subtraction boundary term. -/
theorem hyp_succ {n s g i : ℕ} (hi : i < g) (hsupp : g-i ≤ n-s) :
    hyp n s g (i+1) * ((i+1)*(n-s-(g-i)+1)) =
      hyp n s g i * ((s-i)*(g-i)) := by
  have hc : (n-s).choose (g-(i+1)) * (n-s-(g-i)+1) =
      (n-s).choose (g-i) * (g-i) := by
    have ht := (Nat.choose_succ_right_eq (n-s) (g-(i+1))).symm
    rwa [show g-(i+1)+1 = g-i by omega,
      show n-s-(g-(i+1)) = n-s-(g-i)+1 by omega] at ht
  unfold hyp
  calc
    _ = (s.choose (i+1) * (i+1)) * ((n-s).choose (g-(i+1)) * (n-s-(g-i)+1)) := by ring
    _ = _ := by rw [Nat.choose_succ_right_eq, hc]; ring

/-- Adjacent reference cross-products imply monotonicity even when the
hypergeometric weights vanish on an initial part of the reference support. -/
theorem monotone_hyp_ratio {n s g : ℕ} {r : ℕ → ℕ}
    (hr : ∀ i ≤ g, 0 < r i)
    (hc : ∀ i < g, g-i ≤ n-s →
      r (i+1) * ((i+1)*(n-s-(g-i)+1)) ≤ r i * ((s-i)*(g-i))) :
    MonotoneOn (fun i => (hyp n s g i : ℚ) / (r i : ℚ)) (↑(Finset.range (g+1)) : Set ℕ) := by
  have setEq : (↑(Finset.range (g+1)) : Set ℕ) = Set.Icc 0 g := by ext x; simp [Nat.lt_succ_iff]
  rw [setEq]
  apply monotoneOn_ratio_Icc
  · intro i hi
    exact_mod_cast hr i hi.2
  · intro i _ hi
    by_cases hsup : g-i ≤ n-s
    · have hmul := Nat.mul_le_mul_left (hyp n s g i) (hc i hi hsup)
      have hre := hyp_succ (n := n) (s := s) hi hsup
      have hz : 0 < (i+1)*(n-s-(g-i)+1) := Nat.mul_pos (by omega) (by omega)
      have hh : hyp n s g i * r (i+1) * ((i+1)*(n-s-(g-i)+1)) ≤
          hyp n s g (i+1) * r i * ((i+1)*(n-s-(g-i)+1)) := by
        calc
          _ ≤ r i * (hyp n s g i * ((s-i)*(g-i))) := by
            simpa only [mul_comm, mul_left_comm, mul_assoc] using hmul
          _ = _ := by rw [← hre]; ring
      exact_mod_cast (Nat.le_of_mul_le_mul_right hh hz)
    · have hzero : hyp n s g i = 0 := by simp [hyp, Nat.choose_eq_zero_of_lt (by omega : n-s < g-i)]
      simp only [hzero, Nat.cast_zero, zero_mul]
      positivity

/-- At each grid edge, check a linear inequality at the minimum dimension N
and its asymptotic slope. The success proportion lower bound is K / m. -/
def RefOK (N m K g : ℕ) (r : ℕ → ℕ) : Prop :=
  (∀ i ∈ Finset.range (g+1), 0 < r i) ∧
  ∀ i ∈ Finset.range g,
    let A := r (i+1)*(i+1)
    let B := r i*(g-i)
    A*m ≤ (A+B)*K ∧ (A*N+B*i)*m ≤ (A+B)*(K*N) + A*(g-i-1)*m

instance (N m K g : ℕ) (r : ℕ → ℕ) : Decidable (RefOK N m K g r) := by
  unfold RefOK
  infer_instance

/-- One finite edge test transports to every dimension n ≥ N and every
success fraction at least K/m, by affine interpolation of cross products. -/
theorem monotone_hyp_ratio_of_refOK {n s g N m K : ℕ} {r : ℕ → ℕ} (hm : 0 < m)
    (hN : N ≤ n) (hgs : g ≤ s) (hsn : s ≤ n) (hfrac : K*n ≤ m*s)
    (h : RefOK N m K g r) :
    MonotoneOn (fun i => (hyp n s g i : ℚ) / (r i : ℚ)) (↑(Finset.range (g+1)) : Set ℕ) := by
  apply monotone_hyp_ratio (fun i hi => h.1 i (Finset.mem_range.mpr (by omega)))
  intro i hi hsup
  let A := r (i+1)*(i+1)
  let B := r i*(g-i)
  obtain ⟨hsl,hbase⟩ := h.2 i (Finset.mem_range.mpr hi)
  change A*m ≤ (A+B)*K at hsl
  change (A*N+B*i)*m ≤ (A+B)*(K*N) + A*(g-i-1)*m at hbase
  have hdiff := Nat.mul_le_mul_right (n-N) hsl
  have hbound : (A*n+B*i)*m ≤ (A+B)*(K*n) + A*(g-i-1)*m := by
    have he : n = N+(n-N) := by omega
    calc
      _ = (A*N+B*i)*m + (A*m)*(n-N) := by
        conv_lhs => rw [he]
        ring
      _ ≤ ((A+B)*(K*N)+A*(g-i-1)*m) + ((A+B)*K)*(n-N) := Nat.add_le_add hbase hdiff
      _ = _ := by
        conv_rhs => rw [he]
        ring
  have hf := Nat.mul_le_mul_left (A+B) hfrac
  have hsmall : (A*n+B*i)*m ≤ ((A+B)*s+A*(g-i-1))*m := by
    exact hbound.trans (by nlinarith only [hf])
  have hedge := Nat.le_of_mul_le_mul_right hsmall hm
  have hnEq : (n-s-(g-i)+1) + s + (g-i-1) = n := by omega
  have hsEq : (s-i)+i=s := by omega
  have hA := congrArg (A * ·) hnEq
  have hB := congrArg (B * ·) hsEq
  have hd : A*(n-s-(g-i)+1) ≤ B*(s-i) := by nlinarith only [hA,hB,hedge]
  simpa only [A, B, mul_comm, mul_left_comm, mul_assoc] using hd

/-- From three executable checks to all actual middle-density subset pairs in
all n ≥ 229. The verified grid is the integer-scaled direct gain. -/
theorem middle_hyper_upper {n s g d : ℕ} {us vs : Array ℕ}
    (hn : 229 ≤ n) (hs : s ≤ n-1) (hmid : n ≤ 2*s+1)
    (hdense : 34*(s-1) < 31*(n-1)) (hg : g ≤ 39)
    (hd : 2 ≤ d) (hdeg : d ≤ 3*g)
    (hu : RefOK 229 229 114 g (weight us))
    (hv : RefOK 229 3893 650 g (weight vs))
    (href : checkRef g us vs = true) :
    UpperMass (Finset.range (g+1) ×ˢ Finset.range (g+1))
      (fun z => (hyp n s g z.1 : ℚ) * (hyp n (2*n-2-2*s) g z.2 : ℚ) *
        (gap g d z.1 z.2 : ℚ)) := by
  refine upperMass_of_reference (U := fun i => (hyp n s g i : ℚ))
    (V := fun j => (hyp n (2*n-2-2*s) g j : ℚ)) hd hdeg href ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi; exact_mod_cast hu.1 i hi
  · intro i hi; exact_mod_cast hv.1 i hi
  · intro i hi; positivity
  · intro j hj; positivity
  · exact monotone_hyp_ratio_of_refOK (by decide) hn (by omega) (by omega) (by omega) hu
  · exact monotone_hyp_ratio_of_refOK (by decide) hn (by omega) (by omega) (by omega) hv

/-- Exchange which subset is drawn first when two labeled subsets are disjoint. -/
theorem choose_disjoint (n a b : ℕ) :
    n.choose a * (n-a).choose b = n.choose b * (n-b).choose a := by
  have hl := Nat.choose_mul (n := n) (k := a+b) (s := a) (by omega)
  have hr := Nat.choose_mul (n := n) (k := a+b) (s := b) (by omega)
  simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel_right] at hl hr
  rw [← hl, ← hr, Nat.choose_symm_add]

/-- The two unnormalized conventions for the hypergeometric support differ
by a fixed factor independent of the observed count. -/
theorem hyp_normalization {n s g i : ℕ} (hs : s ≤ n) (hg : g ≤ n)
    (hi : i ≤ s) (hj : i ≤ g) :
    n.choose s * hyp n s g i =
      n.choose g * (g.choose i * (n-g).choose (s-i)) := by
  unfold hyp
  rw [←Nat.mul_assoc, Nat.choose_mul hi, ←Nat.mul_assoc (n.choose g), Nat.choose_mul hj]
  rw [Nat.mul_assoc, Nat.mul_assoc]
  congr 1
  have h := choose_disjoint (n-i) (s-i) (g-i)
  rwa [show n-i-(s-i)=n-s by omega, show n-i-(g-i)=n-g by omega] at h

/-- Integer counts used for small dimensions with both supports truncated. -/
def hypWeights (n s g : ℕ) : Array ℕ :=
  ((List.range (g+1)).map fun i => binom s i * binom (n-s) (g-i)).toArray

theorem weight_hypWeights {n s g i : ℕ} (hi : i ≤ g) :
    weight (hypWeights n s g) i = hyp n s g i := by
  simp [weight,hypWeights,hyp,binom_eq_choose, Nat.lt_succ_of_le hi]

/-- A single actual dimension can use its integer marginals directly, including
zeros at either end of the support. No ratio comparison is needed. -/
theorem actual_hyper_upper_of_check {n s b g d : ℕ} (hd : 2 ≤ d) (hdeg : d ≤ 3*g)
    (h : checkRef g (hypWeights n s g) (hypWeights n b g) = true) :
    UpperMass (Finset.range (g+1) ×ˢ Finset.range (g+1))
      (fun z => (hyp n s g z.1 : ℚ) * (hyp n b g z.2 : ℚ) * (gap g d z.1 z.2 : ℚ)) := by
  intro t hts ht
  have h0 := upperMass_of_checkRef hd hdeg h t hts ht
  refine h0.trans_eq (Finset.sum_congr rfl ?_)
  intro z hz
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp (hts hz)
  rw [Finset.mem_range_succ_iff] at hx hy
  simp only [signedGap,Int.cast_mul,Int.cast_natCast,weight_hypWeights hx,weight_hypWeights hy]

end MO121687.TopBox

end

section


namespace MO121687.TopBox
open MO121687.TopOrder MO121687.TopHinge MO121687.Full
open Finset

/-- Recover the conditional top-gap gain from its denominator-cleared integer. -/
theorem gap_scale {g d u v : ℕ} (hg : 0 < g) (hu : u ≤ g) (hv : v ≤ g) :
    (gap g d u v : ℚ) = (g : ℚ)^(d+2) * localGap g (2*u+v) d 0 u v := by
  have hgz : (g : ℚ) ≠ 0 := by positivity
  have hmiss : misses g = ((g : ℚ)-1)/g := by
    unfold misses hit
    field_simp [hgz]
  unfold gap localGap MO121687.TopHinge.gain
  rw [hmiss]
  simp only [binom_eq_choose, Int.cast_sub,Int.cast_natCast,Nat.cast_mul,Nat.cast_add,
    Nat.cast_pow,Nat.cast_sub (show 1 ≤ g by omega),Nat.cast_sub hu,Nat.cast_sub hv,Nat.cast_one]
  simp [Fintype.sum_prod_type,slots,fourMass,bernMass,div_pow,pow_add]
  field_simp [hgz]
  <;> ring

private theorem hyp_zero_outside {n s g u : ℕ} (hs : s ≤ n) (hg : g ≤ n)
    (hu : u ≤ g) (hn : ¬(u ≤ s ∧ s-u ≤ n-g)) : hyp n s g u = 0 := by
  by_cases h : u ≤ s
  · have hlt : n-s < g-u := by omega
    simp [hyp,Nat.choose_eq_zero_of_lt hlt]
  · simp [hyp,Nat.choose_eq_zero_of_lt (by omega : s < u)]

private theorem grid_within {n s b g : ℕ} :
    grid (n-g) g s b ⊆ range (g+1) ×ˢ range (g+1) := by
  intro z hz
  obtain ⟨⟨_,hu,_⟩,⟨_,hv,_⟩⟩ := mem_grid.mp hz
  exact mem_product.mpr ⟨mem_range_succ_iff.mpr hu,mem_range_succ_iff.mpr hv⟩

theorem qZero_cert_of_hyper {n s b g : ℕ} (hs : s ≤ n) (hb : b ≤ n)
    (hg0 : 0 < g) (hg : g ≤ n)
    (hraw : ∀ d, 2 ≤ d → d ≤ 3*g →
      UpperMass (range (g+1) ×ˢ range (g+1)) (fun z =>
        (hyp n s g z.1 : ℚ)*(hyp n b g z.2 : ℚ)*(gap g d z.1 z.2 : ℚ))) :
    ComponentCertificate (n-g) g 0 s b := by
  intro d _
  by_cases hd : d < 2
  · intro t hts _
    apply sum_nonneg
    intro z hz
    rcases d with _ | d
    · simp [localGap_zero]
    · have : d = 0 := by omega
      subst d
      rw [totalSlots,localGap_one g 0 z.1 z.2 hg0,mul_zero]
  by_cases hdeg : d ≤ 3*g
  · have hsub := upperMass_support (hraw d (by omega) hdeg) (grid_within (n:=n) (s:=s) (b:=b))
      (by
        intro z hz hn
        obtain ⟨hi,hj⟩ := mem_product.mp hz
        rw [mem_range_succ_iff] at hi hj
        by_cases hx : z.1 ≤ s ∧ s-z.1 ≤ n-g
        · have hy : ¬(z.2 ≤ b ∧ b-z.2 ≤ n-g) := by
            intro hy
            exact hn (mem_grid.mpr ⟨⟨hx.1,hi,hx.2⟩,⟨hy.1,hj,hy.2⟩⟩)
          simp [hyp_zero_outside hb hg hj hy]
        · simp [hyp_zero_outside hs hg hi hx])
    let c : ℚ := (n.choose s : ℚ)*n.choose b /
      ((n.choose g : ℚ)^2*(g : ℚ)^(d+2))
    have hc : 0 ≤ c := by dsimp [c]; positivity
    intro t hts ht
    have hsum := mul_nonneg hc (hsub t hts ht)
    rw [mul_sum] at hsum
    refine hsum.trans_eq (sum_congr rfl ?_)
    intro z hz
    obtain ⟨⟨hus,hug,_⟩,⟨hvb,hvg,_⟩⟩ := mem_grid.mp (hts hz)
    have hpos : (n.choose g : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hg).ne'
    have hgz : (g : ℚ) ≠ 0 := by positivity
    have h₁ : (n.choose s : ℚ)*(hyp n s g z.1 : ℚ) =
        (n.choose g : ℚ)*((g.choose z.1 : ℚ)*(n-g).choose (s-z.1)) := by
      exact_mod_cast hyp_normalization hs hg hus hug
    have h₂ : (n.choose b : ℚ)*(hyp n b g z.2 : ℚ) =
        (n.choose g : ℚ)*((g.choose z.2 : ℚ)*(n-g).choose (b-z.2)) := by
      exact_mod_cast hyp_normalization hb hg hvb hvg
    rw [gap_scale hg0 hug hvg]
    simp only [c,totalSlots,zero_mul,zero_add,gridWeight,layerWeight]
    field_simp [hpos,hgz]
    linear_combination (localGap g (2*z.1+z.2) d 0 z.1 z.2)*(n.choose b : ℚ)*(hyp n b g z.2 : ℚ) * h₁ +
      (localGap g (2*z.1+z.2) d 0 z.1 z.2)*(n.choose g : ℚ)*(g.choose z.1 : ℚ)*((n-g).choose (s-z.1) : ℚ) * h₂
  · intro t ht _
    apply sum_nonneg
    intro z hz
    obtain ⟨⟨_,hu,_⟩,⟨_,hv,_⟩⟩ := mem_grid.mp (ht hz)
    have hlt : 2*z.1+z.2 < d := by omega
    unfold localGap MO121687.TopHinge.gain
    simp only [totalSlots,zero_mul,zero_add,Nat.choose_eq_zero_of_lt hlt,Nat.cast_zero,
      zero_mul,zero_sub]
    have hzero (j : Bool × Bool) : (2*z.1+z.2-slots 0 j).choose d = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    simp [hzero]

end MO121687.TopBox

end

section


namespace MO121687.CertifiedChoose

/-- Factorials at integral multiples of eight from 0 to 224. -/
private def anchors : Array ℕ := #[
  1,
  40320,
  20922789888000,
  620448401733239439360000,
  263130836933693530167218012160000000,
  815915283247897734345611269596115894272000000000,
  12413915592536072670862289047373375038521486354677760000000000,
  710998587804863451854045647463724949736497978881168458687447040000000000000,
  126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000,
  61234458376886086861524070385274672740778091784697328983823014963978384987221689274204160000000000000000,
  71569457046263802294811533723186532165584657342365752577109445058227039255480148842668944867280814080000000000000000000,
  185482642257398439114796845645546284380220968949399346684421580986889562184028199319100141244804501828416633516851200000000000000000000,
  991677934870949689209571401541893801158183648651267795444376054838492222809091499987689476037000748982075094738965754305639874560000000000000000000000,
  10299016745145627623848583864765044283053772454999072182325491776887871732475287174542709871683888003235965704141638377695179741979175588724736000000000000000000000000,
  197450685722107402353682037275992488341277868034975337796656295094902858969771811440894224355027779366597957338237853638272334919686385621811850780464277094400000000000000000000000000,
  6689502913449127057588118054090372586752746333138029810295671352301633557244962989366874165271984981308157637893214090552534408589408121859898481114389650005964960521256960000000000000000000000000000,
  385620482362580421735677065923463640617493109590223590278828403276373402575165543560686168588507361534030051833058916347592172932262498857766114955245039357760034644709279247692495585280000000000000000000000000000000,
  36590428819525486576897272205198933454286172951815726156123815101405189582089242773975735166401987907830880230417721361838572072126683305250473185240276110436058808776620558462614334914409164842205184000000000000000000000000000000000,
  5550293832739304789551054660550388117999982337982762871343070903773209740507907044212761943998894132603029642967578724274573160149321818341878907651093495984407926316593053871805976798524658790357488383743402086236160000000000000000000000000000000000,
  1311335885683452545606724671234717114812066337360530535517850322123143438073451583919041137664075741408695380032997797693941515774560206746511801745944803272028082373781327597985875600530292778666649126180654062559672830333592535040000000000000000000000000000000000000,
  471472363599206132240694321176194377951192623045460204976904578317542573467421580346978030238114995699562728104819596262106947389303901748942909887857509625114880781313585012959529941660203611234871833992565791817698209861793313332044734813700096000000000000000000000000000000000000000,
  252607574497319838753801886917134114678628321660161899636045172255501630469951484784279524860515748677740723676917456344471493998101035608260664837215715659672830848592352788164518364067464570288846442542901808782229015393754650015551921726612213033664926565007360000000000000000000000000000000000000000,
  197903110431089593781523349201027948917123035651341137489024816374078433104458659211158835472420542693898110922165988275858968674058568071585243060450987108613508803599172370973670818494109816573853124770653833923665200268368491678853380911534764814405201861230320955810392309760000000000000000000000000000000000000000000,
  222838537954982745247605724535360168027834983462910692423250174342678484642385413049022198925438228887221917358693265932135721906864890352653834946279054097997205240028170467609365663179710268540256280194835590525207409333795988386246815815268464000063598852082447047816427717217400374445264076800000000000000000000000000000000000000000000,
  354996793146960497053355363383973425965094809743694491885455534984190204750249968830591340591162785093141951525209177997501478084577063512837513105442388103085116949108248219929177667335850225156399124325817472036634653562449665740610033707601842063277098323069015230061026956365247457276593902258859903874498560000000000000000000000000000000000000000000000,
  788657867364790503552363213932185062295135977687173263294742533244359449963403342920304284011984623904177212138919638830257642790242637105061926624952829931113462857270763317237396988943922445621451664240254033291864131227428294853277524242407573903240321257405579568660226031904170324062351700858796178922222789623703897374720000000000000000000000000000000000000000000000000,
  2411110054505276003287178952912926704433581813332627467813915186196046651455917296601717225147292639662070296572747608299698351018215565483049788700538864005230665237495666243134657872851199819242695279984073839546859936790286408694834076068837074389966872402587064994175352412260139989828878606080923918312486045985724785755863845341313263206400000000000000000000000000000000000000000000000000,
  10020433703146107793945530580431357292843659510789309313207995121373860606589847385945865560132189286729581631646771816292076748699480508994205891351735346846175840399711009180476263461053865430706302603038547814701315906976472960428480208333486967446000761264392925098038248675260009865190052218097905890960111329206361438189114736515107632937864524405156085760000000000000000000000000000000000000000000000000000,
  55971593537537760404604573101364593176499404892579159768377152549395149245330647483833277915864388784447820896631966823753514906972682973565755801329326510071918742943565354051665634790924674413411085992886622125541764634019891159167420086648483483701916733257620551762703648325379440730697875571890344334786574299450407459134155346330065961388198972801957484316615567463363379200000000000000000000000000000000000000000000000000000
]

private def anchor (i : ℕ) : ℕ := anchors[i]?.getD 0

set_option maxRecDepth 2048 in
private def anchor_steps :
    decide (anchor 0=1) && (List.range 28).all (fun i =>
      decide (anchor (i+1) = anchor i * (8*i+1).ascFactorial 8)) = true := by
  decide +kernel

private theorem anchor_eq {i : ℕ} (hi : i ≤ 28) : anchor i=(8*i).factorial := by
  have steps : anchor 0=1 ∧ ∀ j<28, anchor (j+1)=anchor j*(8*j+1).ascFactorial 8 := by
    simpa only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_range] using anchor_steps
  induction i with
  | zero => simpa using steps.1
  | succ i ih =>
    rw [steps.2 i (by omega),ih (by omega),Nat.factorial_mul_ascFactorial,Nat.mul_succ]

/-- A cached factorial with at most seven residual factors through n=228. -/
def factorial (n : ℕ) : ℕ :=
  if n≤228 then anchor (n/8) * (8*(n/8)+1).ascFactorial (n%8) else Nat.factorial n

theorem factorial_eq (n : ℕ) : factorial n=Nat.factorial n := by
  unfold factorial
  split_ifs with hn
  · rw [anchor_eq (by omega),Nat.factorial_mul_ascFactorial,Nat.div_add_mod]
  · rfl

/-- An exact factorial-quotient binomial on every pair of naturals. -/
def choose (n k : ℕ) : ℕ :=
  if k≤ n then factorial n / (factorial k * factorial (n-k)) else 0

theorem choose_eq (n k : ℕ) : choose n k=Nat.choose n k := by
  unfold choose
  simp only [factorial_eq]
  split_ifs with hk
  · exact (Nat.choose_eq_factorial_div_factorial hk).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

end MO121687.CertifiedChoose

end

section


namespace MO121687.TopBox
open MO121687.TopOrder MO121687.GridDP
open Finset

def cachedGap (g d u v : ℕ) : ℤ :=
  let L := 2*u+v
  let c := MO121687.CertifiedChoose.choose
  (((g-1)^d*g^2*c L d : ℕ) : ℤ) -
    ((g^d*((g-u)*(g-v)*c L d + u*(g-v)*c (L-2) d +
      (g-u)*v*c (L-1) d + u*v*c (L-3) d) : ℕ) : ℤ)

theorem cachedGap_eq (g d u v : ℕ) : cachedGap g d u v = gap g d u v := by
  simp [cachedGap,gap,MO121687.CertifiedChoose.choose_eq,binom_eq_choose]

/-- Offset coordinates support the clipped rectangles in finite dimensions. -/
def certGap (g d a b h w : ℕ) (us vs : Array ℕ) : Bool :=
  MO121687.GridDP.Fast.check h w (fun i j =>
    (weight us i : ℤ) * weight vs j * cachedGap g d (a+i) (b+j))

theorem upperMass_of_certGap {g d a b h w : ℕ} {us vs : Array ℕ}
    (hc : certGap g d a b h w us vs = true) :
    UpperMass (range h ×ˢ range w) (fun z =>
      (weight us z.1 : ℚ) * (weight vs z.2 : ℚ) * (gap g d (a+z.1) (b+z.2) : ℚ)) := by
  have hh := MO121687.GridDP.Fast.upperMass_rat_of_check hc
  simpa only [Int.cast_mul,Int.cast_natCast,cachedGap_eq] using hh

theorem middle_hyper_upper_of_certGap {n s g d : ℕ} {us vs : Array ℕ}
    (hn : 229 ≤ n) (hs : s ≤ n-1) (hmid : n ≤ 2*s+1)
    (hdense : 34*(s-1) < 31*(n-1)) (hg : g ≤ 39)
    (hu : RefOK 229 229 114 g (weight us))
    (hv : RefOK 229 3893 650 g (weight vs))
    (href : certGap g d 0 0 (g+1) (g+1) us vs = true) :
    UpperMass (range (g+1) ×ˢ range (g+1))
      (fun z => (hyp n s g z.1 : ℚ)*(hyp n (2*n-2-2*s) g z.2 : ℚ)*
        (gap g d z.1 z.2 : ℚ)) := by
  refine upperMass_product_reweight (u:=fun i => (weight us i : ℚ))
    (v:=fun j => (weight vs j : ℚ)) (U:=fun i => (hyp n s g i : ℚ))
    (V:=fun j => (hyp n (2*n-2-2*s) g j : ℚ)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi; exact_mod_cast hu.1 i hi
  · intro i hi; exact_mod_cast hv.1 i hi
  · intro i hi; positivity
  · intro j hj; positivity
  · exact monotone_hyp_ratio_of_refOK (by decide) hn (by omega) (by omega) (by omega) hu
  · exact monotone_hyp_ratio_of_refOK (by decide) hn (by omega) (by omega) (by omega) hv
  · simpa only [Nat.zero_add] using upperMass_of_certGap href

end MO121687.TopBox

end

section


namespace MO121687.InfiniteGrid
open MO121687.TopBox
def ref12U : Array ℕ := #[85635882025846796875,1018694666185725375000,5554100484334346175000,18352679861278709100000,40934455516678164210000,64925605967322583929600,75087874727425249240320,63190834835547482477568,38071054771416557573760,16014015102262520249280,4464083855940437060640,740454100506866753280,55265777066816866368]
def ref12V : Array ℕ := #[410301669174806505895464883390659,986849528080015647852181958201400,1087877601876674665763660345535000,722904641592267091812745170280000,313580537723198575149863953410000,93471893958976476689997859608000,19615904733511194168998277340000,2917628461222510016631970320000,304972581281329295045585874000,21826219267418999951744798000,1014113210586529415021860200,27434725868316187747872000,326402458552533531896000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref12U_edges : RefOK 229 229 114 12 (weight ref12U) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref12V_edges : RefOK 229 3893 650 12 (weight ref12V) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref12_d2 : certGap 12 2 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref12_d3 : certGap 12 3 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref12_d4 : certGap 12 4 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref12_d5 : certGap 12 5 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref12_d6 : certGap 12 6 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref12_d7 : certGap 12 7 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref12_d8 : certGap 12 8 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref12_d9 : certGap 12 9 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref12_d10 : certGap 12 10 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref12_d11 : certGap 12 11 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref12_d12 : certGap 12 12 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref12_d13 : certGap 12 13 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref12_d14 : certGap 12 14 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref12_d15 : certGap 12 15 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref12_d16 : certGap 12 16 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref12_d17 : certGap 12 17 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref12_d18 : certGap 12 18 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref12_d19 : certGap 12 19 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref12_d20 : certGap 12 20 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref12_d21 : certGap 12 21 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref12_d22 : certGap 12 22 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref12_d23 : certGap 12 23 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref12_d24 : certGap 12 24 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref12_d25 : certGap 12 25 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref12_d26 : certGap 12 26 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref12_d27 : certGap 12 27 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref12_d28 : certGap 12 28 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref12_d29 : certGap 12 29 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref12_d30 : certGap 12 30 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref12_d31 : certGap 12 31 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref12_d32 : certGap 12 32 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref12_d33 : certGap 12 33 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref12_d34 : certGap 12 34 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref12_d35 : certGap 12 35 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref12_d36 : certGap 12 36 0 0 13 13 ref12U ref12V = true := by decide +kernel
end MO121687.InfiniteGrid

end

section


namespace MO121687.InfiniteGrid
open MO121687.TopBox
def ref13U : Array ℕ := #[1333473020116757265625,17184408833156819718750,102209875146776214675000,371510676620456154210000,920700372494173947390000,1642849708137430382647200,2171418744668603636194560,2151497471781735712926720,1569615201004402645112448,832728785317651052962560,312273294494119144860960,78382355496512609168640,11803190959270173602880,805301322973617195648]
def ref13V : Array ℕ := #[14636691444472872484808918785194978507,38137540149798264722983460911161754050,45863831817518727233930156507410065000,33706074364812303394244076372492750000,16334901735050622761450001413530062500,5507706165960422402605414058839425000,1328149374207272154277447265575875000,231717878721930958466743426149500000,29221546928755226158765221489562500,2628149627538090331689470489175000,163683003118600362763116144501250,6677342828147667706702378200000,159723585938849460022897350000,1689715584542490551725900000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13U_edges : RefOK 229 229 114 13 (weight ref13U) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13V_edges : RefOK 229 3893 650 13 (weight ref13V) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d2 : certGap 13 2 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d3 : certGap 13 3 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d4 : certGap 13 4 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d5 : certGap 13 5 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d6 : certGap 13 6 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d7 : certGap 13 7 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d8 : certGap 13 8 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d9 : certGap 13 9 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d10 : certGap 13 10 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d11 : certGap 13 11 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d12 : certGap 13 12 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d13 : certGap 13 13 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d14 : certGap 13 14 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d15 : certGap 13 15 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d16 : certGap 13 16 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d17 : certGap 13 17 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d18 : certGap 13 18 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d19 : certGap 13 19 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d20 : certGap 13 20 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d21 : certGap 13 21 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d22 : certGap 13 22 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d23 : certGap 13 23 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d24 : certGap 13 24 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d25 : certGap 13 25 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d26 : certGap 13 26 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d27 : certGap 13 27 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d28 : certGap 13 28 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d29 : certGap 13 29 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d30 : certGap 13 30 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d31 : certGap 13 31 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d32 : certGap 13 32 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d33 : certGap 13 33 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d34 : certGap 13 34 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d35 : certGap 13 35 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d36 : certGap 13 36 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d37 : certGap 13 37 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d38 : certGap 13 38 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref13_d39 : certGap 13 39 0 0 14 14 ref13U ref13V = true := by decide +kernel
end MO121687.InfiniteGrid

end

section


namespace MO121687.InfiniteGrid
open MO121687.TopBox
def ref14U : Array ℕ := #[153349397313427085546875,2128222940106344595937500,13713158248859142135562500,54375653578084946207100000,148232759971562005529790000,293887558900140324006888000,436998022364556481784155200,495083473784441629052359680,425249451679526124036946560,273190556836544055441917184,129211749855122188384690560,43629941509521777896129280,9942221184691909564825920,1368564859431275000826240,85854068821465077691584]
def ref14V : Array ℕ := #[14992850936288379048605935808968056317337,42070596213451819100312678341538486736900,54809827012591407862726199812827661567500,43942507009786512625065716778708578500000,23554928301942998022010902038310350125000,8873118622479498284019640767829529950000,2420330876263718955811601400301102875000,485217238043723427029360734357053000000,71774612934118114385073776249807625000,7788083396271207682906464216255250000,609555503613667750929844522122655000,33331811544151346599034560334800000,1202292672557032835412355985900000,25572155656466052009819770600000,241629328589576148896803700000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14U_edges : RefOK 229 229 114 14 (weight ref14U) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14V_edges : RefOK 229 3893 650 14 (weight ref14V) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d2 : certGap 14 2 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d3 : certGap 14 3 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d4 : certGap 14 4 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d5 : certGap 14 5 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d6 : certGap 14 6 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d7 : certGap 14 7 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d8 : certGap 14 8 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d9 : certGap 14 9 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d10 : certGap 14 10 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d11 : certGap 14 11 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d12 : certGap 14 12 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d13 : certGap 14 13 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d14 : certGap 14 14 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d15 : certGap 14 15 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d16 : certGap 14 16 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d17 : certGap 14 17 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d18 : certGap 14 18 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d19 : certGap 14 19 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d20 : certGap 14 20 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d21 : certGap 14 21 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d22 : certGap 14 22 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d23 : certGap 14 23 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d24 : certGap 14 24 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d25 : certGap 14 25 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d26 : certGap 14 26 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d27 : certGap 14 27 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d28 : certGap 14 28 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d29 : certGap 14 29 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d30 : certGap 14 30 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d31 : certGap 14 31 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d32 : certGap 14 32 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d33 : certGap 14 33 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d34 : certGap 14 34 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d35 : certGap 14 35 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d36 : certGap 14 36 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d37 : certGap 14 37 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d38 : certGap 14 38 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d39 : certGap 14 39 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d40 : certGap 14 40 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d41 : certGap 14 41 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def ref14_d42 : certGap 14 42 0 0 15 15 ref14U ref14V = true := by decide +kernel
end MO121687.InfiniteGrid

end

section


namespace MO121687.InfiniteGrid
open MO121687.TopBox
def c11_2_33U : Array ℕ := #[744659843703015625,8120029947857231250,40247104958944537500,119691390399643755000,237301191401032836000,329332783892216005440,326338849493195859936,226799200419981678720,108337118057759105460,33875323050508746840,6240191088251611260,513027567729776736]
def c11_2_33V : Array ℕ := #[1327837117070571216490177616151,2927547143710941781654261472550,2933866240228356703785491762500,1745022469244288119921335300000,669185953314550949957029350000,173592077287709682911489180000,31057480578706767208673650000,3828908741761824168808360000,318475962073234435093552500,17003910304938454309555000,523927056512982752129500,7049729126404611920000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def c11_2_33U_edges : RefOK 229 229 114 11 (weight c11_2_33U) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def c11_2_33V_edges : RefOK 229 3893 650 11 (weight c11_2_33V) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def c11_2_33_d2 : certGap 11 2 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def c11_2_33_d3 : certGap 11 3 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def c11_2_33_d4 : certGap 11 4 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def c11_2_33_d5 : certGap 11 5 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def c11_2_33_d6 : certGap 11 6 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def c11_2_33_d7 : certGap 11 7 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def c11_2_33_d8 : certGap 11 8 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def c11_2_33_d9 : certGap 11 9 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def c11_2_33_d10 : certGap 11 10 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def c11_2_33_d11 : certGap 11 11 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def c11_2_33_d12 : certGap 11 12 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def c11_2_33_d13 : certGap 11 13 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def c11_2_33_d14 : certGap 11 14 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def c11_2_33_d15 : certGap 11 15 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def c11_2_33_d16 : certGap 11 16 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def c11_2_33_d17 : certGap 11 17 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def c11_2_33_d18 : certGap 11 18 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def c11_2_33_d19 : certGap 11 19 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def c11_2_33_d20 : certGap 11 20 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def c11_2_33_d21 : certGap 11 21 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def c11_2_33_d22 : certGap 11 22 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def c11_2_33_d23 : certGap 11 23 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def c11_2_33_d24 : certGap 11 24 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def c11_2_33_d25 : certGap 11 25 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def c11_2_33_d26 : certGap 11 26 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def c11_2_33_d27 : certGap 11 27 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def c11_2_33_d28 : certGap 11 28 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def c11_2_33_d29 : certGap 11 29 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def c11_2_33_d30 : certGap 11 30 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def c11_2_33_d31 : certGap 11 31 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def c11_2_33_d32 : certGap 11 32 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def c11_2_33_d33 : certGap 11 33 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
end MO121687.InfiniteGrid

end

section

namespace MO121687.InfiniteGrid
open MO121687.TopBox MO121687.Full
theorem reference11_all (d : ℕ) (h0 : 2≤ d) (h1 : d≤33) :
    certGap 11 d 0 0 12 12 c11_2_33U c11_2_33V = true := by
  interval_cases d
  · exact c11_2_33_d2
  · exact c11_2_33_d3
  · exact c11_2_33_d4
  · exact c11_2_33_d5
  · exact c11_2_33_d6
  · exact c11_2_33_d7
  · exact c11_2_33_d8
  · exact c11_2_33_d9
  · exact c11_2_33_d10
  · exact c11_2_33_d11
  · exact c11_2_33_d12
  · exact c11_2_33_d13
  · exact c11_2_33_d14
  · exact c11_2_33_d15
  · exact c11_2_33_d16
  · exact c11_2_33_d17
  · exact c11_2_33_d18
  · exact c11_2_33_d19
  · exact c11_2_33_d20
  · exact c11_2_33_d21
  · exact c11_2_33_d22
  · exact c11_2_33_d23
  · exact c11_2_33_d24
  · exact c11_2_33_d25
  · exact c11_2_33_d26
  · exact c11_2_33_d27
  · exact c11_2_33_d28
  · exact c11_2_33_d29
  · exact c11_2_33_d30
  · exact c11_2_33_d31
  · exact c11_2_33_d32
  · exact c11_2_33_d33
theorem reference12_all (d : ℕ) (h0 : 2≤ d) (h1 : d≤36) :
    certGap 12 d 0 0 13 13 ref12U ref12V = true := by
  interval_cases d
  · exact ref12_d2
  · exact ref12_d3
  · exact ref12_d4
  · exact ref12_d5
  · exact ref12_d6
  · exact ref12_d7
  · exact ref12_d8
  · exact ref12_d9
  · exact ref12_d10
  · exact ref12_d11
  · exact ref12_d12
  · exact ref12_d13
  · exact ref12_d14
  · exact ref12_d15
  · exact ref12_d16
  · exact ref12_d17
  · exact ref12_d18
  · exact ref12_d19
  · exact ref12_d20
  · exact ref12_d21
  · exact ref12_d22
  · exact ref12_d23
  · exact ref12_d24
  · exact ref12_d25
  · exact ref12_d26
  · exact ref12_d27
  · exact ref12_d28
  · exact ref12_d29
  · exact ref12_d30
  · exact ref12_d31
  · exact ref12_d32
  · exact ref12_d33
  · exact ref12_d34
  · exact ref12_d35
  · exact ref12_d36
theorem reference13_all (d : ℕ) (h0 : 2≤ d) (h1 : d≤39) :
    certGap 13 d 0 0 14 14 ref13U ref13V = true := by
  interval_cases d
  · exact ref13_d2
  · exact ref13_d3
  · exact ref13_d4
  · exact ref13_d5
  · exact ref13_d6
  · exact ref13_d7
  · exact ref13_d8
  · exact ref13_d9
  · exact ref13_d10
  · exact ref13_d11
  · exact ref13_d12
  · exact ref13_d13
  · exact ref13_d14
  · exact ref13_d15
  · exact ref13_d16
  · exact ref13_d17
  · exact ref13_d18
  · exact ref13_d19
  · exact ref13_d20
  · exact ref13_d21
  · exact ref13_d22
  · exact ref13_d23
  · exact ref13_d24
  · exact ref13_d25
  · exact ref13_d26
  · exact ref13_d27
  · exact ref13_d28
  · exact ref13_d29
  · exact ref13_d30
  · exact ref13_d31
  · exact ref13_d32
  · exact ref13_d33
  · exact ref13_d34
  · exact ref13_d35
  · exact ref13_d36
  · exact ref13_d37
  · exact ref13_d38
  · exact ref13_d39
theorem reference14_all (d : ℕ) (h0 : 2≤ d) (h1 : d≤42) :
    certGap 14 d 0 0 15 15 ref14U ref14V = true := by
  interval_cases d
  · exact ref14_d2
  · exact ref14_d3
  · exact ref14_d4
  · exact ref14_d5
  · exact ref14_d6
  · exact ref14_d7
  · exact ref14_d8
  · exact ref14_d9
  · exact ref14_d10
  · exact ref14_d11
  · exact ref14_d12
  · exact ref14_d13
  · exact ref14_d14
  · exact ref14_d15
  · exact ref14_d16
  · exact ref14_d17
  · exact ref14_d18
  · exact ref14_d19
  · exact ref14_d20
  · exact ref14_d21
  · exact ref14_d22
  · exact ref14_d23
  · exact ref14_d24
  · exact ref14_d25
  · exact ref14_d26
  · exact ref14_d27
  · exact ref14_d28
  · exact ref14_d29
  · exact ref14_d30
  · exact ref14_d31
  · exact ref14_d32
  · exact ref14_d33
  · exact ref14_d34
  · exact ref14_d35
  · exact ref14_d36
  · exact ref14_d37
  · exact ref14_d38
  · exact ref14_d39
  · exact ref14_d40
  · exact ref14_d41
  · exact ref14_d42
theorem infinite_11_14 {n s g : ℕ} (hn : 229 ≤ n) (hs : s ≤ n-1)
    (hmid : n ≤ 2*s+1) (hdense : 34*(s-1)<31*(n-1)) (hlo : 11 ≤ g) (hhi : g ≤ 14) :
    ComponentCertificate (n-g) g 0 s (2*n-2-2*s) := by
  apply qZero_cert_of_hyper (by omega) (by omega) (by omega) (by omega)
  intro d hd hdeg
  interval_cases g
  · exact middle_hyper_upper_of_certGap hn hs hmid hdense (by decide) c11_2_33U_edges c11_2_33V_edges (reference11_all d hd hdeg)
  · exact middle_hyper_upper_of_certGap hn hs hmid hdense (by decide) ref12U_edges ref12V_edges (reference12_all d hd hdeg)
  · exact middle_hyper_upper_of_certGap hn hs hmid hdense (by decide) ref13U_edges ref13V_edges (reference13_all d hd hdeg)
  · exact middle_hyper_upper_of_certGap hn hs hmid hdense (by decide) ref14U_edges ref14V_edges (reference14_all d hd hdeg)
end MO121687.InfiniteGrid

end

section


namespace MO121687.TopBox


def refU3 : Array ℕ := #[13225,39330,38985,12656]
def refV3 : Array ℕ := #[5654666679,3400123350,667166175,42242200]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def checkRef_3 : checkRef 3 refU3 refV3 = true := by decide +kernel

def refU4 : Array ℕ := #[1520875,6030600,8967240,5873280,1417248]
def refV4 : Array ℕ := #[18145825372911,14547994440200,4304556161100,547965818400,25303077800]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def checkRef_4 : checkRef 4 refU4 refV4 = true := by decide +kernel

def refU5 : Array ℕ := #[34371775,170364450,337766040,334776960,162983520,31179456]
def refV5 : Array ℕ := #[4826789549194326,4837208151366500,1918516766801375,368278693783000,34190783877250,1227199273300]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def checkRef_5 : checkRef 5 refU5 refV5 = true := by decide +kernel

end MO121687.TopBox

end

section


namespace MO121687.TopBox


def refU6 : Array ℕ := #[3952754125,23510294100,58264641900,77010657120,56735727480,21898000080,3459249288]
def refV6 : Array ℕ := #[43785876624834243,52656465876303900,26245309369842810,6753179019140840,945424018182930,68225267028204,1981050255470]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def checkRef_6 : checkRef 6 refU6 refV6 = true := by decide +kernel

def refU7 : Array ℕ := #[55338557750,384001470300,1141986981240,1886761099440,1869915018195,1092162753990,348086959605,46699865388]
def refV7 : Array ℕ := #[425992793683012350147,597677215928987416950,359380379605774117500,116209088628428796000,21807407295873699500,2373059092464660600,138538787687800500,3344313274874000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def checkRef_7 : checkRef 7 refU7 refV7 = true := by decide +kernel

def refU8 : Array ℕ := #[3181967070625,25234382334000,87552335228400,173582021148480,215090765336160,168999887049840,81508795081560,22062530999520,2565968279292]
def refV8 : Array ℕ := #[224214207075158833627371,359517075791189002424400,252205164176674369570000,98390361705403047280000,23203081362809616268000,3384509612319598162400,297950752720562942000,14460810600555176000,295971724826349000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def checkRef_8 : checkRef 8 refU8 refV8 = true := by decide +kernel

def refU9 : Array ℕ := #[117732781613125,1050381164652750,4164989661579600,9633802173740640,14325044971388256,14195990512186560,9210493844216280,3772692800917920,885259056355740,90664212534984]
def refV9 : Array ℕ := #[234752274807691298807857437,423466175647546746230640150,339504180290971797779730000,155358381132831411655120000,44201869996152318990540000,8102516011893118000785600,956123965480286480878000,69975862496086496664000,2879508910835549421000,50709822186914462000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def checkRef_9 : checkRef 9 refU9 refV9 = true := by decide +kernel

end MO121687.TopBox

end

section


namespace MO121687.TopBox


def refU10 : Array ℕ := #[13539269885509375,134215371038962500,598717263852067500,1582696071400248000,2745633619516082400,3266110253476522368,2672717850067124160,1472722080649231680,522946668018145320,108055256939421840,9865914764034168]
def refV10 : Array ℕ := #[16667411511346082215357878027,33406776078862021091528278500,30130996000823747052951037500,15843528413578683896387400000,5287481266963978158035050000,1169340378989120438749740000,173406119193924684486510000,17011556268934967257180000,1055601789358577549107500,37375443943673545515000,572790491520374718500]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
def checkRef_10 : checkRef 10 refU10 refV10 = true := by decide +kernel

end MO121687.TopBox

end

section


namespace MO121687.TopBox
open MO121687.Full

def ref_exists_2_10 {g : ℕ} (hlo : 2 ≤ g) (hhi : g ≤ 10) :
    ∃ us vs, RefOK 229 229 114 g (weight us) ∧ RefOK 229 3893 650 g (weight vs) ∧
      checkRef g us vs = true := by
  interval_cases g
  · exact ⟨#[13225,26220,12882],#[3505683,1405300,137150],by decide +kernel,by decide +kernel,checkRef_two⟩
  · exact ⟨refU3,refV3,by decide +kernel,by decide +kernel,checkRef_3⟩
  · exact ⟨refU4,refV4,by decide +kernel,by decide +kernel,checkRef_4⟩
  · exact ⟨refU5,refV5,by decide +kernel,by decide +kernel,checkRef_5⟩
  · exact ⟨refU6,refV6,by decide +kernel,by decide +kernel,checkRef_6⟩
  · exact ⟨refU7,refV7,by decide +kernel,by decide +kernel,checkRef_7⟩
  · exact ⟨refU8,refV8,by decide +kernel,by decide +kernel,checkRef_8⟩
  · exact ⟨refU9,refV9,by decide +kernel,by decide +kernel,checkRef_9⟩
  · exact ⟨refU10,refV10,by decide +kernel,by decide +kernel,checkRef_10⟩

/-- Actual raw-component certificates for every n ≥ 229 and every top size from 2
through 10 in the middle-density q=0 regime. -/
theorem largeN_cert_2_10 {n s g : ℕ} (hn : 229 ≤ n) (hs : s ≤ n-1)
    (hmid : n ≤ 2*s+1) (hdense : 34*(s-1)<31*(n-1)) (hlo : 2 ≤ g) (hhi : g ≤ 10) :
    ComponentCertificate (n-g) g 0 s (2*n-2-2*s) := by
  obtain ⟨us,vs,hu,hv,href⟩ := ref_exists_2_10 hlo hhi
  apply qZero_cert_of_hyper (by omega) (by omega) (by omega) (by omega)
  intro d hd hdeg
  exact middle_hyper_upper hn hs hmid hdense (by omega) hd hdeg hu hv href

end MO121687.TopBox

end

section


namespace MO121687.Full

/-- All remaining non-dense components above the finite-dimensional cutoff. -/
theorem infinite_middle_certificate (k g n s : ℕ) (hn : k+g=n) (hn229 : 229≤ n)
    (hg : 2≤ g) (hs : s< n) (hq : baseline n s=0) (hdense : 34*(s-1)<31*(n-1)) :
    ComponentCertificate k g 0 s (singletons n s) := by
  by_cases hlarge : 15≤ g
  · exact infinite_moderate_qZero k g n s hn hlarge hn229 hs hq
  have hmod := Nat.mod_add_div (baseSlots n s) n
  change (baseSlots n s)/n=0 at hq
  rw [hq,Nat.mul_zero,Nat.add_zero] at hmod
  have hbase : baseSlots n s< n := by
    rw [←hmod]
    exact Nat.mod_lt _ (by omega)
  have hmid : n≤2*s+1 := by dsimp [baseSlots] at hbase; omega
  have hb : singletons n s=2*n-2-2*s := by
    change (baseSlots n s)%n=_
    rw [hmod]
    dsimp [baseSlots]
    omega
  rw [hb,show k=n-g by omega]
  by_cases hlow : g≤10
  · exact MO121687.TopBox.largeN_cert_2_10 hn229 (by omega) hmid hdense hg hlow
  · exact MO121687.InfiniteGrid.infinite_11_14 hn229 (by omega) hmid hdense (by omega) (by omega)

end MO121687.Full

end

section


namespace MO121687.Full

/-- Exact registered root with only the two finite-width residual families. -/
theorem root_two_obligations (ends : ThreeEndpoints) (finite : FiniteMiddleGrids) :
    OMA.R_mo_121687_R1.RootStatement := by
  apply root_from_remaining four_endpoint
  · intro n hn hn'
    by_cases h : n=4
    · subst n; exact endpoint_three_four
    · exact ends n (by omega) hn'
  · intro e g n s hn he hcut hg hg' hs hq hd
    by_cases hfinite : n≤228
    · by_cases hmod : 15≤ g ∧ 40≤ n ∧ (n+2)*g^(2*g)≤8*n*(g-1)^(2*g)
      · exact moderate_qZero_nat e g n s he hmod.1 hmod.2.1 hmod.2.2 hs hq
      · exact finite e g n s hn hfinite he hcut hg hg' hs hq hd (by omega)
    · exact infinite_middle_certificate e g n s he (by omega) hg hs hq hd

end MO121687.Full

end

section


namespace MO121687.TopBox
open MO121687.TopOrder
open Finset

def shiftMap (a c : ℕ) : (ℕ × ℕ) ↪ (ℕ × ℕ) where
  toFun z := (a+z.1,c+z.2)
  inj' := by
    intro x y h
    exact Prod.ext (Nat.add_left_cancel (congrArg Prod.fst h))
      (Nat.add_left_cancel (congrArg Prod.snd h))

def core (a c h w : ℕ) : Finset (ℕ × ℕ) := (range h ×ˢ range w).map (shiftMap a c)

theorem mem_core {a c h w : ℕ} {z : ℕ × ℕ} :
    z ∈ core a c h w ↔ a ≤ z.1 ∧ z.1 < a+h ∧ c ≤ z.2 ∧ z.2 < c+w := by
  constructor
  · intro hz
    obtain ⟨y,hy,he⟩ := mem_map.mp hz
    subst z
    obtain ⟨hu,hv⟩ := mem_product.mp hy
    rw [mem_range] at hu hv
    change a ≤ a+y.1 ∧ a+y.1 < a+h ∧ c ≤ c+y.2 ∧ c+y.2 < c+w
    omega
  · intro hz
    apply mem_map.mpr
    refine ⟨(z.1-a,z.2-c),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,?_⟩
    apply Prod.ext
    · change a+(z.1-a)=z.1; omega
    · change c+(z.2-c)=z.2; omega

theorem upperMass_shift {a c h w : ℕ} {f : ℕ × ℕ → ℚ}
    (hf : UpperMass (range h ×ˢ range w) (fun z => f (a+z.1,c+z.2))) :
    UpperMass (core a c h w) f := by
  apply upperMass_iff_tests.mpr
  intro H hH hmono
  rw [core,sum_map]
  apply weighted_sum_nonneg hf
    (f:=fun z => H (a+z.1,c+z.2))
  · intro z hz; exact hH _ (mem_map.mpr ⟨z,hz,rfl⟩)
  · intro x hx y hy hxy
    exact hmono (mem_map.mpr ⟨x,hx,rfl⟩) (mem_map.mpr ⟨y,hy,rfl⟩)
      ⟨Nat.add_le_add_left hxy.1 _,Nat.add_le_add_left hxy.2 _⟩

theorem hyp_edge_of_linear {n s g i x y : ℕ} (hi : i < g)
    (hslope : g-i ≤ n-s → y*((i+1)*(n-s-(g-i)+1)) ≤ x*((s-i)*(g-i))) :
    hyp n s g i*y ≤ hyp n s g (i+1)*x := by
  by_cases hs : g-i ≤ n-s
  · have hmul := Nat.mul_le_mul_left (hyp n s g i) (hslope hs)
    have hre := hyp_succ (n:=n) (s:=s) hi hs
    apply Nat.le_of_mul_le_mul_right (c:=(i+1)*(n-s-(g-i)+1)) _ (by positivity)
    calc
      _ ≤ x*(hyp n s g i*((s-i)*(g-i))) := by
        simpa only [mul_comm,mul_left_comm,mul_assoc] using hmul
      _ = _ := by rw [←hre]; ring
  · simp [hyp,Nat.choose_eq_zero_of_lt (by omega : n-s < g-i)]

/-- A finite edge check with indices translated into the reference core. -/
def SliceOK (n s g a h : ℕ) (r : Array ℕ) : Prop :=
  (∀ j ∈ range h, 0 < weight r j) ∧ ∀ j ∈ range (h-1),
    let i := a+j
    g-i ≤ n-s → weight r (j+1)*((i+1)*(n-s-(g-i)+1)) ≤ weight r j*((s-i)*(g-i))

instance (n s g a h : ℕ) (r : Array ℕ) : Decidable (SliceOK n s g a h r) := by
  unfold SliceOK; infer_instance

theorem monotone_hyp_slice {n s g a h : ℕ} {r : Array ℕ} (hh : 0< h)
    (hb : a+h ≤ g+1) (hrs : SliceOK n s g a h r) :
    MonotoneOn (fun j => (hyp n s g (a+j) : ℚ)/(weight r j : ℚ)) (↑(range h) : Set ℕ) := by
  have he : (↑(range h) : Set ℕ) = Set.Icc 0 (h-1) := by
    ext j; simp only [Finset.mem_coe,mem_range,Set.mem_Icc,zero_le,true_and]; omega
  rw [he]
  apply monotoneOn_ratio_Icc
  · intro i hi; exact_mod_cast hrs.1 i (mem_range.mpr (by obtain ⟨_,h₂⟩ := hi; omega))
  · intro j _ hj
    have h' := hyp_edge_of_linear (n:=n) (s:=s) (i:=a+j) (by omega : a+j< g)
      (hrs.2 j (mem_range.mpr hj))
    simp only [Nat.add_assoc] at h'
    exact_mod_cast h'

theorem sliceU_interval {lo n k g a h : ℕ} {r : Array ℕ} (hl : lo ≤ n) (hk : k ≤ lo)
    (hs : SliceOK lo (lo-k) g a h r) : SliceOK n (n-k) g a h r := by
  refine ⟨hs.1,?_⟩
  intro j hj
  dsimp only
  intro hsup
  have h₀ := hs.2 j hj
  dsimp only at h₀
  rw [show lo-(lo-k)=k by omega] at h₀
  rw [show n-(n-k)=k by omega] at hsup ⊢
  apply (h₀ hsup).trans
  gcongr <;> omega

theorem sliceV_interval {hi n b g c h : ℕ} {r : Array ℕ} (hn : n ≤ hi) (hb : b ≤ n)
    (hs : SliceOK hi b g c h r) : SliceOK n b g c h r := by
  refine ⟨hs.1,?_⟩
  intro j hj
  dsimp only
  intro hsup
  have h₀ := hs.2 j hj (show g-(c+j) ≤ hi-b by omega)
  apply le_trans _ h₀
  gcongr <;> omega

/-- Convert a genuine signed-grid computation on a clipped core to the actual
upper-set theorem, allowing nonnegative extra mass outside the core. -/
theorem core_extend {n s b g d a c h w U V : ℕ}
    (hh : 0< h) (hw : 0< w) (ha : a+h ≤ g+1) (hc : c+w ≤ g+1)
    (hal : a ≤ g-(n-s)) (hcl : c ≤ g-(n-b))
    (hau : min g s < a+h ∨ U < a+h) (hcu : min g b < c+w ∨ V < c+w)
    (hcap : ∀ u ≤ g, ∀ v ≤ g, U < u ∨ V < v → 0 ≤ gap g d u v)
    (hcore : UpperMass (range h ×ˢ range w) (fun z =>
      (hyp n s g (a+z.1) : ℚ)*(hyp n b g (c+z.2) : ℚ)*(gap g d (a+z.1) (c+z.2) : ℚ))) :
    UpperMass (range (g+1) ×ˢ range (g+1)) (fun z =>
      (hyp n s g z.1 : ℚ)*(hyp n b g z.2 : ℚ)*(gap g d z.1 z.2 : ℚ)) := by
  apply upperMass_nonneg_extension (t:=core a c h w)
  · exact upperMass_shift hcore
  · intro z hz
    obtain ⟨_,hu,_,hv⟩ := mem_core.mp hz
    exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  · intro z hz hnot
    obtain ⟨hu,hv⟩ := mem_product.mp hz
    rw [mem_range_succ_iff] at hu hv
    by_cases hU : z.1 ≤ s ∧ g-z.1 ≤ n-s
    · by_cases hV : z.2 ≤ b ∧ g-z.2 ≤ n-b
      · have hbad : U < z.1 ∨ V < z.2 := by
          by_contra! hbad
          apply hnot
          rw [mem_core]
          obtain ⟨hus,hug⟩ := hU
          obtain ⟨hvb,hvg⟩ := hV
          omega
        exact mul_nonneg (by positivity) (by exact_mod_cast hcap _ hu _ hv hbad)
      · by_cases hv' : z.2 ≤ b
        · simp [hyp,Nat.choose_eq_zero_of_lt (by omega : n-b < g-z.2)]
        · simp [hyp,Nat.choose_eq_zero_of_lt (by omega : b < z.2)]
    · by_cases hu' : z.1 ≤ s
      · simp [hyp,Nat.choose_eq_zero_of_lt (by omega : n-s < g-z.1)]
      · simp [hyp,Nat.choose_eq_zero_of_lt (by omega : s < z.1)]


/-- Convert a genuine signed-grid computation on a clipped core to the actual
upper-set theorem, allowing nonnegative extra mass outside the core. -/
theorem core_raw_of_check {n s b g d a c h w U V : ℕ} {us vs : Array ℕ}
    (hh : 0< h) (hw : 0< w) (ha : a+h ≤ g+1) (hc : c+w ≤ g+1)
    (hal : a ≤ g-(n-s)) (hcl : c ≤ g-(n-b))
    (hau : min g s < a+h ∨ U < a+h) (hcu : min g b < c+w ∨ V < c+w)
    (hcap : ∀ u ≤ g, ∀ v ≤ g, U < u ∨ V < v → 0 ≤ gap g d u v)
    (hrU : SliceOK n s g a h us) (hrV : SliceOK n b g c w vs)
    (hcert : certGap g d a c h w us vs = true) :
    UpperMass (range (g+1) ×ˢ range (g+1)) (fun z =>
      (hyp n s g z.1 : ℚ)*(hyp n b g z.2 : ℚ)*(gap g d z.1 z.2 : ℚ)) := by
  apply core_extend hh hw ha hc hal hcl hau hcu hcap
  refine upperMass_product_reweight (u:=fun i => (weight us i : ℚ))
      (v:=fun j => (weight vs j : ℚ)) (U:=fun i => (hyp n s g (a+i) : ℚ))
      (V:=fun j => (hyp n b g (c+j) : ℚ)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi; exact_mod_cast hrU.1 i hi
  · intro j hj; exact_mod_cast hrV.1 j hj
  · intro i hi; positivity
  · intro j hj; positivity
  · exact monotone_hyp_slice hh ha hrU
  · exact monotone_hyp_slice hw hc hrV
  · exact upperMass_of_certGap hcert

/-- Convert a genuine signed-grid computation on a clipped core to the actual
upper-set theorem, allowing nonnegative extra mass outside the core. -/
theorem core_raw_pointwise {n s b g d a c h w U V : ℕ}
    (hh : 0< h) (hw : 0< w) (ha : a+h ≤ g+1) (hc : c+w ≤ g+1)
    (hal : a ≤ g-(n-s)) (hcl : c ≤ g-(n-b))
    (hau : min g s < a+h ∨ U < a+h) (hcu : min g b < c+w ∨ V < c+w)
    (hcap : ∀ u ≤ g, ∀ v ≤ g, U < u ∨ V < v → 0 ≤ gap g d u v)
    (hpos : ∀ i < h, ∀ j < w, 0 ≤ gap g d (a+i) (c+j)) :
    UpperMass (range (g+1) ×ˢ range (g+1)) (fun z =>
      (hyp n s g z.1 : ℚ)*(hyp n b g z.2 : ℚ)*(gap g d z.1 z.2 : ℚ)) := by
  apply core_extend hh hw ha hc hal hcl hau hcu hcap
  intro t ht _
  apply sum_nonneg
  intro z hz
  obtain ⟨hi,hj⟩ := mem_product.mp (ht hz)
  exact mul_nonneg (by positivity) (by exact_mod_cast hpos _ (mem_range.mp hi) _ (mem_range.mp hj))

end MO121687.TopBox

end

section


namespace MO121687.FiniteGrid

structure Record where
  g : ℕ
  a : ℕ
  c : ℕ
  h : ℕ
  w : ℕ
  capU : ℕ
  capV : ℕ
  us : Array ℕ
  vs : Array ℕ
  pointwise : Bool
  deriving Inhabited

/-- One or two base-256 digits encode a small positive ratio entry. -/
private def unpackSmall (x : ℕ) : ℕ × ℕ :=
  if x%256<128 then (x%256,x/256) else (x%128+128*(x/256%256),x/65536)

/-- Successive masses are specified by their reduced integer ratios. -/
private def unpackMasses (fuel first code : ℕ) : Array ℕ :=
  if first=0 then #[] else (List.range (fuel-1)).foldl
    (fun (st : Array ℕ × ℕ) _ =>
      let (num,r) := unpackSmall st.2
      let (den,r') := unpackSmall r
      (st.1.push (st.1.back! * num / den),r')) (#[first],code) |>.1

private def rectangle (g capU capV box u0 ur v0 vr : ℕ) : Record :=
  let h:=box/4096%64
  let w:=box/262144
  ⟨g,box%64,box/64%64,h,w,capU,capV,unpackMasses h u0 ur,
    unpackMasses w v0 vr,decide (u0=0)⟩

def r000 := rectangle 2 1 1 536640 3 100729090 2 515
def r001 := rectangle 2 1 1 798720 3 50397442 1 67305736
def r002 := rectangle 2 1 1 798720 6893 262503727588 1 105316680
def r003 := rectangle 2 1 1 798720 55 33634162 1 102170904
def r004 := rectangle 2 1 1 798720 54 33626939 3 101122312
def r005 := rectangle 2 1 1 798720 93 8612807138 1 33620228
def r006 := rectangle 2 1 1 798720 89 8612545164 6 134284036
def r007 := rectangle 2 1 1 798720 31 4313776533 210 704709889
def r008 := rectangle 2 1 1 270337 2 515 1 0
def r009 := rectangle 3 2 2 536704 85 8612283010 3 770
def r010 := rectangle 3 2 2 802880 29232 0x90157567002d3 1 50397443
def r011 := rectangle 3 2 2 1064960 3416 0x1b73b01013801ab 1 0x94602470101d8
def r012 := rectangle 3 2 2 1064960 77935 0xd046e716d02d6 1 9990128992584
def r013 := rectangle 3 2 2 1064960 3210 0xf040c0d6b02e2 1 3307158831384
def r014 := rectangle 3 2 2 1064960 909 0x9025d706502f4 1 9904228335884
def r015 := rectangle 3 2 2 802816 7832 0x6015901852c01c9 1 50397443
def r016 := rectangle 3 2 2 802816 1891 564183854547903 190 335614726
def r017 := rectangle 3 2 2 270338 3 770 1 0
def r018 := rectangle 4 3 3 1327104 333 0x90202036f03c4 9 0x801030402150902f8
def r019 := rectangle 4 3 3 1331200 679 0xc0103021c336103e0 13 0xc01030202090d01d8
def r020 := rectangle 4 3 3 1331200 17226 0x601090801b0038f570498 15 0x18010f0408090310
def r021 := rectangle 4 3 3 1331200 6384 0xc05131e018003d11501d0 27405 0x7801570438091b10
def r022 := rectangle 4 3 3 798722 6 134284036 171 637733124
def r023 := rectangle 4 3 3 270339 2 513 1 0
def r024 := rectangle 5 4 3 536833 0 0 0 0
def r025 := rectangle 5 4 3 1331200 7326 0x80103026f01e01671 156 0x401010204212706be
def r026 := rectangle 5 4 3 1335296 7482 0xf010201020357028a2b02cf 77 0xa01020101024d04ba
def r027 := rectangle 5 4 3 1335296 41664 0xf040809204d3f02b61f0386 23751 0x3a010e0109020d0a
def r028 := rectangle 5 4 3 798723 10 167837953 153 151064842
def r029 := rectangle 5 4 3 270340 5 1282 1 0
def r030 := rectangle 6 5 4 803073 2 4402392072719 15 201393412
def r031 := rectangle 6 5 4 1859584 29975 0x1902080303040b1c6d05a6 17220 0x12010502080f3f02d85206e10a0285
def r032 := rectangle 6 5 4 1335296 4557785 0x5012b305701b001ac05995506a4 52 0x100309081a5f0109
def r033 := rectangle 6 5 4 1339392 2928 0x6010504028003cb1b5804193d07a8 20475 0x70035108340f1918
def r034 := rectangle 6 5 4 798724 15 201393412 136 570754051
def r035 := rectangle 6 5 4 270341 3 769 1 0
def r036 := rectangle 7 5 4 536962 0 0 0 0
def r037 := rectangle 7 5 4 1859584 647460 0x1403030216256d02d06c0697 53300 0x601050614517b06dc2804870d0396
def r038 := rectangle 7 5 4 1339392 1907910 0x90105035701832b6e55038f0643 1653 0x30103054c02d31d02b4
def r039 := rectangle 7 5 4 1343488 4880 0x15020201283907115d03813d03d1055b 17550 0x1b01270519090607
def r040 := rectangle 7 5 4 798725 21 234947330 120 268635918
def r041 := rectangle 7 5 4 270342 0 0 0 0
def r042 := rectangle 8 6 5 803202 0 0 0 0
def r043 := rectangle 8 6 5 1863680 1574505 0xa01050204056d01de1b626b0788 1247 0xa0105020405164101ae07952b0490
def r044 := rectangle 8 6 5 1871872 9879255 0x20031508060702b104cc0c253d02b41801d93b09e0 394383 0x4c0101b9083005230844230b10
def r045 := rectangle 8 6 5 1323013 7 117506305 7475 0x6805190410071720
def r046 := rectangle 8 6 5 798726 28 268502788 105 503777032
def r047 := rectangle 8 6 5 270343 0 0 0 0
def r048 := rectangle 9 7 5 537091 0 0 0 0
def r049 := rectangle 9 7 5 807298 0 0 0 0
def r050 := rectangle 9 7 5 1867776 3708834 0xe010f0404036d01a56c02836b03c06a07f9 1516825 0x60103020a1501f906e42b02865509a4
def r051 := rectangle 9 7 5 1875968 3026759 0x12010401070657018b1f4c7a03cb5a049b3b04ec1d05be 110704 0x6f0212014609330e2114101b
def r052 := rectangle 9 7 5 1323014 28 134285062 6325 0x32032407170c0b12
def r053 := rectangle 9 7 5 798727 36 302055937 91 117574930
def r054 := rectangle 9 7 5 270344 0 0 0 0
def r055 := rectangle 10 8 6 803331 0 0 0 0
def r056 := rectangle 10 8 6 811394 3 0x23040c05050602070328 14 268633864
def r057 := rectangle 10 8 6 1871872 357273 0x380315040201050601d803816b02a83501fc1501e2 404243 0x1205050602bc06b30181048801aa099b076e
def r058 := rectangle 10 8 6 1880064 1983049 0x28011b041009019301c802f405f302b107905002e501b109d0740af3130488 92752 0x1d80501af0c0188156320402d1f3c
def r059 := rectangle 10 8 6 1323015 12 151061507 5313 0x600745102c1b1528
def r060 := rectangle 10 8 6 798728 45 335612164 78 436798213
def r061 := rectangle 10 8 6 270345 0 0 0 0
def r062 := rectangle 11 9 7 537220 0 0 0 0
def r063 := rectangle 11 9 7 807427 0 0 0 0
def r064 := rectangle 11 9 7 815490 1 0xc01070204030f1c01050112 14 67176202
def r065 := rectangle 11 9 7 1847303 6 100729089 21080 0x230155070b0208031f19050b
def r066 := rectangle 11 9 7 1323016 15 167838466 805 0x17020b030705050b
def r067 := rectangle 11 9 7 798729 55 369165570 6 201654530
def r068 := rectangle 11 9 7 2400256 557345880 0x180107010e050504049c05fb6b01dc6a02cd03106809db 4451790 0xa010e0501015f01c45702862b01c61101852a05e1
def r069 := rectangle 11 9 7 2408448 208220145 0x3702140309041c2103b905f83e019902b108b6061f3b03d43a0691390dca 1581411 0x5c013f022c0301d71c1505291208072758
def r070 := rectangle 12 9 7 803460 0 0 0 0
def r071 := rectangle 12 9 7 811523 0 0 0 0
def r072 := rectangle 12 9 7 2400256 265771415 0x3f04180523120607049706e801d403ef154a0d4d670acc 95863340 0x200507041823038b07b002d8099b11581801d1530cc8
def r073 := rectangle 12 9 7 2412544 416440290 0x3c010b010a03090803f805f301d903c87a02e54b02b401ec0af31d0284720dbf0701ed 435461 0x48014d035607691001a42d02014e4d1330
def r074 := rectangle 12 9 7 1847304 45 335743240 122264 0x1cc0701a51001801b5d280c0b1d48
def r075 := rectangle 12 9 7 1323017 55 184616195 665 0x58093f1428211330
def r076 := rectangle 12 9 7 798730 0 0 0 0
def r077 := rectangle 13 10 8 537349 0 0 0 0
def r078 := rectangle 13 10 8 807556 0 0 0 0
def r079 := rectangle 13 10 8 815619 2 0x36050a03040309100209010f 9 83953930
def r080 := rectangle 13 10 8 2404352 2085283410 0x14013f0a080305046b0190049207d515376803976705a0660bbd 62189825 0x40101014b01942b75220183157953069e2906e7
def r081 := rectangle 13 10 8 2412544 1526947730 0x18010b02050301bd01fa01f803c53d0198051102a70aea7406873904bc1c03d7371086 3751664 0x1b0032b02150201cd241005271613150e27
def r082 := rectangle 13 10 8 1847305 55 369296644 100688 0x630450093e0f2d161d1e0e27
def r083 := rectangle 13 10 8 1323018 22 201394950 5985 0x2a051e0b1312091a
def r084 := rectangle 13 10 8 798731 0 0 0 0
def r085 := rectangle 14 11 8 803589 0 0 0 0
def r086 := rectangle 14 11 8 811652 0 0 0 0
def r087 := rectangle 14 11 8 819715 4 0xe0109022815070802050106044d 3 67175172
def r088 := rectangle 14 11 8 2408448 28119309 0x6304080107020c07070835516901da01d004dd6703bc3302ec650cae 218676780 0x1007152001aa02fd154002cc0b8b29028401a20da70a01e7
def r089 := rectangle 14 11 8 2412544 2792855034 0xc010b043c4701b1029e1d3f039d09b07403c5031001e00d9305386c0fdf351188 206977963 0x2d80701930852090501019c37130c4a5b01a703f8
def r090 := rectangle 14 11 8 1847306 11 134286088 129456 0x40031f04280b1d103841091c
def r091 := rectangle 14 11 8 1323019 26 218169857 4845 0x500b13080c0d1138
def r092 := rectangle 14 11 8 798732 0 0 0 0
def r093 := rectangle 15 12 9 537478 0 0 0 0
def r094 := rectangle 15 12 9 807685 0 0 0 0
def r095 := rectangle 15 12 9 815748 0 0 0 0
def r096 := rectangle 15 12 9 823811 5 0x58052306120705041c2d030a0a4d0118 45 167971086
def r097 := rectangle 15 12 9 2371594 33 100731658 605283 0x2a01029f12080101c32c260f251a24310718
def r098 := rectangle 15 12 9 1847307 39 436404994 105183 0x5d054b0b1d09150d1b230d2d
def r099 := rectangle 15 12 9 1323020 91 234949894 3876 0x13031b0d1115040f
def r100 := rectangle 15 12 9 798733 0 0 0 0
def r101 := rectangle 15 12 9 2936832 187462060 0x1e01630a28090904060505e607c3070c048809af6702ca6603e16506901402d3 159368517 0x19031207010103f107ba01f604f12d019a5002fd01ed0d801a02ad4d0f9e
def r102 := rectangle 15 12 9 2949120 6871264785 0x5a012302340909042c2d690197029704943d01990a2101b10687019106da13019d5408833708d9090390 14147074025 0x2890301ea07110101af12019319280b2f154534050753028e
def r103 := rectangle 16 13 10 803718 0 0 0 0
def r104 := rectangle 16 13 10 811781 0 0 0 0
def r105 := rectangle 16 13 10 819844 10 0x4d061e070f0808091532020b0554 22 402983692
def r106 := rectangle 16 13 10 827907 20 0x6c0516030a031b100809070f124d05300475 45 336005392
def r107 := rectangle 16 13 10 2371595 78 218236421 1469973 0x2c8090e014e0b5f18019441090702031140
def r108 := rectangle 16 13 10 1847308 91 469961992 84825 0x1b40b01911870275138344b1960
def r109 := rectangle 16 13 10 1323021 35 251725571 765 0x480d331c202d0f40
def r110 := rectangle 16 13 10 798734 0 0 0 0
def r111 := rectangle 16 13 10 2940928 7966253295 0x18f040c010b0214073f280809019301d6346304830a9c01cc05cb650486052a630e90 2175043563 0x28071b10018801e1029f04ec03e60adf3201bd02bc0cf3750780019a0f8f130488
def r112 := rectangle 16 13 10 2949120 72835406721 0x4b021c030d0406054d6404ec08a104a509c001a003cb3b01dc02dc0da95f04f001e00ff901a511a40c0289351480 14327168625 0x4880703cb1003901b02d72802a03701eb4801b85b01877024373701c0
def r113 := rectangle 17 13 10 537607 0 0 0 0
def r114 := rectangle 17 13 10 807814 0 0 0 0
def r115 := rectangle 17 13 10 815877 0 0 0 0
def r116 := rectangle 17 13 10 823940 5 0x10010b02050205041019071601070568 22 67177230
def r117 := rectangle 17 13 10 2940928 45923107230 0x1a0109015815231006052a3505d809996701d803fe0b89650381146f630780620f81 15602895 0xf040101080f04b70ad40819038b0ce6019c06f94d05801302820f03ba
def r118 := rectangle 17 13 10 2949120 17865288441 0x140115041a0f7e019502d5048d02b104dc0f2601ec05fd1d793902b64603fb6e08cb1b038b01180d05a8 411077275 0x1ff04190101c40f540b2f0a73275a310b0a3558290199
def r119 := rectangle 17 13 10 2371596 91 117509386 69597 0x2001029116130301b93448230706111c210188
def r120 := rectangle 17 13 10 1847309 35 167839492 67860 0x1d02460d12070d0a05080411
def r121 := rectangle 17 13 10 1323022 0 0 0 0
def r122 := rectangle 17 13 10 798735 0 0 0 0
def r123 := rectangle 18 14 11 803847 0 0 0 0
def r124 := rectangle 18 14 11 811910 0 0 0 0
def r125 := rectangle 18 14 11 819973 0 0 0 0
def r126 := rectangle 18 14 11 828036 5 0x270230074d180503090a10210104031a057e 33 403114768
def r127 := rectangle 18 14 11 2895884 91 470093068 5136139085 0x3f40903b91401800b02c9300294414b1c01b069018101801c332901b4
def r128 := rectangle 18 14 11 2371597 21 251791109 30932 0x2b80b01850c4a0d2d0e1c0f111042770209
def r129 := rectangle 18 14 11 1847310 60 537071368 17940 0x1a80d01871c682d4b403055176c
def r130 := rectangle 18 14 11 1323023 0 0 0 0
def r131 := rectangle 18 14 11 798736 0 0 0 0
def r132 := rectangle 18 14 11 3469312 35353503185 0x19a05410624070b040e09090a03a004c705d10a84112703f90bf608216304d00744610ff2 290781225 0x3c070b040a09018701e005900adf030803e00cf3038b0e8068058501e710a0019811b3190698
def r133 := rectangle 18 14 11 3481600 69941000415 0x330128030501150a0d0e05070589098801c803c504930bf003d00d93135802d00fdf02931188480691019f13e068158f1107c0 6904018805333 0x5e807059f1001c80904932803d037018518300d0293700805019f01a06801bb01a30588
def r134 := rectangle 19 15 11 537736 0 0 0 0
def r135 := rectangle 19 15 11 807943 0 0 0 0
def r136 := rectangle 19 15 11 816006 0 0 0 0
def r137 := rectangle 19 15 11 824069 0 0 0 0
def r138 := rectangle 19 15 11 832132 1 0x4603750e04014d2406050f16081515680215011e 11 50400018
def r139 := rectangle 19 15 11 2895885 7 100730630 4108911268 0x310101d80b5e0901a11a1b0716092b1c3f4429510413
def r140 := rectangle 19 15 11 2371598 12 134284034 50468 0x4c0302831a2407230c110a2122203f1f0198
def r141 := rectangle 19 15 11 1847311 68 570622465 98670 0x51070d03190c1211172d0b39
def r142 := rectangle 19 15 11 1323024 0 0 0 0
def r143 := rectangle 19 15 11 798737 0 0 0 0
def r144 := rectangle 19 15 11 3473408 484848043680 0x24014d060182151b08582d070602b8038167019f05ca0aef6501fc6402c709286204f56107f06010e3 188752725 0x6010b06050702f105aa367d287501ed06f90d404d04847208d11903892509e6
def r145 := rectangle 19 15 11 3481600 18405526425 0x55030801030107063c4d3b60162d3b0197028506c42601991c018f2101d9031a3504f44e0abf1103dd0502b0 3481313387409 0x1b7026e033b03028516260501c42701a531090435244e5501a302bb0926
def r146 := rectangle 20 16 12 803976 0 0 0 0
def r147 := rectangle 20 16 12 812039 0 0 0 0
def r148 := rectangle 20 16 12 820102 0 0 0 0
def r149 := rectangle 20 16 12 828165 2 0x12010d021c0921140a0b0102185b0108022d 13 67177744
def r150 := rectangle 20 16 12 836228 5 0x37020a01270808034d320a0b0f1c040d010602190501b0 22 134417172
def r151 := rectangle 20 16 12 2895886 40 537199876 1635178974 0x3e00b018d0802f0272d08581901d760181129305001ab2701c8
def r152 := rectangle 20 16 12 2371599 136 285345797 151404 0x2a80d09010e03552001845508093e01850310
def r153 := rectangle 20 16 12 1847312 51 201396488 230230 0x34057d20201117182c5f0728
def r154 := rectangle 20 16 12 1323025 0 0 0 0
def r155 := rectangle 20 16 12 798738 0 0 0 0
def r156 := rectangle 20 16 12 3477504 2303028207480 0x1d0050f01160341100c05160f0a0b67018c039805b16501d60a1b03ef0dd001c407a761059a0c01851303c4 1901206890 0x4010b0a06aa0ab31e3d04f80cbf277c019a04f15f03f802ac10ef250380019213930902c5
def r157 := rectangle 20 16 12 3481600 16953503385 0x110118050503262d069909a050019505890bdc04c40cfd092003c00fc5051c6c0687028913c001d014ed1102bc6417cd311980 0x9f069722934 0x500105891404c42101ab1003c041370c6c230289018001d00199111402c40599114c
def r158 := rectangle 21 17 13 537865 0 0 0 0
def r159 := rectangle 21 17 13 808072 0 0 0 0
def r160 := rectangle 21 17 13 816135 0 0 0 0
def r161 := rectangle 21 17 13 824198 0 0 0 0
def r162 := rectangle 21 17 13 832261 21 0x196073f08681b150a06051924245b030e0e01870350 91 117574930
def r163 := rectangle 21 17 13 799374 120 268635918 6 201654530
def r164 := rectangle 21 17 13 2895887 136 570754051 5178066751 0x1eb0601cf0d3c074d0f0181282311523f0f130d1e1369
def r165 := rectangle 21 17 13 2371600 153 151064842 39556 0x190073106110401a544402d1f2603071d01a8
def r166 := rectangle 21 17 13 1847313 171 637733124 25300 0x4b083c112e1b212615320a3f
def r167 := rectangle 21 17 13 1323026 0 0 0 0
def r168 := rectangle 21 17 13 798739 0 0 0 0
def r169 := rectangle 21 17 13 1102532 35 0x200101a50e23060d043019070605072d68103f0732032c0501cc 182 23107142746629
def r170 := rectangle 21 17 13 3424270 680 56096702268679 8417196060 0x2e2051d015f067e0d2c071505019f384122221b0f13316e0415
def r171 := rectangle 21 17 13 4005888 23591276125340 0x1ee0534033c074d101a0909050807048304f002b203c701ca02f3018c02c10b2003ea0ebd6103ef6005bf1301e05e12c5 1181052765 0x23041a0906054b70294b5101b602c006f904a90f802701ac4d03ba0198099b4b06c42505994915fe
def r172 := rectangle 21 17 13 4014080 486093072465 0x26012d04440f0201069b06e4233005ff0a9901ae02ed1331236f03ef0f912401af02f311d92702b005332203d74b0bdd310cb60146 0x6e9ea16729b2 0x1f50202ab0601880543040b010f020280310193281f0c3d2228213b4c173201a9069e
def r173 := rectangle 22 17 13 804105 0 0 0 0
def r174 := rectangle 22 17 13 812168 0 0 0 0
def r175 := rectangle 22 17 13 820231 0 0 0 0
def r176 := rectangle 22 17 13 828294 0 0 0 0
def r177 := rectangle 22 17 13 836357 42 0x1b0074b080e030d0554370b0c325b091c082d07500601bb 91 470355220
def r178 := rectangle 22 17 13 3420175 136 285411335 6705223980 0x5b80b01d10804b02703ef3801901902f36002b877553001c801ab019301c8204d2f0288
def r179 := rectangle 22 17 13 2895888 51 604311820 370577311 0x3cc0d03951c02e02d02ad4001fc5501cd6c01a001857501a04c01bd2501dc
def r180 := rectangle 22 17 13 2371601 171 318900485 25172 0x38037710421114097c5f03043a0193072c
def r181 := rectangle 22 17 13 1847314 0 0 0 0
def r182 := rectangle 22 17 13 1323027 0 0 0 0
def r183 := rectangle 22 17 13 4005888 968220953070 0x1dd066007370823097532100b0b0c01ff02d202af03ea50019f05b50db031019903e50faa01c008951301942f04cc5d13b6 42517899540 0x38092714303703c305e801a202c5143104f80ef102910880019a05db137502ac13b92503b8019215e91205e1
def r184 := rectangle 22 17 13 4014080 58313652705 0x5f0424051106080701e1029e039d05880d1902d606a3163f029307c201f3089301d408e55b04dc094c5507a801c817a7019318d82008d92f1bc0 696910142562816 0x2c20301dd05028c0b79080a013007180501d9407a33050301ec01d11d284001932a01d1
def r185 := rectangle 23 18 14 537994 0 0 0 0
def r186 := rectangle 23 18 14 808201 0 0 0 0
def r187 := rectangle 23 18 14 816264 0 0 0 0
def r188 := rectangle 23 18 14 824327 0 0 0 0
def r189 := rectangle 23 18 14 832390 77 0x14010f02380f5b2c0605374e1431092801090701aa 10 67175686
def r190 := rectangle 23 18 14 840453 7 0x1cc070b0132093f1468370706425b1938040f03140e01bb0124 91 235212054
def r191 := rectangle 23 18 14 3420176 51 100733198 231214620 0x390102b40d029315510a350a01b63311077d4c312d18232f790106
def r192 := rectangle 23 18 14 2895889 57 637862658 290017026 0x1e10742052b06019322290f64392723131c25631273
def r193 := rectangle 23 18 14 2371602 19 167842570 97092 0x110101e7222009019b4c06051d2a040b1b01b8
def r194 := rectangle 23 18 14 1847315 0 0 0 0
def r195 := rectangle 23 18 14 1323028 0 0 0 0
def r196 := rectangle 23 18 14 4009984 7745767624560 0x2a0101dd0e0801370c0e052716080708e20abb03f905d804076301d405ae0e9b6102c403e01097136e5e06895d09d00471 24542852580 0x15050d0b020306fb0ccc10234f01d2277f049b11804c03834b03ee4a058f49079c480bb747188a
def r197 := rectangle 23 18 14 4014080 1107959401395 0x4c05090222153c4702a703ad01cb02e805e50cbb1c4904dd0ef701870486019f05e90d4b15019711019b7d0bca3106911804a92f0dd50150 0x881d3caef606 0x3dc0506e7161601370440073f0a1f0703ab018814093b263a37131c019f038101a706ea
def r198 := rectangle 24 19 14 804234 0 0 0 0
def r199 := rectangle 24 19 14 812297 0 0 0 0
def r200 := rectangle 24 19 14 820360 0 0 0 0
def r201 := rectangle 24 19 14 828423 0 0 0 0
def r202 := rectangle 24 19 14 836486 28 0x1bb08500909021c0b5b3c0c0d37620103031008550701c6 24 537461508
def r203 := rectangle 24 19 14 844549 84 0x1ea07330401b01b0f047e370d090c0d21380a1b09281801bb076c0601f7 91 470486296
def r204 := rectangle 24 19 14 3420177 171 318966023 1734109650 0x5a00d04dd1c0c0103dd4003a055772402ac01853120403f018d01dc040b0520
def r205 := rectangle 24 19 14 2895890 38 134288140 112784399 0x58030383207011029f4830130d08019801936f01b008170730
def r206 := rectangle 24 19 14 2371603 42 352453121 420732 0x2881138093e130f087469070b3601a10d60
def r207 := rectangle 24 19 14 1847316 0 0 0 0
def r208 := rectangle 24 19 14 1323029 0 0 0 0
def r209 := rectangle 24 19 14 4538368 8638049679350 0x5f02120101dd181003210a4621271c0c0d08d70ba2192702a904b00388078505a70f8610395f03b401bc09835d06ae010e5b1598 182935151175 0x20030f0438210d1007c00ca506e50dac347b05b50fc004e010cd196c03bc12ed4904802002ad01d516ac018c17c51708a0
def r210 := rectangle 24 19 14 4014080 138678435 0x1302120707c908b0078009bf01a502907401e701f704d005a00f917903a424019703dd138003a014a91101843c04cd3104f04008cb018d1b9404019f030280 0xfc17248998e1 0x7aa0b018f04140158072a055d1003e877230c76391d144c4d01e102e002bc06a55303c8
def r211 := rectangle 25 20 15 538123 0 0 0 0
def r212 := rectangle 25 20 15 808330 0 0 0 0
def r213 := rectangle 25 20 15 816393 0 0 0 0
def r214 := rectangle 25 20 15 824456 0 0 0 0
def r215 := rectangle 25 20 15 832519 0 0 0 0
def r216 := rectangle 25 20 15 840582 14 0x1b0101bb12100301872c1c0f070624310b1805121b01aa08630701e4 120 268766998
def r217 := rectangle 25 20 15 799505 171 637995272 7 117637378
def r218 := rectangle 25 20 15 3420178 190 335745806 763008246 0x2ca0763050289187511440f01af39150a0a075e6303050f2c0b4b
def r219 := rectangle 25 20 15 2895891 70 704972035 1917334783 0x1d70801bd1101a41b461375325f3f4a4d1b2e236c117d
def r220 := rectangle 25 20 15 2371604 231 184620298 420732 0x1800901d926030101915438371b2e0d2a0108
def r221 := rectangle 25 20 15 1847317 0 0 0 0
def r222 := rectangle 25 20 15 1323030 0 0 0 0
def r223 := rectangle 25 20 15 1110853 6 0x26017508440916051e0b070408070304162d05102401bb01090e01f703018c 140 26410006284050
def r224 := rectangle 25 20 15 3948561 285 0xa0113070304 1290227204772 0x4d01410201800701e7141f0401b7225015039d01981d0f130e7079375c091a3502de
def r225 := rectangle 25 20 15 4542464 22212127746900 0x1a003029d0e150201dd246019050205030908657701dc02b503ef06c02a5501c203dd05a00ff1134803d611f15d04dd04250d01c01204b5 362370673371 0x8011e0b07064f7803d406cf06cf0ea65f01f605a310bc02a808e54902d66c04fb02e31580018c0b8b0901821103894319e4
def r226 := rectangle 25 20 15 4550656 1722875616 0x210115022809391c010103ed04ed03c805b7060b018502a4081501a5048601c605e93501f003d41487117202de16db1501dc1001d92f06da06019d0f04f82c1f87 0xbf5a2651767 0x4e80504ba0b01af06250203b6232c0502e33802bb445c1b01ee5f01c96e372a0a0b01ed03875301de2101be
def r227 := rectangle 26 20 15 804363 0 0 0 0
def r228 := rectangle 26 20 15 812426 0 0 0 0
def r229 := rectangle 26 20 15 820489 0 0 0 0
def r230 := rectangle 26 20 15 828552 0 0 0 0
def r231 := rectangle 26 20 15 836615 0 0 0 0
def r232 := rectangle 26 20 15 844678 14 0x1f7080c0101bb1e280b090438270d0e0305370190041103160439070284 20 537593096
def r233 := rectangle 26 20 15 3944466 95 671552272 234586764504 0x460101d007540502d5207a11050103d8018501cb5026150e0b141709106a02c50107
def r234 := rectangle 26 20 15 3420179 10 117508615 229436046 0x1d80504c7200488333308501302d778603101eb01b00809091008192b02b8
def r235 := rectangle 26 20 15 2895892 77 738526980 113187921 0x3a411290402c0390291504c2301b90184019001a123404401e1210284
def r236 := rectangle 26 20 15 2371605 0 0 0 0
def r237 := rectangle 26 20 15 1847318 0 0 0 0
def r238 := rectangle 26 20 15 1323031 0 0 0 0
def r239 := rectangle 26 20 15 4542464 752810117850 0x2ac070185081a03330a1005190c120d0d0e283308c10cf001f503ba6101d2038007ef018503ac2f01bd03d112de08375b06f809018c5916fa 1528990183 0x400b0f081c2701a902981c3701d103e801fa05b9257c04c812c70105018e06f901af0b80042b110284018619cb0134
def r240 := rectangle 26 20 15 4550656 1703072448 0x160107011407131074018902c303cc07800bf93974038807b505cb108a3601b904c712d03401ff3302ae3202e902d717f430049b2f05aa02272d09e82c0fb72b20a6 354812193917610 0x9c00b02f708088c2707b53802a019068d606411451004a001ab03d501c80c0702c5028802a802d9019d02904201b92901f7
def r241 := rectangle 27 21 16 538252 0 0 0 0
def r242 := rectangle 27 21 16 808459 0 0 0 0
def r243 := rectangle 27 21 16 816522 0 0 0 0
def r244 := rectangle 27 21 16 824585 0 0 0 0
def r245 := rectangle 27 21 16 832648 0 0 0 0
def r246 := rectangle 27 21 16 840711 78 0x4c03630a01aa210301180d07061a230f202c019901061201d1011e 153 302321942
def r247 := rectangle 27 21 16 848774 6 0x230101f7122405110408032d1a08075b7801020b221463094c0441012a 60 134418202
def r248 := rectangle 27 21 16 3944467 15 100730116 443108332952 0x400102910a1f02059f44140301b126742313083821372e090b3564040d117e
def r249 := rectangle 27 21 16 3420180 33 369296130 178450258 0x19f04029e11550901e12662190803018d4d05040506427d2b018f0736
def r250 := rectangle 27 21 16 2895893 253 772082438 86238416 0x1cd0901b4131a0513066f371e17050633640b27100187
def r251 := rectangle 27 21 16 2371606 0 0 0 0
def r252 := rectangle 27 21 16 1847319 0 0 0 0
def r253 := rectangle 27 21 16 1323032 0 0 0 0
def r254 := rectangle 27 21 16 4546560 0xdcec216fad70 0x30014b04028a1b751401cc37160901965b0908028402af63018808b60dd703e507a802a0059913355e02c11f0184146d5b05941201b9590bb05817eb 16567863774 0x4010f0d4e7707e90e88397906b9109a02f208d3059112b4019004f14702fa01d20af50f018022038301c919b2420da70b04db
def r255 := rectangle 27 21 16 4550656 165576488 0x2c030902050304a704e4048105ad03dc05f7132401a802f93701924e01f5019f04d004bc13e5115a03c216b53102fc100199018d0d9e021f056801841ed52b10860e0b97 0x6828ba84affc0 0x640104ab0d49034e0501d514038133731501992601862d0b0501c3795045495a01ea03a901a403e101a30882
def r256 := rectangle 28 22 17 804492 0 0 0 0
def r257 := rectangle 28 22 17 812555 0 0 0 0
def r258 := rectangle 28 22 17 820618 0 0 0 0
def r259 := rectangle 28 22 17 828681 0 0 0 0
def r260 := rectangle 28 22 17 836744 0 0 0 0
def r261 := rectangle 28 22 17 844807 24 0x284093905060155180190410a070e0f274014330b2d1e01d10328080291 51 604705048
def r262 := rectangle 28 22 17 799635 70 352586249 120 537726748
def r263 := rectangle 28 22 17 3944468 231 738661648 1384713540475 0x2a60503931001f41137067613571401983131166e45090801d40293010222751901c4
def r264 := rectangle 28 22 17 3420181 253 386075399 19720918 0x4f01101bb0c03f43903b95001802302c901840c074b4001b001e1018102841c632902d0
def r265 := rectangle 28 22 17 2895894 92 805639948 32602328 0x3901302df2802b03f02835801d87301af0190018801af6301d04001f31f0298
def r266 := rectangle 28 22 17 2371607 0 0 0 0
def r267 := rectangle 28 22 17 1847320 0 0 0 0
def r268 := rectangle 28 22 17 1323033 0 0 0 0
def r269 := rectangle 28 22 17 1115078 84 0x2bb08018c0901f71e360b01bb3c50270187620e0f5b0190245505120a391b02840801930702ca 816 59421158543399
def r270 := rectangle 28 22 17 4472851 1540 72598185055259 97478803272644 0x9a00d08c71c7005079b4001a81101fd2405a8018504db01a001b03f5b2c038001fd232001f802c501b702ec081b3b03c0
def r271 := rectangle 28 22 17 5074944 35221476047142 0x2f6071501640901851401ea37110601b05b4b380e0f0a870cd001c402a108ab0ebe7801f739018c02f808d9058b12b2020903c714b82402935907c20b01bd5718dc 88018632642655 0x5a0b1106100d02cf03dc467503e107b006ec0fe70b1e05c611fb3f01f401b806dd7705aa039216bb3703f83404fb03342c09bf411de0
def r272 := rectangle 28 22 17 5083136 917754681074 0x19005730c58153f20505108e10af802dc048502c304b807800ec3029305a001fc05d505b112a001d006c101bb06f803f4168f019307e8018008a102c91a9004334b09d001b01ea32b0ac81c0b852922c8 0x1b9c036ec683938 0xc8c0b0ba51803c00d09dd3808fc4b02df2007c07706e5019002843905b501c804e001e701af5803bc02ab02ed02d0607d03d106f402c607e7510494
def r273 := rectangle 29 23 17 538381 0 0 0 0
def r274 := rectangle 29 23 17 808588 0 0 0 0
def r275 := rectangle 29 23 17 816651 0 0 0 0
def r276 := rectangle 29 23 17 824714 0 0 0 0
def r277 := rectangle 29 23 17 832777 0 0 0 0
def r278 := rectangle 29 23 17 840840 0 0 0 0
def r279 := rectangle 29 23 17 848903 12 0x62030d014c0b2108220d0c07080731401a33010304130108065b024d 51 50401562
def r280 := rectangle 29 23 17 799636 77 184682246 8 268894466
def r281 := rectangle 29 23 17 3944469 253 772213512 334241199425 0x1d904069922280305894c1d05390e200b038101b803023532080b1124195b073a
def r282 := rectangle 29 23 17 3420182 92 134289166 197209180 0x22010293133106240701bc3707032d1c0b0a5675070f29019a0a57
def r283 := rectangle 29 23 17 2895895 20 167838209 48903492 0x270239070194213f170704110f425b04091f7e031d
def r284 := rectangle 29 23 17 2371608 0 0 0 0
def r285 := rectangle 29 23 17 1847321 0 0 0 0
def r286 := rectangle 29 23 17 1323034 0 0 0 0
def r287 := rectangle 29 23 17 1119174 21 0x2c0123021c0301f72c120501bb4e5031090807095b01aa040b3701e4020d09620801a50702f0 408 9904480651285
def r288 := rectangle 29 23 17 4472852 1771 75896551900937 2634562250612 0x4c807240103f11803c7222e0502f639430e631c02846301e0733f2c1f1e7a01a90a153b01d20108
def r289 := rectangle 29 23 17 5079040 0x888ec21b9734c 0x39e0701bb0870090f02028a370d0401cc5b0b070a0905b506a009fa0db561019908a00fa55f01d05e01f501ba04c71c6b5b03b0126d5905cb5807e7570ca05619cd 155963518880 0x601331a10150d14315803ee088d327b0397099a4901fa0c31029c0af501f50bc01701ac2202c501860da70112410ec6200f97
def r290 := rectangle 29 23 17 5083136 175075349680 0x14012e070b04070674018902e903fa54018b01bb02ec019002c935018e07160d301457049b15d63102ac019008a12f03a20e01992d04e82c06872b07f60e03d72911a4282483 0x3321003e237b08 0x1ff0205ca0d059815290204b728048833019e1503ad4c4d12722302ac790283018a49342423018e01c34d019951028301a108ce
def r291 := rectangle 30 24 18 804621 0 0 0 0
def r292 := rectangle 30 24 18 812684 0 0 0 0
def r293 := rectangle 30 24 18 820747 0 0 0 0
def r294 := rectangle 30 24 18 828810 0 0 0 0
def r295 := rectangle 30 24 18 836873 0 0 0 0
def r296 := rectangle 30 24 18 844936 45 0x2910a780b01d1242d0d019946402d0f1015224101a2185f0314053f09029e 95 671814424
def r297 := rectangle 30 24 18 852999 24 0x6e0301930a028421130401c641552a30230f106201990d1e3c01d10b3c0a5b09019a0802d9 153 604836124
def r298 := rectangle 30 24 18 799637 253 386140937 15 537857824
def r299 := rectangle 30 24 18 3944470 69 805771024 17251158680 0x6d611410301ec1302bf2826072a0b03b801a13f206a4b0101446319386202f90423
def r300 := rectangle 30 24 18 3420183 300 419630087 30161404 0x4d813049b2801a01503a75810052310028801af01d701d038517b02985002bf0d78
def r301 := rectangle 30 24 18 2895896 325 872749324 472733756 0x2fc1502cd2c601701f56001cc7d3734018001bd5d01e014571d02ac
def r302 := rectangle 30 24 18 2371609 0 0 0 0
def r303 := rectangle 30 24 18 1847322 0 0 0 0
def r304 := rectangle 30 24 18 1323035 0 0 0 0
def r305 := rectangle 30 24 18 1123270 21 0x3870801b0091502460b01f73c240d01bb6204030f1038555b01c606130b34140193096e0117070398 816 59429748609069
def r306 := rectangle 30 24 18 4472853 506 79195288376859 685707983036 0x3800508a92007d43302ab1806b05f05e17801dc3104c901b0048001cf01935002f4029302b102b8507501b10388040f1301a0
def r307 := rectangle 30 24 18 5607424 0x29c4e0b48f7632 0x3c80701cf0802f61b2a053c0b0185241207331c01b001870f1002d703a909ed0e9a01c002c301d1039c01eb04a202970682103504fd1488010503bd169210018757088c2b06ac1105a6 0x242f7f29dcd320 0x780b5f18180d333809900d81018701e007e20f8102c505dc02a8068b06a313b03001af4702b404b016e901a10880018808b34305a458099b4109d001801e91150abc
def r308 := rectangle 30 24 18 5083136 20690723144 0x600745102c1b04e105a808f40be3018501cf07de0e8f03cb07d406d010c301c304b82a018f02c50a9004cc15c3049b17a4106903a719fa02132303980c01af2b06a60e02df7b22ac2811f30d0cb6 0x2950f870460b80 0xbe80d0b831c0aa02d09bf4001e01108836c07a8018506cf01a005f801bd01872c04d001fd03ff02a003b002c502e302ec38511b3802c208b10839
def r309 := rectangle 31 24 18 538510 0 0 0 0
def r310 := rectangle 31 24 18 808717 0 0 0 0
def r311 := rectangle 31 24 18 816780 0 0 0 0
def r312 := rectangle 31 24 18 824843 0 0 0 0
def r313 := rectangle 31 24 18 832906 0 0 0 0
def r314 := rectangle 31 24 18 840969 0 0 0 0
def r315 := rectangle 31 24 18 849032 45 0x19a05029116140301d1341207110a08076901880e1b0d260c370b540a018f0902c2 95 167973658
def r316 := rectangle 31 24 18 857095 3 0x2f0092102620b410c01e441210e221509082833315a4e01d101042c02910f019a06730130 51 302453022
def r317 := rectangle 31 24 18 4468758 23 100734738 154837286492 0x4701048d1101a10901dd1301c919791502c54d4817070301d97d01b7018f191b3b5b0307134b073e
def r318 := rectangle 31 24 18 3944471 75 839320322 13291876360 0x18c0305ff263a0501d11c380b01a52e120702f301c804031112324d317410412f03b2
def r319 := rectangle 31 24 18 3420184 325 436410638 573066676 0x19305580701eb2109020301019a4b01815b2324293f0c1d0d371301ba
def r320 := rectangle 31 24 18 2895897 0 0 0 0
def r321 := rectangle 31 24 18 2371610 0 0 0 0
def r322 := rectangle 31 24 18 1847323 0 0 0 0
def r323 := rectangle 31 24 18 1060956 0 0 0 0
def r324 := rectangle 31 24 18 5607424 304856690167344 0x360103871201b00f02bb2c0e0313066c3101bb780a0903ea04b105a7078409e00eff1322088a10f303d108f80c235b02be7e04975903d403b816ff5706825608b11102d0541baf 727523026519536 0x1903260d090709d90cf2182508a90ef001af02eb03e109874901cd4201d94702930517177f7706a04304af0b754107951002bf035f0143
def r325 := rectangle 31 24 18 5083136 786247479472 0x901170904fe05a309ad0bd80298039b08950e8203e607cd078510b434018d2d018e02de0a8704fd15b0019305e401b008932f02ca1201970f019802b41df101810fd20e02972908c47823c90d06962626c1 0xa19232a70e5c870 0x5eb0705b90f1b0102ac1104a92d01a913210501d12a7d2102cd7349212a1901d501a9191b334d01a102dc206f019f099a
def r326 := rectangle 32 25 19 804750 0 0 0 0
def r327 := rectangle 32 25 19 812813 0 0 0 0
def r328 := rectangle 32 25 19 820876 0 0 0 0
def r329 := rectangle 32 25 19 828939 0 0 0 0
def r330 := rectangle 32 25 19 837002 0 0 0 0
def r331 := rectangle 32 25 19 845065 0 0 0 0
def r332 := rectangle 32 25 19 853128 6 0x45020e015b0c3c0d01d1460201019970101123362a5f0d2c0415031a0a01a10128 190 671945500
def r333 := rectangle 32 25 19 799766 92 268637972 51 201658656
def r334 := rectangle 32 25 19 4468759 100 419693571 59972188430 0x8e011730407b83906e750028823410c058001a101bd4003f001e103ab0284282102a702d0080d39018c7003d1370480
def r335 := rectangle 32 25 19 3944472 325 872880400 38214144535 0x6ba1302f9144c0707016e171b0803a801af0704221b191c01c402bf02055e03931701e0
def r336 := rectangle 32 25 19 3420185 117 151063815 757266679 0x1c0072f04140301872002e07d02ad019c040301cd01e001a0028527644c02d5250380
def r337 := rectangle 32 25 19 2895898 0 0 0 0
def r338 := rectangle 32 25 19 2371611 0 0 0 0
def r339 := rectangle 32 25 19 1847324 0 0 0 0
def r340 := rectangle 32 25 19 798877 0 0 0 0
def r341 := rectangle 32 25 19 1123399 24 0x188035c050a0131080401130742235540101102036201d10d28145b0107021703400803a9 228 66026851926533
def r342 := rectangle 32 25 19 4997142 460 82497866241822 0x8a978215cfe563 0x3ec050ae1200a8033038b1808c45f07e97802b0314b1005e401cf01db5004c0029303f102b8018c7502d90388029003b34301a00184048f4104c0
def r343 := rectangle 32 25 19 5611520 7971769139184591 0x3db08180103871e08011504018c2701f762090501bb0190101103e504d202d003db01f7039401bc02e55d01ce050d0d2848028904ef15de2c01f303b317ec01ac0cbb1101de033e531ca0 4428406615360 0x500d391c060709fb0ec009a00fc502ed05c4019002c3079b12e028794501f405a8168d01c907e0049018b50524018008f702c51cf002801e913f0abc0401873d2280
def r344 := rectangle 32 25 19 5615616 527236731279225 0x182071904080317141c21374c049c06e701d103886c01eb078511e04001bb5502a0018c04a704fd16e84002d72f02a8140195095002e01dbf02ad1ef01c03cb01cd21d820078301284c26832527c0 0x657783d15df17e0 0xec40d03b50701b60505fd200b90556e0901ae1304af5002d43f150506be01fd2910058802c5140d019e018701c301e004e007bd040902be08fb4f04e0
def r345 := rectangle 33 26 20 538639 0 0 0 0
def r346 := rectangle 33 26 20 808846 0 0 0 0
def r347 := rectangle 33 26 20 816909 0 0 0 0
def r348 := rectangle 33 26 20 824972 0 0 0 0
def r349 := rectangle 33 26 20 833035 0 0 0 0
def r350 := rectangle 33 26 20 841098 0 0 0 0
def r351 := rectangle 33 26 20 849161 110 0x2c20b018f0c540d370e260f1b10080707090a1307143401e703161602ab0501a8 231 184751386
def r352 := rectangle 33 26 20 857224 99 0x1c00502d9164d091504180701d15a2d1c09084051152615374101fc18018f2102c20112090390 38 336007966
def r353 := rectangle 33 26 20 799767 60 839452165 9 151257346
def r354 := rectangle 33 26 20 4468760 325 218241298 1401947262 0x1b80303fe1303d51e018f0e4e0b02e0450f0402976401f4750e0901b1019a050626410c1f0b300958
def r355 := rectangle 33 26 20 3944473 351 906431752 9715460475 0x1cb0501f70e700b04dd5c0902019f32100777481915313a20372f7c17680f019a
def r356 := rectangle 33 26 20 3420186 54 469965582 2271800037 0x29a0b0b011904631901ac41311b7b62191d1a2d39019b2501b0010b
def r357 := rectangle 33 26 20 2895899 0 0 0 0
def r358 := rectangle 33 26 20 2371612 0 0 0 0
def r359 := rectangle 33 26 20 1847325 0 0 0 0
def r360 := rectangle 33 26 20 1127495 44 0x3201660502f021370802a64141154c2363400a0904057801d1317802070f4d2c02d905401203a90275 57 33015733355272
def r361 := rectangle 33 26 20 4997143 260 42898553373701 0x9d5649e367c20 0x5d908280104f81b04c926049b3203ee3f03c24d03975c02ed6c02c47d029c018f01f501a201cf01b601aa01cb018601e16301f84102902002a9
def r362 := rectangle 33 26 20 6139904 0x3061e5e7c72e81a 0x410103db12480503872c580f691a140701f77803020b0a038403b901a001d1018501c809c610c95d01bb2c6723603601af01b205b104e816c91d01a803ae18d91101a55408fb530e80521d91 786512371840 0xb01691a2815131202bb03ac172404c8089d049c08e14701aa0d24039e0ab302f60afb02cf0bc402a90c8e04192001f301c30eaa5007bd065f03433d10f00502f6
def r363 := rectangle 33 26 20 5615616 0x9ceef98db88e 0xd01190608050a880ba1374801a201f704a607cd01ab02de019f02f81a47018803ad7d03c802d70baa6803ff5e049b0b4a4b04d44204f101ac0fab3105ac2905ca6411b91a06871306a62513d00606e5 0x8907d70254a16b74d 0x798070dc11e018704590405c02d03b3262b0508d101a8380b079101e601cd4201f36402c001a94f362723038103d002ae03ef357c4f02a8019d09e6
def r364 := rectangle 34 27 20 804879 0 0 0 0
def r365 := rectangle 34 27 20 812942 0 0 0 0
def r366 := rectangle 34 27 20 821005 0 0 0 0
def r367 := rectangle 34 27 20 829068 0 0 0 0
def r368 := rectangle 34 27 20 837131 0 0 0 0
def r369 := rectangle 34 27 20 845194 0 0 0 0
def r370 := rectangle 34 27 20 853257 748 0x2e80b01a10c160309022c0f5f3001a27711127001ab09140a210d422402ab0b01a8024b 33 739050244
def r371 := rectangle 34 27 20 861320 99 0x550201c00b730c4d0d270a080301d1702d221112405f152c010305161801a10b7801140903ba 19 134419232
def r372 := rectangle 34 27 20 799768 65 873006340 17 605098276
def r373 := rectangle 34 27 20 4468761 39 453250313 4370776758 0x8c01301c9082c0306cd580680734d107c2304a501d001a0513b280c0b131801e0039301a503c00c373504a0
def r374 := rectangle 34 27 20 3944474 27 134290192 12572948850 0x260101b60b01dc1763106a19030101883f19106257040501bc02d517401e018f0b77
def r375 := rectangle 34 27 20 3420187 58 486736385 1691765985 0x180101a510580f038368702d291801f001cb0d10019802976f02c01879230398
def r376 := rectangle 34 27 20 2895900 0 0 0 0
def r377 := rectangle 34 27 20 2371613 0 0 0 0
def r378 := rectangle 34 27 20 1847326 0 0 0 0
def r379 := rectangle 34 27 20 1131591 88 0x3ee092d0201880b1703420d07023415392016111112019001d101020e2727019a04170b600655011a080481 114 4402661295633
def r380 := rectangle 34 27 20 4997144 195 89095238386950 6458440142496160 0xba0110abf2403a01301e71001980f02c52c06f801a106a301c0100504ff028404b002a91710039802f9435458019b01c30480018004b10744
def r381 := rectangle 34 27 20 6144000 0x260675a8f734da 0x4b7080284095f066c0b03873c01b0272d0e070301f701906c551112068007a35f01842f4b09b911ae081107e913a8091a028b078e02e00b975703ac2b028555058e01a80da95309a029079c511e82 108638665408 0x6e0d0301040313180aa20f81223908f011896901e82e7501dd058906a415b17903e01a79019006993802f1010803801dd7075808018501b721c00802a93b2490
def r382 := rectangle 34 27 20 5619712 0x44a88d2e00be2 0x1b020d030f0808d0099903b504a009d00df5375c48018b07ef11c002b8069f02a106d406a0159d3101c020019104e3198c083101a509a05805e901810a94700acf2904e0500bc70d02b4019825c5250d80180dbf2329fc 0x21638172ab48d2a02 0x2ec0306d71004961101bb090af05f2b0401aa1502912c02cc4503c37801a2371e0d04f802df271c019a0191131801c802d54f01c002ba09c52702c3
def r383 := rectangle 35 28 21 538768 0 0 0 0
def r384 := rectangle 35 28 21 808975 0 0 0 0
def r385 := rectangle 35 28 21 817038 0 0 0 0
def r386 := rectangle 35 28 21 825101 0 0 0 0
def r387 := rectangle 35 28 21 833164 0 0 0 0
def r388 := rectangle 35 28 21 841227 0 0 0 0
def r389 := rectangle 35 28 21 849290 0 0 0 0
def r390 := rectangle 35 28 21 857353 935 0x3900b0f0102c227018f1c5419371801be770908018801ab0e191e4d2301840417031c1602f70501d0 77 369559306
def r391 := rectangle 35 28 21 799896 325 436541718 95 84022050
def r392 := rectangle 35 28 21 799769 39 100732170 17 33624358
def r393 := rectangle 35 28 21 4468762 21 117506818 56820097854 0x28c0501a50703c72101d0173f0a02d54b02b15b0502763f07053937465d37681b4d3501ff0d018c
def r394 := rectangle 35 28 21 3944475 203 973539076 5690913690 0x3880b05cb2e090104c76404011106643102d701e8100f2f3e172c0f2c2c01dd2b03ea
def r395 := rectangle 35 28 21 3420188 145 167845134 821714907 0x2d0201f21901d72707025223018c5727235f7c254812372301bb1101d2
def r396 := rectangle 35 28 21 2895901 0 0 0 0
def r397 := rectangle 35 28 21 2371614 0 0 0 0
def r398 := rectangle 35 28 21 1847327 0 0 0 0
def r399 := rectangle 35 28 21 1127624 55 0x1ea0503a916200302d93416055b1e0f0701d101880a09019901be2037050c2a018f4102c2020f2103900a01dd0136 385 36314066257164
def r400 := rectangle 35 28 21 1066072 975 9900118055201 95 0xf0413110103
def r401 := rectangle 35 28 21 4997145 273 23098384518415 715041587204932 0x4f0105971302b40f5f07690b03e145490e631902e3750703018a4d7757434101a501d90d18040b3f02a11f02bb
def r402 := rectangle 35 28 21 1397895 22 0x3c0101f70a01960b110202f041370e0e0541204c330b0a01aa01d10305285b07161a7305202c03a9054e02390146 7315 0x2c07150a05061344
def r403 := rectangle 35 28 21 5525528 6825 0xe0109021a0f192c 0xbd4210e644b2c6 0x1e1020d9b2258030bc74c02d81903a92a540b08b701b8290906fb01fa0390018f4f240c074d3a4c4b02f703f025444901c64802c34705bc
def r406 := rectangle 36 28 21 805008 0 0 0 0
def r407 := rectangle 36 28 21 813071 0 0 0 0
def r408 := rectangle 36 28 21 821134 0 0 0 0
def r409 := rectangle 36 28 21 829197 0 0 0 0
def r410 := rectangle 36 28 21 837260 0 0 0 0
def r411 := rectangle 36 28 21 845323 0 0 0 0
def r412 := rectangle 36 28 21 853386 0 0 0 0
def r413 := rectangle 36 28 21 861449 110 0x3ba0b3203780d1704029e4b150801dc775f481213111910210f2c4602ab0d540c7d0b01d00a03cb 231 739185952
def r414 := rectangle 36 28 21 799897 351 453315851 190 672207652
def r415 := rectangle 36 28 21 4993050 378 940120852 552120719234188 0xafc130a9d2809c03f08e558088c7307b5019006e001af068d01d005bc01f304ed029804a002bf03d502e8038c039302c503c0028003ef01bd04a07c04d33d0588
def r416 := rectangle 36 28 21 4468763 406 486805001 4805679918 0x2e00707cf2c07804502912005e87d059f019c01c83f049301e0100901856402d002d50293038048018f019f03dc68048d1101c0
def r417 := rectangle 36 28 21 3944476 435 1007099152 948485615 0x68217750801d4190b0222094b1c381d07055e5d17203c790b225603c7010c
def r418 := rectangle 36 28 21 3420189 0 0 0 0
def r419 := rectangle 36 28 21 2895902 0 0 0 0
def r420 := rectangle 36 28 21 2371615 0 0 0 0
def r421 := rectangle 36 28 21 1847328 0 0 0 0
def r422 := rectangle 36 28 21 1131720 495 0x4810a01ea0b03a924600d450e019a2d27101e1101d101a21213019901dc203f69029e06170d4803192103ba0a01f3090494 1540 24211084022835
def r423 := rectangle 36 28 21 5521433 3276 30799664126497 0x9333627a356e9a 0xdf41103a209048a1305db28029015690b01a6170495606c192c0d069602a9753804e802f9130f1e1f01b9028002a404b10611018e05990748
def r426 := rectangle 37 29 22 538897 0 0 0 0
def r427 := rectangle 37 29 22 809104 0 0 0 0
def r428 := rectangle 37 29 22 817167 0 0 0 0
def r429 := rectangle 37 29 22 825230 0 0 0 0
def r430 := rectangle 37 29 22 833293 0 0 0 0
def r431 := rectangle 37 29 22 841356 0 0 0 0
def r432 := rectangle 37 29 22 849419 0 0 0 0
def r433 := rectangle 37 29 22 857482 187 0x680302f71a080102ab3c210a4d22643f09080405111e3079195c07272702de04410b03b0 92 403117854
def r434 := rectangle 37 29 22 865545 55 0x3e60b01dd0c0390272d0702c24b018f30241137240a095164018801e70e215a02ab05183402f709681603cb0501fc 231 184816930
def r435 := rectangle 37 29 22 799898 378 470096662 10 336134402
def r436 := rectangle 37 29 22 4993051 406 973670149 0xa7091f2ec78 0x5b50a05861501c80b04ab2e03ff3c019c1903aa5b03816c732a02b20191028c01a54d3e0f1001a001e72a555d02983d02b20a6f
def r437 := rectangle 37 29 22 4468764 145 251796754 120141997950 0x4880b03e017310403933202ee416e1b02a76209044c2d01c4019b0f100f166a01dd4e01f5115a1902a8
def r438 := rectangle 37 29 22 3944477 465 1040649992 3535264565 0x3f0205b132080101bb24190701933a402302c901f817180f1608112b018c0727290486
def r439 := rectangle 37 29 22 3420190 0 0 0 0
def r440 := rectangle 37 29 22 2895903 0 0 0 0
def r441 := rectangle 37 29 22 2371616 0 0 0 0
def r442 := rectangle 37 29 22 1847329 0 0 0 0

def recordsFor : ℕ → Array Record
  | 2 => #[r000,r001,r002,r003,r004,r005,r006,r007,r008]
  | 3 => #[r009,r010,r011,r012,r013,r014,r015,r016,r017]
  | 4 => #[r018,r019,r020,r021,r022,r023]
  | 5 => #[r024,r025,r026,r027,r028,r029]
  | 6 => #[r030,r031,r032,r033,r034,r035]
  | 7 => #[r036,r037,r038,r039,r040,r041]
  | 8 => #[r042,r043,r044,r045,r046,r047]
  | 9 => #[r048,r049,r050,r051,r052,r053,r054]
  | 10 => #[r055,r056,r057,r058,r059,r060,r061]
  | 11 => #[r062,r063,r064,r065,r066,r067,r068,r069]
  | 12 => #[r070,r071,r072,r073,r074,r075,r076]
  | 13 => #[r077,r078,r079,r080,r081,r082,r083,r084]
  | 14 => #[r085,r086,r087,r088,r089,r090,r091,r092]
  | 15 => #[r093,r094,r095,r096,r097,r098,r099,r100,r101,r102]
  | 16 => #[r103,r104,r105,r106,r107,r108,r109,r110,r111,r112]
  | 17 => #[r113,r114,r115,r116,r117,r118,r119,r120,r121,r122]
  | 18 => #[r123,r124,r125,r126,r127,r128,r129,r130,r131,r132,r133]
  | 19 => #[r134,r135,r136,r137,r138,r139,r140,r141,r142,r143,r144,r145]
  | 20 => #[r146,r147,r148,r149,r150,r151,r152,r153,r154,r155,r156,r157]
  | 21 => #[r158,r159,r160,r161,r162,r163,r164,r165,r166,r167,r168,r169,r170,r171,r172]
  | 22 => #[r173,r174,r175,r176,r177,r178,r179,r180,r181,r182,r183,r184]
  | 23 => #[r185,r186,r187,r188,r189,r190,r191,r192,r193,r194,r195,r196,r197]
  | 24 => #[r198,r199,r200,r201,r202,r203,r204,r205,r206,r207,r208,r209,r210]
  | 25 => #[r211,r212,r213,r214,r215,r216,r217,r218,r219,r220,r221,r222,r223,r224,r225,r226]
  | 26 => #[r227,r228,r229,r230,r231,r232,r233,r234,r235,r236,r237,r238,r239,r240]
  | 27 => #[r241,r242,r243,r244,r245,r246,r247,r248,r249,r250,r251,r252,r253,r254,r255]
  | 28 => #[r256,r257,r258,r259,r260,r261,r262,r263,r264,r265,r266,r267,r268,r269,r270,r271,r272]
  | 29 => #[r273,r274,r275,r276,r277,r278,r279,r280,r281,r282,r283,r284,r285,r286,r287,r288,r289,r290]
  | 30 => #[r291,r292,r293,r294,r295,r296,r297,r298,r299,r300,r301,r302,r303,r304,r305,r306,r307,r308]
  | 31 => #[r309,r310,r311,r312,r313,r314,r315,r316,r317,r318,r319,r320,r321,r322,r323,r324,r325]
  | 32 => #[r326,r327,r328,r329,r330,r331,r332,r333,r334,r335,r336,r337,r338,r339,r340,r341,r342,r343,r344]
  | 33 => #[r345,r346,r347,r348,r349,r350,r351,r352,r353,r354,r355,r356,r357,r358,r359,r360,r361,r362,r363]
  | 34 => #[r364,r365,r366,r367,r368,r369,r370,r371,r372,r373,r374,r375,r376,r377,r378,r379,r380,r381,r382]
  | 35 => #[r383,r384,r385,r386,r387,r388,r389,r390,r391,r392,r393,r394,r395,r396,r397,r398,r399,r400,r401,r402,r403]
  | 36 => #[r406,r407,r408,r409,r410,r411,r412,r413,r414,r415,r416,r417,r418,r419,r420,r421,r422,r423]
  | 37 => #[r426,r427,r428,r429,r430,r431,r432,r433,r434,r435,r436,r437,r438,r439,r440,r441,r442]
  | _ => #[]

def recordAt (g i : ℕ) : Record := (recordsFor g)[i]?.getD default

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid
open MO121687.TopBox

/-- Geometric support and ratio conditions on a reference rectangle. -/
structure License (n k g : ℕ) (r : Record) : Prop where
  group : r.g=g
  hpos : 0< r.h
  wpos : 0< r.w
  htop : r.a+r.h≤ g+1
  wtop : r.c+r.w≤ g+1
  lowU : r.a≤ g-k
  lowV : r.c≤ g-(n-(2*k-2))
  highU : min g (n-k)< r.a+r.h ∨ r.capU< r.a+r.h
  highV : min g (2*k-2)< r.c+r.w ∨ r.capV< r.c+r.w
  ratio : r.pointwise=false →
    SliceOK n (n-k) g r.a r.h r.us ∧ SliceOK n (2*k-2) g r.c r.w r.vs

structure Segment where
  idx : ℕ
  low : ℕ
  high : ℕ
  deriving Inhabited

/-- Every geometry or ratio test is made at the extremal endpoint where
the condition is weakest throughout the recorded dimension interval. -/
def segmentOK (g k : ℕ) (seg : Segment) : Bool :=
  let r := recordAt g seg.idx
  let L := seg.low
  let H := seg.high
  let b := 2*k-2
  decide (seg.idx<(recordsFor g).size ∧ r.g=g ∧ L≤ H ∧ k≤ L ∧ b≤ L ∧
    0< r.h ∧ 0< r.w ∧ r.a+r.h≤ g+1 ∧ r.c+r.w≤ g+1 ∧
    r.a≤ g-k ∧ r.c≤ g-(H-b) ∧ (min g (H-k)< r.a+r.h ∨ r.capU< r.a+r.h) ∧
    (min g b< r.c+r.w ∨ r.capV< r.c+r.w) ∧
    (r.pointwise=false → SliceOK L (L-k) g r.a r.h r.us ∧ SliceOK H b g r.c r.w r.vs))

theorem license_of_segment (g k n : ℕ) (seg : Segment) (h : segmentOK g k seg=true)
    (hl : seg.low≤ n) (hh : n≤ seg.high) : seg.idx<(recordsFor g).size ∧
      License n k g (recordAt g seg.idx) := by
  let r := recordAt g seg.idx
  have HS := of_decide_eq_true h
  obtain ⟨hidx,hg,_,hk,hb,hhp,hwp,hg₁,hg₂,hl₁,hl₂,hu₁,hu₂,hr⟩ := HS
  refine ⟨hidx,hg,hhp,hwp,hg₁,hg₂,hl₁,?_,?_,hu₂,?_⟩
  · exact hl₂.trans (Nat.sub_le_sub_left (Nat.sub_le_sub_right hh _) _)
  · rcases hu₁ with H|H
    · exact Or.inl ((min_le_min_left _ (Nat.sub_le_sub_right hh k)).trans_lt H)
    · exact Or.inr H
  · intro hfalse
    obtain ⟨hu,hv⟩ := hr hfalse
    exact ⟨sliceU_interval hl hk hu,sliceV_interval hh (hb.trans hl) hv⟩

def lowerDim (g k : ℕ) := max 5 (max (2*k-1) (min 40 (g+2)))
def upperDim (k : ℕ) := min 228 ((34*k+2)/3)

/-- Verifier for the ordered dimension intervals at fixed group and k=n-s. -/
def checkSegments (g k hi : ℕ) : ℕ → List Segment → Bool
  | lo, [] => decide (hi< lo)
  | lo, seg::rest => decide (seg.low=lo) && segmentOK g k seg &&
    checkSegments g k hi (seg.high+1) rest

theorem selected_of_check (g k hi : ℕ) (segs : List Segment) (lo n : ℕ)
    (hc : checkSegments g k hi lo segs=true) (hlo : lo≤ n) (hhi : n≤ hi) :
    ∃ i<(recordsFor g).size, License n k g (recordAt g i) := by
  induction segs generalizing lo with
  | nil => have h : hi< lo := of_decide_eq_true hc; omega
  | cons seg rest ih =>
    simp only [checkSegments,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hlo',hs⟩,ht⟩ := hc
    by_cases hn : n≤ seg.high
    · exact ⟨seg.idx,license_of_segment g k n seg hs (hlo' ▸ hlo) hn⟩
    · exact ih (seg.high+1) ht (by omega)

theorem dimension_bounds (n g s : ℕ) (hn : 5≤ n) (hn' : n≤228) (hg : 2≤ g) (hg' : g<40)
    (hgn : g≤ n) (hcut : n<40 → 2≤ n-g) (hs : s< n)
    (hb : 2*(n-1-s)< n) (hdense : 34*(s-1)<31*(n-1)) :
    0< n-s ∧ n-s<115 ∧ lowerDim g (n-s)≤ n ∧ n≤ upperDim (n-s) := by
  dsimp [lowerDim,upperDim]
  omega

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

/-- Local array indices of the reference rectangles that can occur below
the moderate-dimension threshold. -/
def Active (g i : ℕ) : Prop :=
  g≤34 ∨ (g=35 ∧ i<21) ∨ (g=36 ∧ i<18) ∨ (g=37 ∧ i<17)

instance (g i : ℕ) : Decidable (Active g i) := by unfold Active; infer_instance

def moderateStart : ℕ → ℕ
  | 15 => 207 | 16 => 140 | 17 => 109 | 18 => 92 | 19 => 80 | 20 => 72
  | 21 => 66 | 22 => 61 | 23 => 57 | 24 => 54 | 25 => 52 | 26 => 50 | 27 => 48
  | 28 => 46 | 29 => 45 | 30 => 44 | 31 => 43 | 32 => 42 | 33 => 41
  | 34 | 35 | 36 | 37 | 38 | 39 => 40
  | _ => 229

def moderate_above {g n : ℕ} (hg : 15≤ g) (hg' : g<40) (hn : moderateStart g≤ n) :
    40≤ n ∧ (n+2)*g^(2*g)≤8*n*(g-1)^(2*g) := by
  let b := moderateStart g
  have h : 40≤ b ∧ (b+2)*g^(2*g)≤8*b*(g-1)^(2*g) := by
    dsimp [b]
    interval_cases g <;> decide +kernel
  have hs : g^(2*g) ≤ 8*(g-1)^(2*g) := by
    apply Nat.le_of_mul_le_mul_left (c:=b) _ (by omega)
    calc
      b*g^(2*g) ≤ (b+2)*g^(2*g) := by gcongr; omega
      _ ≤ _ := h.2
      _ = _ := by ring
  refine ⟨h.1.trans hn,?_⟩
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hn
  change n=b+j at hj
  subst n
  calc
    (b+j+2)*g^(2*g) = (b+2)*g^(2*g)+j*g^(2*g) := by ring
    _ ≤ 8*b*(g-1)^(2*g)+j*(8*(g-1)^(2*g)) := Nat.add_le_add h.2 (Nat.mul_le_mul_left j hs)
    _ = _ := by ring

def activeHigh (g k : ℕ) := min (upperDim k) (moderateStart g-1)

/-- Each 13-bit digit stores the local reference index and inclusive upper
dimension. Positivity distinguishes the final sentinel. The lower endpoint
is the first unassigned dimension. Every inferred value is checked again. -/
def checkPacked (g k hi : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, lo, _ => decide (hi< lo)
  | fuel+1, lo, code =>
    if hi< lo then true else
    let d := code%8192-1
    let idx := d/256
    let upper := d%256
    decide (code%8192≠0 ∧ Active g idx) && segmentOK g k ⟨idx,lo,upper⟩ &&
      checkPacked g k hi fuel (upper+1) (code/8192)

theorem selected_packed (g k hi fuel lo n code : ℕ)
    (hc : checkPacked g k hi fuel lo code=true) (hlo : lo≤ n) (hhi : n≤ hi) :
    ∃ i, i<(recordsFor g).size ∧ Active g i ∧ License n k g (recordAt g i) := by
  induction fuel generalizing lo code with
  | zero => have hh : hi< lo := of_decide_eq_true hc; omega
  | succ fuel ih =>
    have hlt : ¬hi< lo := by omega
    simp only [checkPacked,if_neg hlt,Bool.and_eq_true,decide_eq_true_eq] at hc
    let idx := (code%8192-1)/256
    let top := (code%8192-1)%256
    obtain ⟨⟨⟨_,ha⟩,hs⟩,ht⟩ := hc
    by_cases HH : n≤ top
    · have H := license_of_segment g k n ⟨idx,lo,top⟩ hs hlo HH
      exact ⟨idx,H.1,ha,H.2⟩
    · exact ih (top+1) (code/8192) ht (by omega)

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

def packed02 : Array ℕ := #[0,2061,14878215,8228927077888352262,8282971922818473992,68259947873850441687050,68665794258970207166476,69108529629187520192526,69514371510707658301456,69920217896377179594770,70362953266044803915796,70768799651714325209110,71174641533234463318040,586689551593076986239737882,590014245179978105047195676,593338901877895225818734622,596965790026211854500765728,600290483617616572935594018,603615140311029544323948580,607242028463849772633350182,610566722050751441196621864,610869064199631439275581482,610869211782592327852597292,610869322476568668637880366,610869433166041409795792944,610869580753506447823102002,610869691442979188981014580,610869802136955529766297654,610869949719916418343313464,610870060413892759128596538,610870171103366050042323004,610870318690830538246709310,610870429380303279404621888,610870576967767767609008194,610870687657240508766920772,610870798351217399308017734,610870945934178287885033544,5004255695897842718634238632010,5004256602666003414199858470988,5004257811702512501570191089742,5004258718470677700735438299216,5004259625275731884448477241426,5004260834275347483671390756948,5004261741080401667384429699158,5004262950080017266607343214680,5004263856848182465772590424154,5004264763653236649485629366364,5004265972652852248708542881886,5004266879457906432421581824096,5004267786226067128536957476962,5004268995262580719506917466212,5004269902030741415072537305190,5004270808835795598785576247400,5004272017835411198008489762922,5004272924640465381721528705132,5004274133640085484544069591150,5004275040445139668257108533360,5004275947213300363822728372338,5004277156249809451193060991092,5004278063017970146758680830070,5004278969823028834071347142776,610874045266436088115724410,610874155960412428901007484,610874266649885170058920062,610874414237349658263306368,610874524926822949177032834,610874672514287437381419140,610874783203760178539331718,65123537445128804319368,65123546453427704922250,65123559965875988709516,65123568974174889312398,65123582486073417285776,65123591494372384997522,65123605006270912970900,65123614015119569395862,65123627527018097369240,65123636535316997972122,65123650047215525945500,65123659055514426548382,65123672567962710335648,65123681576261610938530,65123695088160138911908,65123704096459039514790,65123717608357567488168,65123726617206223904938,65123740129104818987180,65123749137403719590062,65123762649302247563696,65123771657601148166578,65123780666449804583348,65123794178348332556726,6796606452515955128,6796607552161817018,6796608651807678908,6796610301209354686,6796611400855216576,6796612500501078466,6796613600214049220,6796615249615724998,6796616349261586888,6796617448907448778,6796618548553310668,6796619648199172558,688910142955984,688910277190098,688910411424212,688910545658326,688910679892440,688910814126554,66913559004,66913575390,66913599968,6070754,6070756]
def packed03 : Array ℕ := #[0,2061,14878215,8228927077888352262,8282971922818473992,68259947873850441687050,68665794258970207166476,69108529629187520192526,69514371510707658301456,69920217896377179594770,70362953266044803915796,70768799651714325209110,71174641533234463318040,586689551593076986239737882,590014245179978105047195676,593338901877895225818734622,596965790026211854500765728,600290483617616572935594018,603615140311029544323948580,607242028463849772633350182,610566722050751441196621864,610869064199631439275581482,610869211782592327852597292,610869322476568668637880366,610869433166041409795792944,610869580753506447823102002,610869691442979188981014580,610869802136955529766297654,610869949719916418343313464,610870060413892759128596538,610870171103366050042323004,610870318690830538246709310,610870429380303279404621888,610870576967767767609008194,610870687657240508766920772,610870798351217399308017734,610870945934178287885033544,5004255695897842718634238632010,5004256602666003414199858470988,5004257811702512501570191089742,5004258718470677700735438299216,5004259625275731884448477241426,5004260834275347483671390756948,5004261741080401667384429699158,5004262950080017266607343214680,5004263856848182465772590424154,5004264763653236649485629366364,5004265972652852248708542881886,5004266879457906432421581824096,5004267786226067128536957476962,5004268995262580719506917466212,5004269902030741415072537305190,5004270808835795598785576247400,5004272017835411198008489762922,5004272924640465381721528705132,5004274133640085484544069591150,5004275040445139668257108533360,5004275947213300363822728372338,5004277156249809451193060991092,5004278063017970146758680830070,5004278969823028834071347142776,610874045266436088115724410,610874155960412428901007484,610874266649885170058920062,610874414237349658263306368,610874524926822949177032834,610874672514287437381419140,610874783203760178539331718,65123537445128804319368,65123546453427704922250,65123559965875988709516,65123568974174889312398,65123582486073417285776,65123591494372384997522,65123605006270912970900,65123614015119569395862,65123627527018097369240,65123636535316997972122,65123650047215525945500,65123659055514426548382,65123672567962710335648,65123681576261610938530,65123695088160138911908,65123704096459039514790,65123717608357567488168,65123726617206223904938,65123740129104818987180,65123749137403719590062,65123762649302247563696,65123771657601148166578,65123780666449804583348,65123794178348332556726,6796606452515955128,6796607552161817018,6796608651807678908,6796610301209354686,6796611400855216576,6796612500501078466,6796613600214049220,6796615249615724998,6796616349261586888,6796617448907448778,6796618548553310668,6796619648199172558,688910142955984,688910277190098,688910411424212,688910545658326,688910679892440,688910814126554,66913559004,66913575390,66913599968,6070754,6070756]
def packed04 : Array ℕ := #[0,1293,1048,441489018650631,448086289760265,454133805064204,460181387468814,466778658586640,472826173882386,478873756295188,485471027404823,491518542708761,497566125113371,504163396231197,510210978635807,516258493939746,522855765049380,528903347462182,534950862757928,541548133875754,547595716280365,548145673445423,548145874788401,548146143248435,548146344591413,548146613051448,548146814394426,548147015745596,548147284197438,548147485548608,548147686891587,548147955351621,548148156694599,548148358045769,548148626497611,548148827848782,548149096300624,548149297651794,548149498994772,548149767454806,548149968797785,548150170148955,548150438600797,548150639943775,548150841294945,548151109746788,548151311097958,548151579549800,548151780900970,548151982243948,548152250703983,548152452046961,548152653398131,548152921849973,548153123201143,548153324544122,548153593004156,548153794347134,548153995698304,548154264150146,548154465501317,548154733953159,548154935304329,548155136647307,548155405107341,548155606450320,548155807801490,548156076253332,49731158166,49731174552,49731199131,49731215517,49731240095,49731256481,49731281059,49731297446,49731322024,49731338410,49731362988,49731379374,49731403953,49731420339,49731444917,49731461303,49731477689,49731502268,49731518654,49731543232,49731559618,49731584196,49731600583,49731625161,3973323,3973325,3973327,3973330,3973332,3973334,3973336,3973338,3973340,3973343,3973345,3973347,229,229,229,229,229,229,229,229,229,229,229]
def packed05 : Array ℕ := #[0,1293,1048,53892702472,448086289760264,55436255501,56174485775,56979816722,57718038804,58456269079,59261600025,59999822108,60738052382,61543383329,62281613603,63019835686,63825166632,64563396907,65301618989,66106949936,66845180210,66912313653,66912338231,66912371002,66912395580,66912428351,66912452929,66912477508,66912510278,66912534857,66912559435,66912592206,66912616784,66912641363,66912674133,66912698712,66912731482,66912756061,66912780639,66912813410,66912837988,66912862567,66912895337,66912919916,66912944494,66912977264,66913001843,66913034613,66913059192,66913083770,66913116541,66913141119,66913165698,66913198468,66913223047,66913247625,66913280396,66913304974,66913337745,66913362323,66913386902,66913419672,66913444251,66913468829,66913501600,66913526178,66913550757,66913583527,6070698,6070700,6070703,6070705,6070708,6070710,6070713,6070715,6070718,6070720,6070723,6070725,6070728,6070730,6070733,6070735,6070738,6070740,6070742,6070745,6070747,6070750,6070752,6070755,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485]
def packed06 : Array ℕ := #[0,1293,1048,6578699,448086289760265,454133805064202,56174485775,56979816722,57718038804,58456269079,59261600025,59999830300,60738052382,61543383329,62281613603,63019835686,63825166632,64563396907,65301618989,66106949936,66845180210,66912313653,66912346423,66912371002,66912395580,66912428351,66912452929,66912477508,66912510278,66912534857,66912559435,66912592206,66912616784,66912641363,66912674133,66912698712,66912731482,66912756061,66912780639,66912813410,66912837988,66912862567,66912895337,66912919916,66912944494,66912977264,66913001843,66913034613,66913059192,66913083770,66913116541,66913141119,66913165698,66913198468,66913223047,66913247625,66913280396,66913304974,66913337745,66913362323,66913386902,66913419672,66913444251,66913468829,66913501600,66913526178,66913550757,66913583527,6070698,6070700,6070703,6070705,6070708,6070710,6070713,6070715,6070718,6070720,6070723,6070725,6070728,6070730,6070733,6070735,6070738,6070740,6070743,6070745,6070748,6070750,6070752,6070755,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485]
def packed07 : Array ℕ := #[0,1293,1048,6578699,54698033418,454133805064202,56174485775,56979816722,57718038804,58456269079,59261600025,59999830300,60738052382,61543383329,62281613603,63019835686,63825166632,64563396907,65301618989,66106949936,66845180210,66912313653,66912346423,66912371002,66912395580,66912428351,66912452929,66912477508,66912510278,66912534857,66912559435,66912592206,66912616784,66912641363,66912674133,66912698712,66912731482,66912756061,66912780639,66912813410,66912837988,66912862567,66912895337,66912919916,66912944494,66912977264,66913001843,66913034613,66913059192,66913083770,66913116541,66913141119,66913165698,66913198468,66913223047,66913247625,66913280396,66913304974,66913337745,66913362323,66913386902,66913419672,66913444251,66913468829,66913501600,66913526178,66913550757,66913583527,6070698,6070700,6070703,6070705,6070708,6070710,6070713,6070715,6070718,6070720,6070723,6070725,6070728,6070730,6070733,6070735,6070738,6070740,6070743,6070745,6070748,6070750,6070752,6070755,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485]
def packed08 : Array ℕ := #[0,1293,1048,803,4579598,38254288907,38992519180,4858136,4948251,5038367,5136674,5226789,5316905,5415212,5505328,5595443,5693750,5783866,5873981,5972288,6062404,6070599,6070602,6070606,6070609,6070612,6070616,6070619,6070623,6070626,6070629,6070633,6070636,6070639,6070643,6070646,6070649,6070653,6070656,6070660,6070663,6070666,6070670,6070673,6070676,6070680,6070683,6070686,6070690,6070693,6070696,6070700,6070703,6070707,6070710,6070713,6070717,6070720,6070723,6070727,6070730,6070733,6070737,6070740,6070743,6070747,6070750,6070754,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485,485]
def packed09 : Array ℕ := #[0,1549,1304,1059,6677006,55436255500,460181387452428,56979816718,7045659,7135775,7234082,7324197,7414313,7512620,7602736,7692851,7791158,7881274,7971389,8069696,8159812,8168007,8168010,8168014,8168017,8168021,8168024,8168027,8168031,8168034,8168037,8168041,8168044,8168047,8168051,8168054,8168057,8168061,8168064,8168068,8168071,8168074,8168078,8168081,8168084,8168088,8168091,8168094,8168098,8168101,8168104,8168108,8168111,8168115,8168118,8168121,8168125,8168128,8168131,8168135,8168138,8168141,8168145,8168148,8168152,8168155,8168158,8168162,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741]
def packed10 : Array ℕ := #[0,1549,1304,1059,6677006,55436255501,460181387460621,466778658562062,57718038800,7135775,7234082,7324197,7414313,7512620,7602736,7692851,7791158,7881274,7971389,8069696,8159812,8168007,8168010,8168014,8168017,8168021,8168024,8168027,8168031,8168034,8168037,8168041,8168044,8168047,8168051,8168054,8168057,8168061,8168064,8168068,8168071,8168074,8168078,8168081,8168084,8168088,8168091,8168094,8168098,8168101,8168105,8168108,8168111,8168115,8168118,8168121,8168125,8168128,8168131,8168135,8168138,8168142,8168145,8168148,8168152,8168155,8168158,8168162,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741]
def packed11 : Array ℕ := #[0,0,1304,1059,815,124164121102,1023200062464270,8436099756570304526,1035844848853264,127184134674,15623714,15713829,15803945,15902252,15992367,16082483,16180790,16270906,16361021,16459328,16549444,16557639,16557642,16557646,16557649,16557652,16557656,16557659,16557662,16557666,16557669,16557673,16557676,16557679,16557683,16557686,16557689,16557693,16557696,16557699,16557703,16557706,16557709,16557713,16557716,16557719,16557723,16557726,16557730,16557733,16557736,16557740,16557743,16557746,16557750,16557753,16557756,16557760,16557763,16557766,16557770,16557773,16557777,16557780,16557783,16557787,16557790,16557793,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765,1765]
def packed12 : Array ℕ := #[0,0,1560,1315,1071,6767121,56174485775,466778658570255,472826173857808,58456269074,7234082,7324197,7414313,7512620,7602735,7692851,7791158,7881274,7971389,8069696,8159812,8168007,8168010,8168014,8168017,8168020,8168024,8168027,8168030,8168034,8168037,8168041,8168044,8168047,8168051,8168054,8168057,8168061,8168064,8168067,8168071,8168074,8168077,8168081,8168084,8168087,8168091,8168094,8168098,8168101,8168104,8168108,8168111,8168114,8168118,8168121,8168124,8168128,8168131,8168134,8168138,8168141,8168145,8168148,8168151,8168155,8168158,8168161,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741,741]
def packed13 : Array ℕ := #[0,0,1816,1571,1327,8864529,73356452368,607533328900368,5026454275587448848,619628426584338,76443566612,9421605,9511721,9610028,9700144,9790259,9888566,9978682,10068797,10167104,10257220,10265415,10265418,10265422,10265425,10265428,10265432,10265435,10265438,10265442,10265445,10265449,10265452,10265455,10265459,10265462,10265465,10265469,10265472,10265475,10265479,10265482,10265485,10265489,10265492,10265496,10265499,10265502,10265506,10265509,10265512,10265516,10265519,10265522,10265526,10265529,10265532,10265536,10265539,10265543,10265546,10265549,10265553,10265556,10265559,10265563,10265566,10265569,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997]
def packed14 : Array ℕ := #[0,0,1816,1571,1327,8864529,73356452369,607533328908561,5026454275654565905,5075996070646013970,626225697693972,77181788694,9511721,9610028,9700144,9790259,9888566,9978682,10068797,10167104,10257220,10265415,10265418,10265422,10265425,10265428,10265432,10265435,10265439,10265442,10265445,10265449,10265452,10265455,10265459,10265462,10265465,10265469,10265472,10265475,10265479,10265482,10265486,10265489,10265492,10265496,10265499,10265502,10265506,10265509,10265512,10265516,10265519,10265522,10265526,10265529,10265533,10265536,10265539,10265543,10265546,10265549,10265553,10265556,10265559,10265563,10265566,10265570,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997,997]
def packed15 : Array ℕ := #[0,0,1816,1571,1327,1082,159266284306,1311306672136722,10791765503379661074,88811989388256126066706,10895352143234113812,1336046556209686,163829850904,20097068,20187183,20277299,20375606,20465721,20555837,20572224,20572228,20572231,20572234,20572238,20572241,20572244,20572248,20572251,20572254,20572258,20572261,20572264,20572268,20572271,20572274,20572278,20572281,20572284,20572288,20572291,20572295,20572298,20572301,20572305,20572308,20572311,20572315,20572318,20572321,20572325,20572328,20572331,20572335,20572338,20572341,20572345,20572348,20572352,20572355,20572358,20572362,20572365,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255,2255]
def packed16 : Array ℕ := #[0,0,1816,1571,1327,1082,159266284307,1311306672144915,10791765503446778131,88811989388805948997651,89254724757923683278868,10944893388536865046,1342094138614296,164031202074,20023343,20023347,20023350,20023354,20023357,20023360,20023364,20023367,20023370,20023374,20023377,20023380,20023384,20023387,20023390,20023394,20023397,20023400,20023404,20023407,20023411,20023414,20023417,20023421,20023424,20023427,20023431,20023434,2188,2188,2188,2188,2188,2188,2188,2188,2188,2188,2188,2188,2188,2188,2188,2188,2188,2188,2188,2188,2188,2188,2188,2188,2188,2188,2188,2188,2188]
def packed17 : Array ℕ := #[0,0,2328,2083,1839,1594,11052053,91343749908,754335514534420,6229058330057416980,51249820280063579562004,6256083226490757398,763682302927384,93222961946,11379759,11379763,11379766,11379770,11379773,11379776,11379780,11379783,11379786,11379790,11379793,11379796,11379800,11379803,11379806,11379810,11379813,11379816,11379820,1133,1133,1133,1133,1133,1133,1133,1133,1133,1133,1133,1133,1133,1133,1133,1133,1133,1133,1133,1133,1133,1133]
def packed18 : Array ℕ := #[0,0,2072,1827,1583,1338,1093,177253581589,1458108855665173,11944829944699470101,97852060418326764109845,97852073929675469152278,11944835442458960152,1458109996556826,177991967516,21727539,21727542,21727545,21727549,21727552,21727555,21727559,21727562,21727565,21727569,21727572,21727575,21727579,2396,2396,2396,2396,2396,2396,2396,2396,2396,2396,2396,2396,2396,2396,2396,2396,2396,2396,2396]
def packed19 : Array ℕ := #[0,0,2328,2083,1839,1594,1349,194368439318,1592266456228630,13043849008515310102,106855224589106125398294,875358110518925970970435606,106855256115403162853656,13043856155609358874,1592267798455068,194368660510,23726646,23726649,23726653,23726656,23726659,23726663,23726666,23726669,2640,2640,2640,2640,2640,2640,2640,2640,2640,2640,2640,2640,2640,2640,2640,2640,2640]
def packed20 : Array ℕ := #[0,0,2328,2083,1839,1594,1349,193831568407,1587868409725719,13007820211563463191,106560076684476595503383,872940258884200862071324695,872940406462657601198039064,106560121722122338001178,13007829007992070684,1587870020395806,193831814176,23661113,23661117,23661120,23661123,23661127,2632,2632,2632,2632,2632,2632,2632,2632,2632,2632,2632,2632,2632,2632,2632]
def packed21 : Array ℕ := #[0,0,2584,2339,2095,1850,1602,25707800,2006833894204440,16439985460413145880,134676374403053196091928,1103268969794780374092685592,9037980609521558431493324480536,1103269228058205704927011098,134676432952047643632156,16439996455932125982,2006835706209312,244975086370,29904189,29904192,3394,3394,3394,3394,3394,3394,3394,3394,3394,3394,3394,3394,3394,3394]
def packed22 : Array ℕ := #[0,0,0,2339,2095,1850,1597,1341,193093395481,1581821364224793,12958282265064063513,106154261826753513341209,869615860463221520417898521,869615971148190112125509658,106154306864399255839004,12958291611248484894,1581822907786016,193093641250,2621,2621,2621,2621,2621,2621,2621,2621,2621,2621,2621,2621,2621]
def packed23 : Array ℕ := #[0,0,0,2595,2351,2105,1849,1593,210006926618,1720377011299354,14093330125898867482,115452573902712227455514,945787632989475306442285338,7747893196181044413643951923226,945787854359412489857507612,115452636955306302366238,14093341121417847584,192814539810,23536932,2873,2873,2873,2873,2873,2873,2873,2873,2873,2873]
def packed24 : Array ℕ := #[0,0,0,2595,2351,2102,1846,1590,25609499,1718727743865883,14079819327083873051,115341893438819793076763,944880938629268484011557147,7740465555982230124291426582555,7740466462713492827560177016860,944881307577662406553493790,12926053930456326688,1577887509799714,192613229604,23512358,2870,2870,2870,2870,2870,2870,2870,2870]
def packed25 : Array ℕ := #[0,0,0,2851,2607,2356,2100,1844,27690524,2139892251600156,17529998974443037724,143605765109986070078236,1176418575359462625207624220,9637221876075980528969608044828,78948129036756936558496632661057564,9637223991769960839164402589982,134158720814657629856288,16376797524268442402,1999120858653732,244033316134,29789224,3636,3636,3636,3636,3636,3636]
def packed26 : Array ℕ := #[0,0,0,2851,2607,2354,2098,1842,1586,226719163677,1857283590177821,15214868820071269149,124640223388972169282077,1021052820687428602466386205,8364465613802677814673386225693,943615121911380723653402654,115187397315597292544288,14060962136199553570,1716426109133604,209524679718,25576744,3122,3122,3122,3122,3122]
def packed27 : Array ℕ := #[0,0,0,3107,2863,2608,2352,2096,1840,243766912542,1996938748880158,16358923880160814110,134012322441225721602846,1097829056123489703078126110,8993416534494890350884759527710,8359046301621698328037341519902,1020391431138922268553650464,124559505375599922536994,15205018295867843364,1856081402061862,226572444968,27657770,3376,3376,3376]
def packed28 : Array ℕ := #[0,0,0,3107,2862,2606,2350,2094,1838,29738527,2277348588389663,18656041285422679071,152830303721531291992863,1251985995665241083132248607,1174595549372555366492274975,9622287042728326458258879676447,9622287344996679354213042757664,1174595660066532257100488994,143383263789614813717028,17502840367891145510,2136577260463144,260812662058,31837484,3886]
def packed29 : Array ℕ := #[0,0,0,3363,3117,2861,2605,2349,2093,31827744,2417553502905888,19804599945139594528,162239296261932263416864,1329064462556205841037665056,1251674053157008271816794656,10253714145730564658677344903456,83998428758007132607541313410441248,10253714750267270450585671065890,1251674200748977459294413348,152792265337764862812966,18651400127186805800,2276782309205290,29730348]
def packed30 : Array ℕ := #[0,0,0,3363,3116,2860,2604,2348,2092,31819553,295040206369,19800096345579341089,162202402774334667244577,152755349328870192202529,1251371858600096911392522785,10251238567920346794081709736225,83978148824585827860773870120484897,83978151300768174784430374081814562,10251239474725405481944198979876,1251372043090058395739546150,16339927601256932136,106042844202,1324]
def packed31 : Array ℕ := #[0,0,0,3619,3371,3115,2859,2603,2347,2091,33908514,2275699509716514,18642532032932242722,17488482961969144866,143265656928600685044514,1173632298457089108754063906,9614396091228826874867454599458,78761135255528896682570692040089634,9614396695765532666775780761892,67706658157024885662246,868153156772648,10839082]
def packed32 : Array ℕ := #[0,0,0,3619,3370,3114,2858,2602,2346,2090,33900323,2556659107137059,20944153055001347363,19790948821285241891,162127457248118151873315,1328148166674576197015601699,10880190083666481101905972199715,9611843132720267646006070640675,476969976928087643433246756,5954344251554062630,71544676904,810]
def packed33 : Array ℕ := #[0,0,0,0,3625,3369,3113,2857,2601,2345,33892388,312020870948,20939649455443191332,19786445788662768932,162090568404874853393444,143191878960604747440932,67632862172431146852900,58186976144432579256612,48741090116434011660324,585544170266918,6627880]
def packed34 : Array ℕ := #[0,0,0,0,3624,3368,3112,2856,2600,2344,33884197,311953770277,2414787864872485,2133175447110949,1007258358301733,866503687979813,725749017657893,584994347335973,444239677014053,37046509606,296]
def packed35 : Array ℕ := #[0,0,0,0,3880,3624,3368,3112,2856,2600,38078758,346317711398,329135744806,277577262630,122956342566,105774375974,88592409382,71410442790,54228476198,37046509606,296]
def packed36 : Array ℕ := #[0,0,0,0,3880,3624,3368,3112,2856,2600,2344,35981351,33883943,15009319,12911911,10814503,8717095,6619687,4522279,2424871,40]
def packed37 : Array ℕ := #[0,0,0,0,4136,3880,3624,3368,3112,2856,2600,2344,2088,1832,1576,1320,1064,808,552,296,40]
def packed38 : Array ℕ := #[]
def packed39 : Array ℕ := #[]

def packedFor : ℕ → Array ℕ
  | 2 => packed02
  | 3 => packed03
  | 4 => packed04
  | 5 => packed05
  | 6 => packed06
  | 7 => packed07
  | 8 => packed08
  | 9 => packed09
  | 10 => packed10
  | 11 => packed11
  | 12 => packed12
  | 13 => packed13
  | 14 => packed14
  | 15 => packed15
  | 16 => packed16
  | 17 => packed17
  | 18 => packed18
  | 19 => packed19
  | 20 => packed20
  | 21 => packed21
  | 22 => packed22
  | 23 => packed23
  | 24 => packed24
  | 25 => packed25
  | 26 => packed26
  | 27 => packed27
  | 28 => packed28
  | 29 => packed29
  | 30 => packed30
  | 31 => packed31
  | 32 => packed32
  | 33 => packed33
  | 34 => packed34
  | 35 => packed35
  | 36 => packed36
  | 37 => packed37
  | 38 => packed38
  | 39 => packed39
  | _ => #[]

def rowOK (g k : ℕ) : Bool :=
  if activeHigh g k< lowerDim g k then true else
    checkPacked g k (activeHigh g k) 13 (lowerDim g k) ((packedFor g)[k]?.getD 0)

def activeChunk (g j : ℕ) := (List.range 4).all fun t =>
  if 4*j+t<115 then rowOK g (4*j+t) else true

theorem row_of_chunks {g k : ℕ} (hk : k<115) (hs : ∀ j<29, activeChunk g j=true) :
    rowOK g k=true := by
  have h := List.all_eq_true.mp (hs (k/4) (by omega)) (k%4) (List.mem_range.mpr (by omega))
  simpa only [Nat.div_add_mod,if_pos hk] using h

theorem selected_of_row {g k n : ℕ} (hr : rowOK g k=true)
    (hl : lowerDim g k≤ n) (hh : n≤ activeHigh g k) :
    ∃ i, i<(recordsFor g).size ∧ Active g i ∧ License n k g (recordAt g i) := by
  rw [rowOK,if_neg (by omega)] at hr
  exact selected_packed _ _ _ _ _ _ _ hr hl hh

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid
open MO121687.TopBox

def CapOK (g U V : ℕ) : Prop :=
  ∀ d, 2 ≤ d → d ≤ 3*g → ∀ u ≤ g, ∀ v ≤ g,
    U < u ∨ V < v → 0 ≤ gap g d u v

def capCheck (g d U V : ℕ) : Bool :=
  (List.range (g+1)).all fun u => (List.range (g+1)).all fun v =>
    if U< u ∨ V< v then decide (0 ≤ cachedGap g d u v) else true

def pointCheck (g d a c h w : ℕ) : Bool :=
  (List.range h).all fun i => (List.range w).all fun j =>
    decide (0 ≤ cachedGap g d (a+i) (c+j))

theorem capCheck_sound {g d U V : ℕ} (h : capCheck g d U V = true) :
    ∀ u ≤ g, ∀ v ≤ g, U < u ∨ V < v → 0 ≤ gap g d u v := by
  intro u hu v hv hor
  have hr := List.all_eq_true.mp h u (List.mem_range.mpr (by omega))
  have hh := List.all_eq_true.mp hr v (List.mem_range.mpr (by omega))
  simpa [hor,cachedGap_eq] using hh

theorem pointCheck_sound {g d a c h w : ℕ} (hp : pointCheck g d a c h w = true) :
    ∀ i < h, ∀ j < w, 0 ≤ gap g d (a+i) (c+j) := by
  intro i hi j hj
  have hr := List.all_eq_true.mp hp i (List.mem_range.mpr hi)
  have hx := List.all_eq_true.mp hr j (List.mem_range.mpr hj)
  simpa [cachedGap_eq] using hx

def coreCheck (r : Record) (d : ℕ) : Bool :=
  if r.pointwise then pointCheck r.g d r.a r.c r.h r.w
  else certGap r.g d r.a r.c r.h r.w r.us r.vs

def CoreResult (r : Record) : Prop :=
  CapOK r.g r.capU r.capV ∧ ∀ d, 2 ≤ d → d ≤ 3*r.g → coreCheck r d = true

/-- CoreResult closes a component from the licensed support bounds and two
likelihood-ratio slice tests supplied by finite parameter coverage. -/
theorem cert_of_core_result {n s b : ℕ} {r : Record}
    (hs : s ≤ n) (hb : b ≤ n) (hg0 : 0< r.g) (hg : r.g ≤ n)
    (hh : 0< r.h) (hw : 0< r.w) (ha : r.a+r.h ≤ r.g+1) (hc : r.c+r.w ≤ r.g+1)
    (hal : r.a ≤ r.g-(n-s)) (hcl : r.c ≤ r.g-(n-b))
    (hau : min r.g s < r.a+r.h ∨ r.capU < r.a+r.h)
    (hcu : min r.g b < r.c+r.w ∨ r.capV < r.c+r.w)
    (hslices : r.pointwise = false →
      SliceOK n s r.g r.a r.h r.us ∧ SliceOK n b r.g r.c r.w r.vs)
    (hres : CoreResult r) :
    MO121687.Full.ComponentCertificate (n-r.g) r.g 0 s b := by
  apply qZero_cert_of_hyper hs hb hg0 hg
  intro d hd hdeg
  have hcap := hres.1 d hd hdeg
  have hx := hres.2 d hd hdeg
  cases hpoint : r.pointwise with
  | false =>
    obtain ⟨hu,hv⟩ := hslices hpoint
    apply core_raw_of_check hh hw ha hc hal hcl hau hcu hcap hu hv
    simpa [coreCheck,hpoint] using hx
  | true =>
    apply core_raw_pointwise hh hw ha hc hal hcl hau hcu hcap
    apply pointCheck_sound
    simpa [coreCheck,hpoint] using hx

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid
open MO121687.Full

theorem component_of_license {n k g s : ℕ} {r : Record} (hs : s< n)
    (hk : k=n-s) (hb : 2*k-2≤ n) (hg : 0< g) (hgn : g≤ n)
    (hl : License n k g r) (hc : CoreResult r) :
    ComponentCertificate (n-g) g 0 s (2*k-2) := by
  obtain ⟨hgroup,hH,hW,ha,hc',hlu,hlv,hhu,hhv,hR⟩ := hl
  subst g
  have hs' : n-k=s := by omega
  rw [hs'] at hhu hR
  exact cert_of_core_result hs.le hb hg hgn hH hW ha hc' (by simpa only [hk] using hlu)
    hlv hhu hhv hR hc

/-- The remaining finite-grid child follows from only its licensed record
cores. Dimensions at and above moderateStart are excluded by its hypotheses. -/
theorem finiteMiddle_of_active
    (rows : ∀ g, 2≤ g → g<40 → ∀ j<29, activeChunk g j=true)
    (cores : ∀ g i, i<(recordsFor g).size → Active g i → CoreResult (recordAt g i)) :
    FiniteMiddleGrids := by
  intro e g n s hn hn' he hcut hg hg' hs hq hdense hnot
  have hbefore : n< moderateStart g := by
    by_contra! h
    by_cases h15 : 15≤ g
    · obtain ⟨h40,H⟩ := moderate_above h15 hg' h
      exact (Nat.not_lt_of_ge H) (hnot h15 h40)
    · have hc : moderateStart g=229 := by interval_cases g <;> rfl
      omega
  let k := n-s
  have hbase : n*baseline n s+singletons n s=baseSlots n s := Nat.div_add_mod _ _
  rw [hq,mul_zero,zero_add] at hbase
  have hbound : singletons n s< n := Nat.mod_lt _ (by omega)
  have hb : singletons n s=2*k-2 := by dsimp [baseSlots,k] at hbase ⊢; omega
  have hcut' : n<40 → 2≤ n-g := fun h => by have := hcut h; omega
  have H := dimension_bounds n g s hn hn' hg hg' (by omega) hcut' hs
    (show 2*(n-1-s)< n by change baseSlots n s< n; rwa [←hbase]) hdense
  have hhi : n≤ activeHigh g k := le_min H.2.2.2 (by omega)
  have hr := row_of_chunks H.2.1 (rows g hg hg')
  obtain ⟨i,hi,ha,hlic⟩ := selected_of_row hr H.2.2.1 hhi
  rw [show e=n-g by omega,hb]
  exact component_of_license hs rfl (by omega) (by omega) (by omega) hlic (cores g i hi ha)

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid
open MO121687.TopBox

/-- A list fold for the finite adjacent-ratio tests. -/
def sliceTest (n s g a h : ℕ) (r : Array ℕ) : Bool :=
  (List.range h).all (fun j => decide (0< MO121687.TopBox.weight r j)) &&
    (List.range (h-1)).all fun j =>
      let i := a+j
      decide (g-i≤ n-s → MO121687.TopBox.weight r (j+1)*((i+1)*(n-s-(g-i)+1)) ≤
        MO121687.TopBox.weight r j*((s-i)*(g-i)))

theorem sliceTest_true {n s g a h : ℕ} {r : Array ℕ} :
    sliceTest n s g a h r=true ↔ SliceOK n s g a h r := by
  simp only [sliceTest,SliceOK,Bool.and_eq_true,List.all_eq_true,List.mem_range,Finset.mem_range,decide_eq_true_eq]

def testSegment (g k : ℕ) (seg : Segment) : Bool :=
  let r := recordAt g seg.idx
  let L := seg.low
  let H := seg.high
  let b := 2*k-2
  decide (seg.idx<(recordsFor g).size ∧ r.g=g ∧ L≤ H ∧ k≤ L ∧ b≤ L ∧
    0< r.h ∧ 0< r.w ∧ r.a+r.h≤ g+1 ∧ r.c+r.w≤ g+1 ∧
    r.a≤ g-k ∧ r.c≤ g-(H-b) ∧ (min g (H-k)< r.a+r.h ∨ r.capU< r.a+r.h) ∧
    (min g b< r.c+r.w ∨ r.capV< r.c+r.w)) &&
    (r.pointwise || (sliceTest L (L-k) g r.a r.h r.us && sliceTest H b g r.c r.w r.vs))

theorem testSegment_eq (g k : ℕ) (seg : Segment) : testSegment g k seg=segmentOK g k seg := by
  apply Bool.eq_iff_iff.mpr
  cases h : (recordAt g seg.idx).pointwise <;>
    simp [testSegment,segmentOK,h,sliceTest_true,and_assoc]

def testPacked (g k hi : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, lo, _ => decide (hi< lo)
  | fuel+1, lo, code =>
    if hi< lo then true else
    let d := code%8192-1
    let idx := d/256
    let upper := d%256
    decide (code%8192≠0 ∧ Active g idx) && testSegment g k ⟨idx,lo,upper⟩ &&
      testPacked g k hi fuel (upper+1) (code/8192)

theorem testPacked_eq (g k hi fuel lo code : ℕ) :
    testPacked g k hi fuel lo code=checkPacked g k hi fuel lo code := by
  induction fuel generalizing lo code with
  | zero => rfl
  | succ fuel ih => simp only [testPacked,checkPacked,testSegment_eq,ih]

def testRow (g k : ℕ) : Bool :=
  if activeHigh g k< lowerDim g k then true else
    testPacked g k (activeHigh g k) 13 (lowerDim g k) ((packedFor g)[k]?.getD 0)

def testChunk (g j : ℕ) := (List.range 4).all fun t =>
  if 4*j+t<115 then testRow g (4*j+t) else true

theorem testChunk_eq (g j : ℕ) : testChunk g j=activeChunk g j := by
  simp only [testChunk,activeChunk,testRow,rowOK,testPacked_eq]

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_2 (j : ℕ) (hj : j<29) : activeChunk 2 j=true := by
  rw [←testChunk_eq]
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_3 (j : ℕ) (hj : j<29) : activeChunk 3 j=true := by
  rw [←testChunk_eq]
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_4 (j : ℕ) (hj : j<29) : activeChunk 4 j=true := by
  rw [←testChunk_eq]
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_5 (j : ℕ) (hj : j<29) : activeChunk 5 j=true := by
  rw [←testChunk_eq]
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_6 (j : ℕ) (hj : j<29) : activeChunk 6 j=true := by
  rw [←testChunk_eq]
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_7 (j : ℕ) (hj : j<29) : activeChunk 7 j=true := by
  rw [←testChunk_eq]
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_8 (j : ℕ) (hj : j<29) : activeChunk 8 j=true := by
  rw [←testChunk_eq]
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_9 (j : ℕ) (hj : j<29) : activeChunk 9 j=true := by
  rw [←testChunk_eq]
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_10 (j : ℕ) (hj : j<29) : activeChunk 10 j=true := by
  rw [←testChunk_eq]
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_11 (j : ℕ) (hj : j<29) : activeChunk 11 j=true := by
  rw [←testChunk_eq]
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_12 (j : ℕ) (hj : j<29) : activeChunk 12 j=true := by
  rw [←testChunk_eq]
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_13 (j : ℕ) (hj : j<29) : activeChunk 13 j=true := by
  rw [←testChunk_eq]
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_14 (j : ℕ) (hj : j<29) : activeChunk 14 j=true := by
  rw [←testChunk_eq]
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_15 (j : ℕ) (hj : j<29) : activeChunk 15 j=true := by
  rw [←testChunk_eq]
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_16 (j : ℕ) (hj : j<29) : activeChunk 16 j=true := by
  rw [←testChunk_eq]
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_17 (j : ℕ) (hj : j<29) : activeChunk 17 j=true := by
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_18 (j : ℕ) (hj : j<29) : activeChunk 18 j=true := by
  rw [←testChunk_eq]
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_19 (j : ℕ) (hj : j<29) : activeChunk 19 j=true := by
  rw [←testChunk_eq]
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_20 (j : ℕ) (hj : j<29) : activeChunk 20 j=true := by
  rw [←testChunk_eq]
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_21 (j : ℕ) (hj : j<29) : activeChunk 21 j=true := by
  rw [←testChunk_eq]
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_22 (j : ℕ) (hj : j<29) : activeChunk 22 j=true := by
  rw [←testChunk_eq]
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_23 (j : ℕ) (hj : j<29) : activeChunk 23 j=true := by
  rw [←testChunk_eq]
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_24 (j : ℕ) (hj : j<29) : activeChunk 24 j=true := by
  rw [←testChunk_eq]
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_25 (j : ℕ) (hj : j<29) : activeChunk 25 j=true := by
  rw [←testChunk_eq]
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_26 (j : ℕ) (hj : j<29) : activeChunk 26 j=true := by
  rw [←testChunk_eq]
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_27 (j : ℕ) (hj : j<29) : activeChunk 27 j=true := by
  rw [←testChunk_eq]
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_28 (j : ℕ) (hj : j<29) : activeChunk 28 j=true := by
  rw [←testChunk_eq]
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_29 (j : ℕ) (hj : j<29) : activeChunk 29 j=true := by
  rw [←testChunk_eq]
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_30 (j : ℕ) (hj : j<29) : activeChunk 30 j=true := by
  rw [←testChunk_eq]
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_31 (j : ℕ) (hj : j<29) : activeChunk 31 j=true := by
  rw [←testChunk_eq]
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_32 (j : ℕ) (hj : j<29) : activeChunk 32 j=true := by
  rw [←testChunk_eq]
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_33 (j : ℕ) (hj : j<29) : activeChunk 33 j=true := by
  rw [←testChunk_eq]
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_34 (j : ℕ) (hj : j<29) : activeChunk 34 j=true := by
  rw [←testChunk_eq]
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_35 (j : ℕ) (hj : j<29) : activeChunk 35 j=true := by
  rw [←testChunk_eq]
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_36 (j : ℕ) (hj : j<29) : activeChunk 36 j=true := by
  rw [←testChunk_eq]
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_37 (j : ℕ) (hj : j<29) : activeChunk 37 j=true := by
  rw [←testChunk_eq]
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_38 (j : ℕ) (hj : j<29) : activeChunk 38 j=true := by
  rw [←testChunk_eq]
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def active_39 (j : ℕ) (hj : j<29) : activeChunk 39 j=true := by
  rw [←testChunk_eq]
  interval_cases j <;> decide +kernel

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

theorem active_coverage (g : ℕ) (hg : 2≤ g) (hg' : g<40) : ∀ j<29, activeChunk g j=true := by
  interval_cases g
  · exact active_2
  · exact active_3
  · exact active_4
  · exact active_5
  · exact active_6
  · exact active_7
  · exact active_8
  · exact active_9
  · exact active_10
  · exact active_11
  · exact active_12
  · exact active_13
  · exact active_14
  · exact active_15
  · exact active_16
  · exact active_17
  · exact active_18
  · exact active_19
  · exact active_20
  · exact active_21
  · exact active_22
  · exact active_23
  · exact active_24
  · exact active_25
  · exact active_26
  · exact active_27
  · exact active_28
  · exact active_29
  · exact active_30
  · exact active_31
  · exact active_32
  · exact active_33
  · exact active_34
  · exact active_35
  · exact active_36
  · exact active_37
  · exact active_38
  · exact active_39

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid

theorem finite_of_cores
    (cores : ∀ g i, i<(recordsFor g).size → Active g i → CoreResult (recordAt g i)) :
    MO121687.Full.FiniteMiddleGrids :=
  finiteMiddle_of_active active_coverage cores

end MO121687.FiniteGrid

end

section


namespace MO121687.Full
open Finset MvPolynomial

def weight (w : Array ℕ) (i j : ℕ) : ℕ := w[5*i+j]?.getD 0

noncomputable def monThree {σ : Type*} (n : ℕ) (a b c : Poly σ) (i j : ℕ) :=
  a^i*b^j*c^(2*n-2-i-j)

noncomputable def weightedThree {σ : Type*} (n : ℕ) (w : Array ℕ) (a b c : Poly σ) :=
  ∑ i ∈ range 5, ∑ j ∈ range 5, C (weight w i j:ℚ)*monThree n a b c i j

abbrev Bits := ℕ×ℕ
abbrev Flags := Bits×Bits
def bits : Finset Bits := range 2 ×ˢ range 2
def flags : Finset Flags := bits ×ˢ bits
def atoms (n : ℕ) : Finset (ℕ×Flags) := range n ×ˢ flags
def mult (s : ℕ) := if s=0 then 2 else 1

def exponents (n : ℕ) (z : ℕ×Flags) : ℕ×ℕ :=
  (baseline n z.1+2*z.2.1.1+z.2.2.1, baseline n z.1+2*z.2.1.2+z.2.2.2)

def flagCoefficient (n D s : ℕ) (z : Flags) : ℕ :=
  let t := singletons n s
  if z.1.1+z.1.2≤ s ∧ z.2.1+z.2.2≤ t then
    mult s*(D/CertifiedChoose.choose n t)*
      CertifiedChoose.choose (n-2) (s-(z.1.1+z.1.2))*CertifiedChoose.choose (n-2) (t-(z.2.1+z.2.2))
  else 0

def computedWeight (n D i j : ℕ) : ℕ :=
  ∑ z ∈ (atoms n).filter (fun z => exponents n z=(i,j)), flagCoefficient n D z.1 z.2

def checkRepresentation (n D : ℕ) (w : Array ℕ) : Bool := decide (
  0< D ∧ (∀ s∈range n, CertifiedChoose.choose n (singletons n s)*(D/CertifiedChoose.choose n (singletons n s))=D) ∧
    ∀ i∈range 5, ∀ j∈range 5, weight w i j = computedWeight n D i j)

private theorem in_box (n : ℕ) (hn : 0< n) (z : ℕ×Flags) (hz : z∈atoms n) :
    exponents n z ∈ range 5 ×ˢ range 5 := by
  obtain ⟨hs,hy⟩ := mem_product.mp hz
  obtain ⟨hA,hB⟩ := mem_product.mp hy
  obtain ⟨h₁,h₂⟩ := mem_product.mp hA
  obtain ⟨h₃,h₄⟩ := mem_product.mp hB
  simp only [mem_range] at hs h₁ h₂ h₃ h₄
  have hq : baseline n z.1 < 2 := by
    rw [baseline,Nat.div_lt_iff_lt_mul hn]
    dsimp [baseSlots]; omega
  simp only [exponents,mem_product,mem_range]
  omega

private theorem group_atoms {σ : Type*} (n D : ℕ) (w : Array ℕ) (a b c : Poly σ)
    (hn : 0< n) (hw : ∀ i∈range 5, ∀ j∈range 5, weight w i j=computedWeight n D i j) :
    (∑ z∈atoms n, C (flagCoefficient n D z.1 z.2:ℚ) *
      monThree n a b c (exponents n z).1 (exponents n z).2) = weightedThree n w a b c := by
  let T := range 5 ×ˢ range 5
  let F := fun z : ℕ×ℕ => monThree n a b c z.1 z.2
  rw [←sum_fiberwise_of_maps_to (s:=atoms n) (t:=T) (g:=exponents n) (in_box n hn)]
  rw [weightedThree,←sum_product' (range 5) (range 5)]
  apply sum_congr rfl
  intro ij hij
  obtain ⟨i,j⟩ := ij
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  rw [hw i hi j hj,computedWeight,Nat.cast_sum,map_sum,sum_mul]
  apply sum_congr rfl
  intro z hz
  rw [(mem_filter.mp hz).2]

private theorem fold_mult {σ : Type*} (n : ℕ) (hn : 0< n) (f : ℕ → Poly σ) :
    f 0 + ∑s∈range n,f s = ∑s∈range n,(mult s:Poly σ)*f s := by
  have h : (∑s∈range n,if s=0 then f 0 else 0)=f 0 := by simp [hn]
  calc
    _ = (∑s∈range n,if s=0 then f 0 else 0)+∑s∈range n,f s := by rw [h]
    _ = _ := by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro s _
      by_cases hs : s=0 <;> simp [mult,hs] <;> ring

private theorem scalar_cancel {σ : Type*} (n D : ℕ) :
    C ((2^n*D:ℕ):ℚ)*C ((1/2:ℚ)^n) = (D:Poly σ) := by
  rw [←map_mul,←MvPolynomial.C_eq_coe_nat]
  congr 1
  push_cast
  calc
    _ = ((2:ℚ)*(1/2))^n*D := by rw [mul_pow]; ring
    _ = _ := by norm_num

private theorem denom_scale (n D s : ℕ) (hn : 0< n)
    (hdiv : CertifiedChoose.choose n (singletons n s)*(D/CertifiedChoose.choose n (singletons n s))=D) :
    (D:ℚ)*(1/(n.choose (singletons n s):ℚ))=(D/n.choose (singletons n s):ℕ) := by
  simp only [CertifiedChoose.choose_eq] at hdiv
  have hh : (n.choose (singletons n s):ℚ)*(D/n.choose (singletons n s):ℕ)=D := by exact_mod_cast hdiv
  have hne : (n.choose (singletons n s):ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.mod_lt _ hn).le).ne'
  field_simp
  linarith

private theorem threeBits {σ : Type*} (a b c : Poly σ) (h s e : ℕ) :
    threeElem h s (a^e) (b^e) (c^e) =
      ∑ z∈bits, if z.1+z.2≤ s then
        (h.choose (s-(z.1+z.2)):Poly σ)*(a^e)^z.1*(b^e)^z.2*(c^e)^(s-(z.1+z.2)) else 0 := by
  rw [threeElem_flags,bits,sum_product]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases h : i+j≤ s <;> simp [tailTerm,h] <;> ring

private theorem double_sums {R : Type*} [CommSemiring R] (x : R) (f g : Bits → R) :
    x*(∑ i∈bits,f i)*(∑ j∈bits,g j) = ∑ z∈flags,x*f z.1*g z.2 := by
  rw [flags,sum_product]
  simp_rw [mul_sum,sum_mul]
  rw [sum_comm]

private theorem flag_exponent (n s : ℕ) (z : Flags) (hn : 2≤ n) (hs : s< n)
    (hu : z.1.1+z.1.2≤ s) (hv : z.2.1+z.2.2≤ singletons n s) :
    (n-2)*baseline n s+2*(s-(z.1.1+z.1.2))+(singletons n s-(z.2.1+z.2.2)) =
       2*n-2-(exponents n (s,z)).1-(exponents n (s,z)).2 := by
  have hb : n*baseline n s+singletons n s=baseSlots n s := Nat.div_add_mod _ _
  have he : (n-2)*baseline n s+2*baseline n s=n*baseline n s := by
    rw [←add_mul]; congr 1; omega
  dsimp [baseSlots] at hb
  dsimp [exponents]
  omega

private theorem profile_atoms {σ : Type*} (n D s : ℕ) (a b c : Poly σ) (hn : 2≤ n) (hs : s< n)
    (hdiv : CertifiedChoose.choose n (singletons n s)*(D/CertifiedChoose.choose n (singletons n s))=D) :
    (D:Poly σ)*((mult s:Poly σ)*profile n s (a::b::List.replicate (n-2) c)) =
    ∑ z∈flags,C (flagCoefficient n D s z:ℚ)*
      monThree n a b c (exponents n (s,z)).1 (exponents n (s,z)).2 := by
  let t := singletons n s
  let q := baseline n s
  let h := n-2
  let L := (D/n.choose t:ℕ)
  have hscale : (D:Poly σ)*C (1/(n.choose t:ℚ)) = (L:Poly σ) := by
    rw [←MvPolynomial.C_eq_coe_nat,←map_mul,denom_scale n D s (by omega) hdiv,map_natCast]
  rw [profile_three]
  change (D:Poly σ)*((mult s:Poly σ)*(C (1/(n.choose t:ℚ))*
    ((a*b*c^h)^q*threeElem h s (a^2) (b^2) (c^2)*threeElem h t a b c))) = _
  calc
    _ = ((mult s:Poly σ)*L*(a*b*c^h)^q)*threeElem h s (a^2) (b^2) (c^2)*threeElem h t a b c := by
      rw [←hscale]; ring
    _ = _ := by
      rw [threeBits]
      have hsng := threeBits a b c h t 1
      simp only [pow_one] at hsng
      rw [hsng,double_sums]
      apply sum_congr rfl
      intro z _
      by_cases h₁ : z.1.1+z.1.2≤ s
      · by_cases h₂ : z.2.1+z.2.2≤ t
        · have he := flag_exponent n s z hn hs h₁ h₂
          simp only [if_pos h₁,if_pos h₂,flagCoefficient,show singletons n s=t from rfl,
            and_self,CertifiedChoose.choose_eq, Nat.cast_mul,map_mul,map_natCast,monThree]
          rw [←he]
          simp only [exponents,pow_add,pow_mul,mul_pow]
          dsimp [q,t,h,L]
          have h2 : z.2.1+z.2.2≤ singletons n s := h₂
          simp only [if_pos (And.intro h₁ h2),Nat.cast_mul]
          ring
        · have h2 : ¬z.2.1+z.2.2≤ singletons n s := h₂
          simp [flagCoefficient,h₁,h₂,h2]
      · simp [flagCoefficient,h₁]

/-- Kernel-checked numerical representation is sufficient for arbitrary input polynomials. -/
theorem mixture_three_of_check {σ : Type*} (n D : ℕ) (w : Array ℕ) (a b c : Poly σ)
    (hn : 5≤ n) (hc : checkRepresentation n D w=true) :
    C ((2^n*D:ℕ):ℚ)*mixture n (a::b::List.replicate (n-2) c)=weightedThree n w a b c := by
  have H := of_decide_eq_true hc
  unfold mixture
  rw [←mul_assoc,scalar_cancel,fold_mult n (by omega) (fun s => profile n s (a::b::List.replicate (n-2) c)),mul_sum]
  rw [←group_atoms n D w a b c (by omega) H.2.2,atoms,sum_product]
  apply sum_congr rfl
  intro s hs
  exact profile_atoms n D s a b c (by omega) (mem_range.mp hs) (H.2.1 s hs)

end MO121687.Full

end

section


/-!
An exact coefficient-extraction recurrence for a product of nested sums.
This is a research helper for MO 121687, not a proof of that conjecture.
The variables are peeled in the order that appears in only the first remaining sum.
-/

namespace MO121687.CoefficientKernel

open MvPolynomial
open scoped BigOperators

noncomputable section

def sumVars (n : ℕ) : MvPolynomial (Fin n) ℚ := ∑ i, X i

def tower : (n : ℕ) → (Fin n → ℕ) → MvPolynomial (Fin n) ℚ
  | 0, _ => 1
  | n + 1, e => sumVars (n + 1) ^ e 0 *
      rename Fin.succ (tower n (fun i => e i.succ))

def coefficient : (n : ℕ) → ℕ → (Fin n → ℕ) → (Fin n →₀ ℕ) → ℕ
  | 0, a, _, _ => if a = 0 then 1 else 0
  | n + 1, a, e, m => (a + e 0).choose (m 0) *
      coefficient n (a + e 0 - m 0) (fun i => e i.succ) m.tail

theorem split_sumVars (n : ℕ) :
    finSuccEquiv ℚ n (sumVars (n+1)) =
      Polynomial.X + Polynomial.C (sumVars n) := by
  simp [sumVars, Fin.sum_univ_succ, map_add, finSuccEquiv_X_zero,
    finSuccEquiv_X_succ, map_sum]

theorem split_rename {n : ℕ} (p : MvPolynomial (Fin n) ℚ) :
    finSuccEquiv ℚ n (rename Fin.succ p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [finSuccEquiv_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, finSuccEquiv_X_succ]

theorem coefficient_step {n : ℕ} (a : ℕ) (e : Fin (n+1) → ℕ)
    (m : Fin n →₀ ℕ) (k : ℕ) :
    (sumVars (n+1)^a * tower (n+1) e).coeff (m.cons k) =
      ((a + e 0).choose k : ℚ) *
      (sumVars n ^ (a + e 0 - k) * tower n (fun i => e i.succ)).coeff m := by
  rw [← finSuccEquiv_coeff_coeff]
  simp only [tower, ← mul_assoc, ← pow_add, map_mul, map_pow,
    split_sumVars, split_rename]
  rw [Polynomial.coeff_mul_C, Polynomial.coeff_X_add_C_pow]
  rw [mul_right_comm, ← C_eq_coe_nat]
  rw [mul_comm _ (C _), coeff_C_mul]

theorem coefficient_correct (n a : ℕ) (e : Fin n → ℕ) (m : Fin n →₀ ℕ) :
    (sumVars n ^ a * tower n e).coeff m = coefficient n a e m := by
  induction n generalizing a with
  | zero =>
      have hm : m = 0 := Subsingleton.elim _ _
      subst m
      by_cases ha : a = 0
      · simp [ha, coefficient, sumVars, tower]
      · simp [ha, coefficient, sumVars, tower, zero_pow ha]
  | succ n ih =>
      rw [← Finsupp.cons_tail m, coefficient_step]
      rw [ih]
      simp [coefficient]

end
end MO121687.CoefficientKernel

end

section


namespace MO121687.ThreeCoefficients
open MvPolynomial Finset
open MO121687.CoefficientKernel MO121687.Full

abbrev P3 := MvPolynomial (Fin 3) ℚ

noncomputable def index (k j l : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.cons k (Finsupp.cons j (Finsupp.cons l 0))

@[simp] theorem index_zero (k j l : ℕ) : index k j l 0 = k := by simp [index]
@[simp] theorem index_one (k j l : ℕ) : index k j l 1 = j := by
  change (Finsupp.cons k (Finsupp.cons j (Finsupp.cons l 0))) (0:Fin 2).succ = j
  rw [Finsupp.cons_succ,Finsupp.cons_zero]
@[simp] theorem index_two (k j l : ℕ) : index k j l 2 = l := by
  change (Finsupp.cons k (Finsupp.cons j (Finsupp.cons l 0))) (1:Fin 2).succ = l
  rw [Finsupp.cons_succ]
  change (Finsupp.cons j (Finsupp.cons l 0)) (0:Fin 1).succ = l
  rw [Finsupp.cons_succ,Finsupp.cons_zero]

theorem index_eq (m : Fin 3 →₀ ℕ) : index (m 0) (m 1) (m 2) = m := by
  ext i
  fin_cases i <;> simp

theorem degree_eq (m : Fin 3 →₀ ℕ) : m.degree = m 0 + m 1 + m 2 := by
  rw [Finsupp.degree_eq_sum,Fin.sum_univ_three]

theorem homogeneous_tower (n : ℕ) (e : Fin n → ℕ) :
    (tower n e).IsHomogeneous (∑ i,e i) := by
  induction n with
  | zero => simpa [tower] using (isHomogeneous_one (σ:=Fin 0) (R:=ℚ))
  | succ n ih =>
    have hs : (sumVars (n+1)).IsHomogeneous 1 :=
      IsHomogeneous.sum univ _ 1 (fun i _ => isHomogeneous_X ℚ i)
    simpa [tower,Fin.sum_univ_succ] using
      (hs.pow (e 0)).mul ((ih (fun i => e i.succ)).rename_isHomogeneous (f:=Fin.succ))

theorem tower_three (a b c : ℕ) :
    tower 3 ![c,b,a] =
      (X (0:Fin 3)+X 1+X 2)^c * (X 1+X 2)^b * X 2^a := by
  simp [tower,sumVars,Fin.sum_univ_succ,map_sum,map_pow,mul_assoc,add_assoc]

/-- The triangular coefficient formula, including infeasible first and second
gap exponents, uses only two binomial values. -/
theorem coeff_tower_three (a b c : ℕ) (m : Fin 3 →₀ ℕ)
    (ht : m 0+m 1+m 2 = a+b+c) :
    (tower 3 ![c,b,a]).coeff m =
      (c.choose (m 0):ℚ) * ((c-m 0+b).choose (m 1):ℚ) := by
  have h := coefficient_correct 3 0 ![c,b,a] m
  simp only [pow_zero,one_mul] at h
  rw [h]
  by_cases hk : m 0 ≤ c
  · by_cases hj : m 1 ≤ c-m 0+b
    · have hr : c-m 0+b-m 1+a = m 2 := by omega
      simp [coefficient,Finsupp.tail_apply,hr,Nat.cast_mul]
    · have hz := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj)
      simp [coefficient,Finsupp.tail_apply,hz]
  · have hz := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)
    simp [coefficient,Finsupp.tail_apply,hz]

private theorem multinomial_three (m : Fin 3 →₀ ℕ) :
    m.multinomial = (m 0+m 1+m 2).choose (m 0) * (m 1+m 2).choose (m 1) := by
  rw [Finsupp.multinomial_eq_of_support_subset (subset_univ m.support)]
  have hu : (univ : Finset (Fin 3)) = {0,1,2} := by decide
  rw [hu,Nat.multinomial_insert (by decide),Nat.binomial_eq_choose (by decide)]
  simp [add_assoc]

noncomputable def linear (a b c : ℚ) : P3 := C a*X 0+C b*X 1+C c*X 2

/-- Coefficients of a homogeneous weighted sum in the same gap order. -/
theorem coeff_linear (a b c : ℚ) (r : ℕ) (m : Fin 3 →₀ ℕ)
    (ht : m 0+m 1+m 2=r) :
    ((linear a b c)^r).coeff m =
      ((r.choose (m 0) * (r-m 0).choose (m 1):ℕ):ℚ) *
        a^(m 0)*b^(m 1)*c^(m 2) := by
  have hl : linear a b c = ∑ i : Fin 3, (![a,b,c] i) • X i := by
    simp [linear,Fin.sum_univ_three,smul_eq_C_mul]
  have hsum : m.sum (fun _ k => k) = r := by
    rw [m.sum_fintype (fun _ k => k) (by simp),Fin.sum_univ_three]
    omega
  rw [hl,coeff_linearCombination_X_pow_of_fintype,if_pos hsum,multinomial_three,
    m.prod_fintype (fun i k => (![a,b,c] i)^k) (by simp),Fin.prod_univ_three]
  have hj : r-m 0=m 1+m 2 := by omega
  rw [hj]
  simp [←ht,mul_assoc]

theorem homogeneous_linear (a b c : ℚ) (r : ℕ) :
    ((linear a b c)^r).IsHomogeneous r := by
  simpa only [linear,one_mul] using
    (((isHomogeneous_C_mul_X a (0:Fin 3)).add
      (isHomogeneous_C_mul_X b (1:Fin 3))).add
      (isHomogeneous_C_mul_X c (2:Fin 3))).pow r

/-- A homogeneous three-variable polynomial needs only the triangular list
of coefficients checked by the executable endpoint verifier. -/
theorem positive_of_triangle {p : P3} {r : ℕ} (hp : p.IsHomogeneous r)
    (h : ∀ k ≤ r, ∀ j ≤ r-k, 0 ≤ p.coeff (index k j (r-k-j))) : Positive p := by
  intro m
  by_cases hm : m.degree=r
  · have ht : m 0+m 1+m 2=r := by rwa [degree_eq] at hm
    have hk : m 0 ≤ r := by omega
    have hj : m 1 ≤ r-m 0 := by omega
    have hl : r-m 0-m 1=m 2 := by omega
    have H := h (m 0) hk (m 1) hj
    simpa [hl,index_eq] using H
  · rw [hp.coeff_eq_zero hm]

end MO121687.ThreeCoefficients

end

section


namespace MO121687.Full
open Finset MvPolynomial
open MO121687.ThreeCoefficients (P3 tower_three linear)
open MO121687.CoefficientKernel (tower)

private abbrev degree (n : ℕ) := 2*n-2

noncomputable abbrev certRight (n : ℕ) (w : Array ℕ) : P3 :=
  ∑ i ∈ range 5, ∑ j ∈ range 5, C (weight w i j:ℚ)*tower 3 ![degree n-i-j,j,i]



private noncomputable def flipGap : Fin 3 → P3 := ![X 2,X 1,X 0]

private theorem flip_positive (i : Fin 3) : Positive (flipGap i) := by
  fin_cases i <;> simp only [flipGap]
    <;> exact Positive.var _

private theorem flip_right (n : ℕ) (w : Array ℕ) :
    aeval flipGap (certRight n w) =
      weightedThree n w (X 0) (X 0+X 1) (X 0+X 1+X 2) := by
  simp only [certRight,weightedThree,map_sum,map_mul,aeval_C]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [tower_three]
  simp [flipGap,monThree,degree,mul_comm,mul_assoc,add_comm,add_assoc]

private theorem flip_linear (n : ℕ) (hn : 2≤ n) :
    aeval flipGap (linear (n-2:ℕ) (n-1:ℕ) n) =
      (shape3 n (X (0:Fin 3)) (X 1) (X 2)).sum := by
  simp [flipGap,linear,shape3,List.sum_replicate,nsmul_eq_mul]
  have h2 : ((n-2:ℕ):P3)+2=n := by exact_mod_cast (show n-2+2=n by omega)
  have h1 : ((n-2:ℕ):P3)+1=(n-1:ℕ) := by exact_mod_cast (show n-2+1=n-1 by omega)
  linear_combination (X (0:Fin 3))*h2.symm + (X (1:Fin 3))*h1.symm

/-- Transfer the executable bound on the reversed three-variable gap order to
the normalized endpoint required by the polynomial iteration. -/
theorem endpoint_of_positive_three (n D : ℕ) (w : Array ℕ) (hn : 5≤ n)
    (hr : checkRepresentation n D w=true) (hc : Positive (C (2^n*(D:ℚ))*(linear (n-2:ℕ) (n-1:ℕ) n)^(degree n) -
      C ((n:ℚ)^(degree n))*certRight n w)) :
    Endpoint n := by
  let xs := shape3 n (X (0:Fin 3)) (X 1) (X 2)
  let r := degree n
  let K : ℚ := 2^n*(D:ℚ)
  have HD : 0< D := (of_decide_eq_true hr).1
  have hK : 0< K := by dsimp [K]; positivity
  have hN : 0<(n:ℚ)^r := by positivity
  have H := hc.subst flipGap flip_positive
  let φ : P3 →ₐ[ℚ] P3 := aeval flipGap
  change Positive (φ (C K*(linear (n-2:ℕ) (n-1:ℕ) n)^r -
    C ((n:ℚ)^r)*certRight n w)) at H
  simp only [map_sub φ,map_mul φ,map_pow φ] at H
  dsimp only [φ] at H
  simp only [aeval_C] at H
  rw [flip_right, flip_linear n (by omega)] at H
  have hrep := mixture_three_of_check n D w (X (0:Fin 3)) (X 0+X 1) (X 0+X 1+X 2) hn hr
  push_cast at hrep
  change C K*mixture n xs=_ at hrep
  rw [←hrep] at H
  change Below (mixture n xs) ((C (1/(n:ℚ))*xs.sum)^r)
  intro m
  change Positive (C K*xs.sum^r-C ((n:ℚ)^r)*(C K*mixture n xs)) at H
  have h := H m
  simp only [coeff_sub,coeff_C_mul] at h
  rw [mul_pow,←map_pow,coeff_C_mul,one_div,inv_pow]
  change 0≤ K*(xs.sum^r).coeff m - (n:ℚ)^r*(K*(mixture n xs).coeff m) at h
  rw [inv_mul_eq_div]
  apply (le_div_iff₀ hN).mpr
  apply le_of_mul_le_mul_left _ hK
  linarith only [h]

/-- The three-level four-label endpoint follows by closing the final gap. -/
theorem four_terminal_endpoint : Endpoint 4 := by
  let f : Fin 4 → P3 := ![X 0,X 1,X 2,0]
  have hf (i : Fin 4) : Positive (f i) := by
    fin_cases i <;> simp [f] <;> first | exact Positive.var _ | exact Positive.zero
  have H := four_endpoint.subst f hf
  have hxs : fourList.map (aeval f) = shape3 4 (X 0) (X 1) (X 2) := by
    simp [fourList,shape3,f,List.replicate_succ]
  rw [mixture_subst,hxs,map_pow,map_mul,aeval_C,map_list_sum,hxs] at H
  exact H

end MO121687.Full

end

section


namespace MO121687.ThreeCertificate
open Finset
open scoped BigOperators

def degree (n : ℕ) : ℕ := 2*n-2
def weight (w : Array ℕ) (i j : ℕ) : ℕ := w[5*i+j]?.getD 0

def leftCoeff (n D k j : ℕ) : ℕ :=
  2^n*D * CertifiedChoose.choose (degree n) k *
    CertifiedChoose.choose (degree n-k) j *
    (n-2)^k*(n-1)^j*n^(degree n-k-j)

def rightCoeff (n : ℕ) (w : Array ℕ) (k j : ℕ) : ℕ :=
  n^(degree n) * ∑ i ∈ range 5, ∑ b ∈ range 5,
    weight w i b * CertifiedChoose.choose (degree n-i-b) k *
      CertifiedChoose.choose (degree n-i-b-k+b) j

def checkRow (n D : ℕ) (w : Array ℕ) (k : ℕ) : Bool :=
  (List.range (degree n-k+1)).all (fun j => decide (rightCoeff n w k j ≤ leftCoeff n D k j))

def check (n D : ℕ) (w : Array ℕ) : Bool :=
  (List.range (degree n+1)).all (checkRow n D w)

theorem check_of_rows {n D : ℕ} {w : Array ℕ}
    (h : ∀ k ≤ degree n, checkRow n D w k = true) : check n D w = true := by
  apply List.all_eq_true.mpr
  intro k hk
  exact h k (by have := List.mem_range.mp hk; omega)

theorem coefficient_bound {n D : ℕ} {w : Array ℕ} (h : check n D w = true)
    {k j : ℕ} (hk : k ≤ degree n) (hj : j ≤ degree n-k) :
    rightCoeff n w k j ≤ leftCoeff n D k j := by
  have hr := List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp hr j (List.mem_range.mpr (by omega)))

end MO121687.ThreeCertificate

end

section


namespace MO121687.ThreeCertificate
open MvPolynomial Finset
open MO121687.CoefficientKernel MO121687.ThreeCoefficients MO121687.Full

/-- Integer numerator of the rounded side, with the largest gap first. -/
noncomputable def rightPoly (n : ℕ) (w : Array ℕ) : P3 :=
  ∑ i ∈ range 5, ∑ j ∈ range 5,
    C (weight w i j : ℚ)*tower 3 ![degree n-i-j,j,i]

noncomputable def numerator (n D : ℕ) (w : Array ℕ) : P3 :=
  C (2^n*D : ℚ)*(linear (n-2:ℕ) (n-1:ℕ) n)^(degree n) -
    C ((n:ℚ)^(degree n))*rightPoly n w

theorem coeff_rightPoly (n : ℕ) (w : Array ℕ) (hn : 5≤ n) (m : Fin 3 →₀ ℕ)
    (hm : m 0+m 1+m 2=degree n) :
    (rightPoly n w).coeff m =
      ∑ i ∈ range 5, ∑ b ∈ range 5, (weight w i b:ℚ)*
        ((degree n-i-b).choose (m 0):ℚ)*((degree n-i-b-m 0+b).choose (m 1):ℚ) := by
  simp only [rightPoly,coeff_sum,coeff_C_mul]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro b hb
  have hi' := mem_range.mp hi
  have hb' := mem_range.mp hb
  rw [coeff_tower_three]
  · ring
  · dsimp [degree] at hm ⊢
    omega

theorem numerator_coefficient {n D : ℕ} {w : Array ℕ} (hn : 5≤ n)
    {k j : ℕ} (hk : k ≤ degree n) (hj : j ≤ degree n-k) :
    (numerator n D w).coeff (index k j (degree n-k-j)) =
      (leftCoeff n D k j:ℚ) - (rightCoeff n w k j:ℚ) := by
  have ht : k+j+(degree n-k-j)=degree n := by omega
  simp only [numerator,coeff_sub,coeff_C_mul]
  rw [coeff_linear _ _ _ _ _ (by simpa using ht),
    coeff_rightPoly _ _ hn _ (by simpa using ht)]
  simp only [index_zero,index_one,index_two,leftCoeff,rightCoeff,CertifiedChoose.choose_eq,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_sum]
  ring

theorem homogeneous_rightPoly (n : ℕ) (w : Array ℕ) (hn : 5≤ n) :
    (rightPoly n w).IsHomogeneous (degree n) := by
  apply IsHomogeneous.sum
  intro i hi
  apply IsHomogeneous.sum
  intro b hb
  have hi' := mem_range.mp hi
  have hb' := mem_range.mp hb
  have he : degree n-i-b+b+i=degree n := by dsimp [degree]; omega
  simpa [Fin.sum_univ_three,he] using
    (homogeneous_tower 3 ![degree n-i-b,b,i]).C_mul (weight w i b:ℚ)

theorem homogeneous_numerator (n D : ℕ) (w : Array ℕ) (hn : 5≤ n) :
    (numerator n D w).IsHomogeneous (degree n) := by
  exact ((homogeneous_linear (n-2:ℕ) (n-1:ℕ) n (degree n)).C_mul _).sub
    ((homogeneous_rightPoly n w hn).C_mul _)

/-- A true executable certificate proves every coefficient, with no omitted
degrees and no assumptions about the arithmetic evaluator. -/
theorem numerator_positive {n D : ℕ} {w : Array ℕ} (hn : 5≤ n)
    (h : check n D w = true) : Positive (numerator n D w) := by
  apply positive_of_triangle (homogeneous_numerator n D w hn)
  intro k hk j hj
  rw [numerator_coefficient hn hk hj]
  apply sub_nonneg.mpr
  exact_mod_cast coefficient_bound h hk hj

end MO121687.ThreeCertificate

end

section


namespace MO121687.Full

/-- The exact integer endpoint checks imply the normalized polynomial endpoint. -/
theorem endpoint_of_checks (n D : ℕ) (w : Array ℕ) (hn : 5≤ n)
    (hr : checkRepresentation n D w=true) (hc : MO121687.ThreeCertificate.check n D w=true) :
    Endpoint n := endpoint_of_positive_three n D w hn hr
      (MO121687.ThreeCertificate.numerator_positive hn hc)

end MO121687.Full

end

section


namespace MO121687.ThreeFalling
open ThreeCertificate (degree weight)

/-- Evaluate a polynomial of degree at most four in falling-factorial basis. -/
def fallFour (x : ℕ) (a : ℕ → ℕ) : ℕ :=
  a 0+x*(a 1+(x-1)*(a 2+(x-2)*(a 3+(x-3)*a 4)))

def fastLeft (n D k j : ℕ) : ℕ :=
  2^n * D * (degree n).descFactorial 8 * (n-2)^k * (n-1)^j

def fastRight (n : ℕ) (w : Array ℕ) (k j : ℕ) : ℕ :=
  let r := degree n
  n^(k+j) * fallFour (r-k-j) (fun i =>
    fallFour (r-k-i) (fun b => weight w i b * (r-i-b).descFactorial (8-i-b)))

def checkRow (n D : ℕ) (w : Array ℕ) (k : ℕ) : Bool :=
  (List.range (degree n-k+1)).all (fun j => decide (fastRight n w k j ≤ fastLeft n D k j))

def check (n D : ℕ) (w : Array ℕ) : Bool :=
  (List.range (degree n+1)).all (checkRow n D w)

theorem check_of_rows {n D : ℕ} {w : Array ℕ}
    (h : ∀ k ≤ degree n, checkRow n D w k = true) : check n D w = true := by
  apply List.all_eq_true.mpr
  intro k hk
  exact h k (by have := List.mem_range.mp hk; omega)

end MO121687.ThreeFalling

end

section


namespace MO121687.ThreeFalling
open Finset ThreeCertificate

private theorem fallFour_sum (x : ℕ) (f : ℕ → ℕ) :
    fallFour x f = ∑ i ∈ range 5, f i*x.descFactorial i := by
  simp [fallFour,Finset.sum_range_succ,Nat.descFactorial_succ]
  ring

private theorem move_choose (r i k : ℕ) :
    r.descFactorial i*(r-i).choose k = r.choose k*(r-k).descFactorial i := by
  simp only [Nat.descFactorial_eq_factorial_mul_choose]
  rw [mul_assoc, TopHinge.disjoint_choose r i k]
  ac_rfl

/-- Shift the two losses past the two donor binomials. The zero convention
is built into each falling factorial; only the polynomial's degree matters. -/
private theorem shift_pair (r i b k j : ℕ) (h : i+b≤ r) :
    r.descFactorial (i+b)*((r-i-b).choose k*(r-i-b-k+b).choose j) =
      (r.choose k*(r-k).choose j)*((r-k-j).descFactorial i*(r-k-i).descFactorial b) := by
  have hfirst : (r-i-b).choose k*(r-i-b-k+b).choose j =
      (r-i-b).choose k*(r-i-k).choose j := by
    by_cases hk : k≤ r-i-b
    · rw [show r-i-b-k+b=r-i-k by omega]
    · rw [Nat.choose_eq_zero_of_lt (by omega : r-i-b< k)]; simp
  rw [hfirst]
  have hsplit := Nat.descFactorial_mul_descFactorial (n:=r) (k:=i) (m:=i+b) (by omega)
  rw [show i+b-i=b by omega] at hsplit
  calc
    _ = r.descFactorial i*((r-i).descFactorial b*(r-i-b).choose k)*(r-i-k).choose j := by
      rw [← hsplit]; ac_rfl
    _ = (r.descFactorial i*(r-i).choose k)*(r-i-k).choose j*(r-i-k).descFactorial b := by
      rw [move_choose]; ac_rfl
    _ = (r.choose k*((r-k).descFactorial i*(r-k-i).choose j))*(r-k-i).descFactorial b := by
      rw [move_choose,show r-i-k=r-k-i by omega]; ac_rfl
    _ = _ := by rw [move_choose]; ac_rfl

private theorem scaled_pair (r i b k j : ℕ) (hr : 8≤ r) (hi : i<5) (hb : b<5) :
    r.descFactorial 8*((r-i-b).choose k*(r-i-b-k+b).choose j) =
      (r.choose k*(r-k).choose j)*
        ((r-k-j).descFactorial i*(r-k-i).descFactorial b*(r-i-b).descFactorial (8-i-b)) := by
  have hsplit := Nat.descFactorial_mul_descFactorial (n:=r) (k:=i+b) (m:=8) (by omega)
  rw [show r-(i+b)=r-i-b by omega,show 8-(i+b)=8-i-b by omega] at hsplit
  calc
    _ = (r-i-b).descFactorial (8-i-b)*
        (r.descFactorial (i+b)*((r-i-b).choose k*(r-i-b-k+b).choose j)) := by
      rw [← hsplit]; ac_rfl
    _ = _ := by rw [shift_pair r i b k j (by omega)]; ac_rfl

private theorem scaled_sum (r k j : ℕ) (w : Array ℕ) (hr : 8≤ r) :
    r.descFactorial 8*(∑ i ∈ range 5, ∑ b ∈ range 5,
      weight w i b*(r-i-b).choose k*(r-i-b-k+b).choose j) =
    (r.choose k*(r-k).choose j)*fallFour (r-k-j) (fun i =>
      fallFour (r-k-i) (fun b=> weight w i b*(r-i-b).descFactorial (8-i-b))) := by
  simp only [fallFour_sum,Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro b hb
  calc
    _ = weight w i b*(r.descFactorial 8*((r-i-b).choose k*(r-i-b-k+b).choose j)) := by ac_rfl
    _ = _ := by rw [scaled_pair r i b k j hr (mem_range.mp hi) (mem_range.mp hb)]; ac_rfl

set_option maxHeartbeats 800000 in
private theorem coefficient_of_fast {n D k j : ℕ} {w : Array ℕ} (hn : 5≤ n)
    (hk : k≤ degree n) (hj : j≤ degree n-k) (h : fastRight n w k j≤ fastLeft n D k j) :
    rightCoeff n w k j≤ leftCoeff n D k j := by
  let r := degree n
  have hr : 8≤ r := by dsimp [r,degree]; omega
  let donor := r.choose k*(r-k).choose j
  let scale := donor*n^(r-k-j)
  have hp : n^r = n^(r-k-j)*n^(k+j) := by
    rw [← pow_add]
    congr 1
    dsimp [r]; omega
  have hl : r.descFactorial 8*leftCoeff n D k j=scale*fastLeft n D k j := by
    dsimp [leftCoeff,scale,donor,fastLeft,r]
    simp only [CertifiedChoose.choose_eq]
    ac_rfl
  have hs := scaled_sum r k j w hr
  have hR : r.descFactorial 8*rightCoeff n w k j = scale*fastRight n w k j := by
    let S := ∑ i ∈ range 5, ∑ b ∈ range 5, weight w i b*(r-i-b).choose k*(r-i-b-k+b).choose j
    let T := fallFour (r-k-j) (fun i => fallFour (r-k-i) (fun b =>
      weight w i b*(r-i-b).descFactorial (8-i-b)))
    change r.descFactorial 8*S=donor*T at hs
    simp only [rightCoeff,CertifiedChoose.choose_eq]
    change r.descFactorial 8*(n^r*S)=(donor*n^(r-k-j))*(n^(k+j)*T)
    calc
      _ = n^r*(r.descFactorial 8*S) := by ac_rfl
      _ = (n^(r-k-j)*n^(k+j))*(donor*T) := congrArg₂ (·*·) hp hs
      _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_left (c:=r.descFactorial 8)
    (hR.le.trans ((Nat.mul_le_mul_left scale h).trans hl.symm.le)) (Nat.descFactorial_pos.mpr hr)

theorem check_implies_original {n D : ℕ} {w : Array ℕ} (hn : 5≤ n) (h : check n D w=true) :
    ThreeCertificate.check n D w=true := by
  apply ThreeCertificate.check_of_rows
  intro k hk
  have hrow := List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
  apply List.all_eq_true.mpr
  intro j hj
  apply decide_eq_true
  exact coefficient_of_fast hn hk (by have := List.mem_range.mp hj; omega)
    (of_decide_eq_true (List.all_eq_true.mp hrow j hj))

end MO121687.ThreeFalling

end

section


namespace MO121687.ThreeData

def denominator : ℕ → ℕ
  | 5 => 10
  | 6 => 15
  | 7 => 105
  | 8 => 140
  | 9 => 252
  | 10 => 630
  | 11 => 2310
  | 12 => 13860
  | 13 => 25740
  | 14 => 3003
  | 15 => 45045
  | 16 => 360360
  | 17 => 680680
  | 18 => 3063060
  | 19 => 11639628
  | 20 => 5542680
  | 21 => 10581480
  | 22 => 29099070
  | 23 => 223092870
  | 24 => 535422888
  | 25 => 1029659400
  | 26 => 743642900
  | 27 => 2868336900
  | 28 => 40156716600
  | 29 => 77636318760
  | 30 => 145568097675
  | 31 => 4512611027925
  | 32 => 2187932619600
  | 33 => 4247163320400
  | 34 => 1031453949240
  | 35 => 4011209802600
  | 36 => 72201776446800
  | 37 => 140603459396400
  | 38 => 17124780311100
  | 39 => 133573286426580
  | _ => 0

def weights : ℕ → Array ℕ
  | 5 => #[3, 9, 19, 15, 0, 9, 39, 27, 27, 2, 19, 27, 45, 13, 0, 15, 27, 13, 9, 0, 0, 2, 0, 0, 0]
  | 6 => #[10, 20, 45, 40, 0, 20, 141, 64, 106, 4, 45, 64, 116, 44, 1, 40, 106, 44, 45, 0, 0, 4, 1, 0, 0]
  | 7 => #[125, 325, 505, 575, 0, 325, 1815, 925, 1480, 105, 505, 925, 1350, 730, 15, 575, 1480, 730, 800, 15, 0, 105, 15, 15, 0]
  | 8 => #[330, 720, 1140, 1380, 0, 720, 5425, 2130, 4560, 220, 1140, 2130, 3045, 1920, 60, 1380, 4560, 1920, 2715, 30, 0, 220, 60, 30, 5]
  | 9 => #[1078, 2842, 3486, 4998, 0, 2842, 18739, 7889, 16359, 1099, 3486, 7889, 9261, 7371, 217, 4998, 16359, 7371, 10885, 259, 0, 1099, 217, 259, 21]
  | 10 => #[5208, 12432, 15330, 22848, 0, 12432, 101150, 35392, 89684, 4648, 15330, 35392, 40040, 35224, 1274, 22848, 89684, 35224, 62734, 1064, 0, 4648, 1274, 1064, 196]
  | 11 => #[35154, 97146, 98826, 167454, 0, 97146, 723870, 264978, 655704, 42042, 98826, 264978, 254772, 265566, 9198, 167454, 655704, 265566, 488250, 12726, 0, 42042, 9198, 12726, 1554]
  | 12 => #[405300, 1050000, 1068480, 1860600, 0, 1050000, 9182250, 2912700, 8394960, 444360, 1068480, 2912700, 2707320, 3023580, 119280, 1860600, 8394960, 3023580, 6438810, 131880, 0, 444360, 119280, 131880, 25200]
  | 13 => #[1401180, 4087380, 3568620, 6889740, 0, 4087380, 33563970, 10980750, 31103820, 1915320, 3568620, 10980750, 8929800, 11371470, 432960, 6889740, 31103820, 11371470, 24812370, 678480, 0, 1915320, 432960, 678480, 97680]
  | 14 => #[314028, 875160, 762762, 1503216, 0, 875160, 8171625, 2378772, 7618644, 403656, 762762, 2378772, 1881198, 2517768, 105138, 1503216, 7618644, 2517768, 6194925, 140976, 0, 403656, 105138, 140976, 27192]
  | 15 => #[8845122, 27226914, 20908602, 44917158, 0, 27226914, 242411169, 72149649, 228090720, 13550394, 20908602, 72149649, 51029550, 75945870, 3074214, 44917158, 228090720, 75945870, 190466562, 5359926, 0, 13550394, 3074214, 5359926, 835263]
  | 16 => #[136131996, 404948544, 310173864, 677212536, 0, 404948544, 4012083075, 1082203122, 3790987200, 199182984, 310173864, 1082203122, 748194447, 1155950796, 50186136, 677212536, 3790987200, 1155950796, 3207573369, 77951874, 0, 199182984, 50186136, 77951874, 14975961]
  | 17 => #[486185700, 1575073500, 1083502420, 2547444900, 0, 1575073500, 15031861845, 4122593475, 14297027745, 822216395, 1083502420, 4122593475, 2591303715, 4375556185, 184669485, 2547444900, 14297027745, 4375556185, 12328711395, 353287935, 0, 822216395, 184669485, 353287935, 57282225]
  | 18 => #[4217493280, 13303209920, 9124855740, 21738196480, 0, 13303209920, 139092893940, 35041726720, 132698926360, 6881995120, 9124855740, 35041726720, 21616715120, 37580663120, 1676534860, 21738196480, 132698926360, 37580663120, 115521025620, 2932609680, 0, 6881995120, 1676534860, 2932609680, 557236680]
  | 19 => #[30471388948, 103561990532, 64717488836, 164504768428, 0, 103561990532, 1050438649260, 268067916116, 1007057075024, 56215523364, 64717488836, 268067916116, 152237757672, 285663357980, 12414173772, 164504768428, 1007057075024, 285663357980, 889157377108, 25774833084, 0, 56215523364, 12414173772, 25774833084, 4257857604]
  | 20 => #[28030149576, 93238146144, 58093120800, 149298445296, 0, 93238146144, 1023967451364, 242537116536, 983946588768, 50250170256, 58093120800, 242537116536, 135591689376, 260455492440, 11843365248, 149298445296, 983946588768, 260455492440, 874947073572, 22887534384, 0, 50250170256, 11843365248, 22887534384, 4284900048]
  | 21 => #[102210949464, 363263316936, 208514714616, 567685215864, 0, 363263316936, 3890267869956, 930949490172, 3752259017832, 203755366464, 208514714616, 930949490172, 483825172896, 993695449500, 44088089136, 567685215864, 3752259017832, 993695449500, 3372931452228, 98470849776, 0, 203755366464, 44088089136, 98470849776, 16373479824]
  | 22 => #[544077027000, 1899662871600, 1087232709420, 2987816925600, 0, 1899662871600, 21825781009890, 4887482316600, 21089189448600, 1059352273200, 1087232709420, 4887482316600, 2506338170700, 5247759036000, 241825868700, 2987816925600, 21089189448600, 5247759036000, 19061372887050, 509200972800, 0, 1059352273200, 241825868700, 509200972800, 93731757600]
  | 23 => #[7997932296900, 29635662141540, 15765027844020, 45631526735340, 0, 29635662141540, 333321146228070, 75267207394470, 323023675796640, 17094795381300, 15765027844020, 75267207394470, 36161535976020, 80362914845850, 3618310632300, 45631526735340, 323023675796640, 80362914845850, 294463925314650, 8630969337900, 0, 17094795381300, 3618310632300, 8630969337900, 1433913990600]
  | 24 => #[37225074534648, 135889459882176, 72084542113584, 210339608951472, 0, 135889459882176, 1627718374171890, 346229111512284, 1579672517527104, 78009795623760, 72084542113584, 346229111512284, 164433723133680, 371387205225036, 17270492038800, 210339608951472, 1579672517527104, 371387205225036, 1446254819947938, 39209522472120, 0, 78009795623760, 17270492038800, 39209522472120, 7088940838980]
  | 25 => #[137706744257544, 530539570414392, 263476811836392, 805953058929480, 0, 530539570414392, 6239837313374742, 1336492708284426, 6070030666178556, 313558339884636, 263476811836392, 1336492708284426, 598457812740480, 1426227579909594, 64878804472020, 805953058929480, 6070030666178556, 1426227579909594, 5595593704738422, 164290566155100, 0, 313558339884636, 64878804472020, 164290566155100, 27144533220420]
  | 26 => #[193206113543520, 734913767945280, 363993269920280, 1121325995032320, 0, 734913767945280, 9150190263586372, 1856239817892768, 8911406471193072, 432598684048608, 363993269920280, 1856239817892768, 822849714768312, 1988261235993648, 93008460891192, 1121325995032320, 8911406471193072, 1988261235993648, 8243602903198740, 225803757268320, 0, 432598684048608, 93008460891192, 225803757268320, 40078325197680]
  | 27 => #[1437545487675000, 5744334547655000, 2679551839925400, 8619425523005000, 0, 5744334547655000, 70392986306342700, 14363760274957500, 68689087650682400, 3468237598973400, 2679551839925400, 14363760274957500, 6034998734061000, 15312841276071900, 701449729576200, 8619425523005000, 68689087650682400, 15312841276071900, 63899149622731500, 1876127340100200, 0, 3468237598973400, 701449729576200, 1876127340100200, 307350143859000]
  | 28 => #[39158505188145200, 154752255765764800, 72003122657065600, 233069266142055200, 0, 154752255765764800, 1997545599662827500, 387821524669922200, 1951034425480254400, 93113994703672800, 72003122657065600, 387821524669922200, 161500605800905800, 414707439515597800, 19467563167166400, 233069266142055200, 1951034425480254400, 414707439515597800, 1820182296381835100, 50206448680159200, 0, 93113994703672800, 19467563167166400, 50206448680159200, 8747443386739200]
  | 29 => #[146392565549527440, 605384538456400560, 266622016755116880, 898169669555455440, 0, 605384538456400560, 7705847029517542620, 1503554213174862420, 7538548861817035920, 372500845722925920, 266622016755116880, 1503554213174862420, 596081692366669080, 1600854918850327140, 73658405122061760, 898169669555455440, 7538548861817035920, 1600854918850327140, 7065804899483092620, 207189786293867520, 0, 372500845722925920, 73658405122061760, 207189786293867520, 33588558590970240]
  | 30 => #[534831243031645560, 2190360758989843440, 962346617822690100, 3260023245053134560, 0, 2190360758989843440, 29244533156753139225, 5450384013412878540, 28632140387850079080, 1343777898349046160, 962346617822690100, 5450384013412878540, 2143730105710363170, 5817785664224373840, 273549385964034180, 3260023245053134560, 28632140387850079080, 5817785664224373840, 26900568864798874245, 745333899930940320, 0, 1343777898349046160, 273549385964034180, 745333899930940320, 127487600276596560]
  | 31 => #[32128076813543851140, 137223140454934393860, 57313281694570361460, 201479294082022096140, 0, 137223140454934393860, 1809540882626231479725, 338702434818388145505, 1774048056249101592960, 85879650892808272500, 57313281694570361460, 338702434818388145505, 127304748749684215710, 360105814536230312550, 16610370170019525900, 201479294082022096140, 1774048056249101592960, 360105814536230312550, 1673308701702921473190, 48954169549141316460, 0, 85879650892808272500, 16610370170019525900, 48954169549141316460, 7843557466595815965]
  | 32 => #[30391452820750203000, 128696054310244512000, 53629217292932845200, 189478959951744918000, 0, 128696054310244512000, 1773707638880334850875, 318175014394324064250, 1740072938402357395200, 80336181524844445200, 53629217292932845200, 318175014394324064250, 118741292702515275975, 339001126986988311300, 15942323109933183600, 189478959951744918000, 1740072938402357395200, 339001126986988311300, 1644557284790603881425, 45682305362730158850, 0, 80336181524844445200, 15942323109933183600, 45682305362730158850, 7673135167204723125]
  | 33 => #[114534063375454686600, 504347532992963969400, 200531302486795261800, 733415659743873342600, 0, 504347532992963969400, 6874255522229663438325, 1237763192986197279675, 6751665775154853741825, 320508953762768090775, 200531302486795261800, 1237763192986197279675, 442863280896482812275, 1314001663143246011025, 60667476289452948825, 733415659743873342600, 6751665775154853741825, 1314001663143246011025, 6402383346321944511075, 186734934524913977475, 0, 320508953762768090775, 60667476289452948825, 186734934524913977475, 29545928783864581725]
  | 34 => #[54332609443702312320, 237425857415695054080, 94198205891358377640, 346091076303099678720, 0, 237425857415695054080, 3371692330767497812920, 583516933777629895680, 3313441012119536198160, 150542148816988774560, 94198205891358377640, 583516933777629895680, 207440283865226724000, 620579097257670701280, 29155311064772572680, 346091076303099678720, 3313441012119536198160, 620579097257670701280, 3147398204695963129080, 87520224780488129760, 0, 150542148816988774560, 29155311064772572680, 87520224780488129760, 14440753636507476720]
  | 35 => #[410890358917998736920, 1862394362028139076280, 707290267129412623800, 2684175079864136550120, 0, 1862394362028139076280, 26184671673181419289320, 4546569442114746086040, 25757733701196948353760, 1200106354882090089720, 707290267129412623800, 4546569442114746086040, 1553997232313124421680, 4819232645063268037320, 222443001304417281960, 2684175079864136550120, 25757733701196948353760, 4819232645063268037320, 24537226069651564577880, 713043132619388468040, 0, 1200106354882090089720, 222443001304417281960, 713043132619388468040, 111358050023725996920]
  | 36 => #[14462501200913717505840, 65102464032201105956160, 24673820710745680119360, 94027466434028540967840, 0, 65102464032201105956160, 951082215677919082569240, 159129930470126250732240, 936031434107986114916160, 41867659055119700431200, 24673820710745680119360, 159129930470126250732240, 54072951100623192017280, 168935369892493134936720, 7921568411408057577600, 94027466434028540967840, 936031434107986114916160, 168935369892493134936720, 892988935348346372541720, 24828225885216799462560, 0, 41867659055119700431200, 7921568411408057577600, 24828225885216799462560, 4025815507292206811040]
  | 37 => #[54850043254239331098000, 255527220503422209342000, 92963356403360895051600, 365227307011900871538000, 0, 255527220503422209342000, 3699289109974058817816600, 620754527522712151569000, 3643866232214122370055600, 166763649114928707441600, 92963356403360895051600, 620754527522712151569000, 203308378366736061619200, 656980667974563634501800, 30286577624872778008800, 365227307011900871538000, 3643866232214122370055600, 656980667974563634501800, 3484958723123497332312600, 100852501881961486456800, 0, 166763649114928707441600, 30286577624872778008800, 100852501881961486456800, 15541978761839053524000]
  | 38 => #[13076196578983852498800, 60538923671230743631200, 21982109750062354985400, 86691316829198448628800, 0, 60538923671230743631200, 908497854354880972620900, 147230240501306136913200, 895265826632872047183600, 39439100429668204927200, 21982109750062354985400, 147230240501306136913200, 47963738019241671442200, 156032251921376222515200, 7297171297079583288600, 86691316829198448628800, 895265826632872047183600, 156032251921376222515200, 857315004734038599371700, 23810709808637231356800, 0, 39439100429668204927200, 7297171297079583288600, 23810709808637231356800, 3795673420982127484800]
  | 39 => #[198903479073654378565080, 951128288390809200976920, 332346885566732095280760, 1348935246538117958107080, 0, 951128288390809200976920, 14155852586574492463893300, 2300063534935596810363060, 13960104675844788832472640, 628013265450448700786040, 332346885566732095280760, 2300063534935596810363060, 723800545686865099557720, 2430651872308551389453340, 111824112896203518546120, 1348935246538117958107080, 13960104675844788832472640, 2430651872308551389453340, 13397390707116831316500060, 385961544849803568778440, 0, 628013265450448700786040, 111824112896203518546120, 385961544849803568778440, 58684621125483648298080]
  | _ => #[]

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData
open ThreeCertificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def row_5_0 :
    checkRow 5 (denominator 5) (weights 5) 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def row_5_1 :
    checkRow 5 (denominator 5) (weights 5) 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def row_5_2 :
    checkRow 5 (denominator 5) (weights 5) 2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def row_5_3 :
    checkRow 5 (denominator 5) (weights 5) 3 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def row_5_4 :
    checkRow 5 (denominator 5) (weights 5) 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def row_5_5 :
    checkRow 5 (denominator 5) (weights 5) 5 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def row_5_6 :
    checkRow 5 (denominator 5) (weights 5) 6 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def row_5_7 :
    checkRow 5 (denominator 5) (weights 5) 7 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def row_5_8 :
    checkRow 5 (denominator 5) (weights 5) 8 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_5 : check 5 (denominator 5) (weights 5) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ 8 := by simpa [degree] using hk
  interval_cases k
  · exact row_5_0
  · exact row_5_1
  · exact row_5_2
  · exact row_5_3
  · exact row_5_4
  · exact row_5_5
  · exact row_5_6
  · exact row_5_7
  · exact row_5_8

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def falling_6 : ThreeFalling.check 6 (denominator 6) (weights 6) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 10 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def falling_7 : ThreeFalling.check 7 (denominator 7) (weights 7) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 12 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def falling_8 : ThreeFalling.check 8 (denominator 8) (weights 8) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 14 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def falling_9 : ThreeFalling.check 9 (denominator 9) (weights 9) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 16 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def falling_10 : ThreeFalling.check 10 (denominator 10) (weights 10) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 18 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def falling_11 : ThreeFalling.check 11 (denominator 11) (weights 11) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 20 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def falling_12 : ThreeFalling.check 12 (denominator 12) (weights 12) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 22 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def falling_13 : ThreeFalling.check 13 (denominator 13) (weights 13) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 24 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def falling_14 : ThreeFalling.check 14 (denominator 14) (weights 14) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 26 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def falling_15 : ThreeFalling.check 15 (denominator 15) (weights 15) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 28 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def falling_16 : ThreeFalling.check 16 (denominator 16) (weights 16) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 30 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def falling_17 : ThreeFalling.check 17 (denominator 17) (weights 17) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 32 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def falling_18 : ThreeFalling.check 18 (denominator 18) (weights 18) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 34 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def falling_19 : ThreeFalling.check 19 (denominator 19) (weights 19) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 36 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def falling_20 : ThreeFalling.check 20 (denominator 20) (weights 20) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 38 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def falling_21 : ThreeFalling.check 21 (denominator 21) (weights 21) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 40 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def falling_22 : ThreeFalling.check 22 (denominator 22) (weights 22) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 42 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def falling_23 : ThreeFalling.check 23 (denominator 23) (weights 23) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 44 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def falling_24 : ThreeFalling.check 24 (denominator 24) (weights 24) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 46 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def falling_25 : ThreeFalling.check 25 (denominator 25) (weights 25) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 48 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def falling_26 : ThreeFalling.check 26 (denominator 26) (weights 26) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 50 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def falling_27 : ThreeFalling.check 27 (denominator 27) (weights 27) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 52 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def falling_28 : ThreeFalling.check 28 (denominator 28) (weights 28) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 54 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def falling_29 : ThreeFalling.check 29 (denominator 29) (weights 29) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 56 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def falling_30 : ThreeFalling.check 30 (denominator 30) (weights 30) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 58 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def falling_31 : ThreeFalling.check 31 (denominator 31) (weights 31) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 60 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def falling_32 : ThreeFalling.check 32 (denominator 32) (weights 32) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 62 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def falling_33 : ThreeFalling.check 33 (denominator 33) (weights 33) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 64 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def falling_34 : ThreeFalling.check 34 (denominator 34) (weights 34) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 66 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def falling_35 : ThreeFalling.check 35 (denominator 35) (weights 35) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 68 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def falling_36 : ThreeFalling.check 36 (denominator 36) (weights 36) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 70 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def falling_37 : ThreeFalling.check 37 (denominator 37) (weights 37) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 72 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def falling_38 : ThreeFalling.check 38 (denominator 38) (weights 38) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 74 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def falling_39 : ThreeFalling.check 39 (denominator 39) (weights 39) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ 76 := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def denominators_5 :
    ∀ s ∈ range 5, CertifiedChoose.choose 5 (Full.singletons 5 s) *
      (denominator 5 / CertifiedChoose.choose 5 (Full.singletons 5 s)) = denominator 5 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def weight_5_0_0 :
    Full.weight (weights 5) 0 0 = Full.computedWeight 5 (denominator 5) 0 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def weight_5_0_1 :
    Full.weight (weights 5) 0 1 = Full.computedWeight 5 (denominator 5) 0 1 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def weight_5_0_2 :
    Full.weight (weights 5) 0 2 = Full.computedWeight 5 (denominator 5) 0 2 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def weight_5_0_3 :
    Full.weight (weights 5) 0 3 = Full.computedWeight 5 (denominator 5) 0 3 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def weight_5_0_4 :
    Full.weight (weights 5) 0 4 = Full.computedWeight 5 (denominator 5) 0 4 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def weight_5_1_0 :
    Full.weight (weights 5) 1 0 = Full.computedWeight 5 (denominator 5) 1 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def weight_5_1_1 :
    Full.weight (weights 5) 1 1 = Full.computedWeight 5 (denominator 5) 1 1 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def weight_5_1_2 :
    Full.weight (weights 5) 1 2 = Full.computedWeight 5 (denominator 5) 1 2 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def weight_5_1_3 :
    Full.weight (weights 5) 1 3 = Full.computedWeight 5 (denominator 5) 1 3 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def weight_5_1_4 :
    Full.weight (weights 5) 1 4 = Full.computedWeight 5 (denominator 5) 1 4 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def weight_5_2_0 :
    Full.weight (weights 5) 2 0 = Full.computedWeight 5 (denominator 5) 2 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def weight_5_2_1 :
    Full.weight (weights 5) 2 1 = Full.computedWeight 5 (denominator 5) 2 1 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def weight_5_2_2 :
    Full.weight (weights 5) 2 2 = Full.computedWeight 5 (denominator 5) 2 2 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def weight_5_2_3 :
    Full.weight (weights 5) 2 3 = Full.computedWeight 5 (denominator 5) 2 3 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def weight_5_2_4 :
    Full.weight (weights 5) 2 4 = Full.computedWeight 5 (denominator 5) 2 4 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def weight_5_3_0 :
    Full.weight (weights 5) 3 0 = Full.computedWeight 5 (denominator 5) 3 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def weight_5_3_1 :
    Full.weight (weights 5) 3 1 = Full.computedWeight 5 (denominator 5) 3 1 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def weight_5_3_2 :
    Full.weight (weights 5) 3 2 = Full.computedWeight 5 (denominator 5) 3 2 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def weight_5_3_3 :
    Full.weight (weights 5) 3 3 = Full.computedWeight 5 (denominator 5) 3 3 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def weight_5_3_4 :
    Full.weight (weights 5) 3 4 = Full.computedWeight 5 (denominator 5) 3 4 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def weight_5_4_0 :
    Full.weight (weights 5) 4 0 = Full.computedWeight 5 (denominator 5) 4 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def weight_5_4_1 :
    Full.weight (weights 5) 4 1 = Full.computedWeight 5 (denominator 5) 4 1 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def weight_5_4_2 :
    Full.weight (weights 5) 4 2 = Full.computedWeight 5 (denominator 5) 4 2 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def weight_5_4_3 :
    Full.weight (weights 5) 4 3 = Full.computedWeight 5 (denominator 5) 4 3 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def weight_5_4_4 :
    Full.weight (weights 5) 4 4 = Full.computedWeight 5 (denominator 5) 4 4 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def representation_5 : Full.checkRepresentation 5 (denominator 5) (weights 5) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, denominators_5, ?_⟩
  intro i hi j hj
  have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
  have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
  interval_cases i <;> interval_cases j
  · exact weight_5_0_0
  · exact weight_5_0_1
  · exact weight_5_0_2
  · exact weight_5_0_3
  · exact weight_5_0_4
  · exact weight_5_1_0
  · exact weight_5_1_1
  · exact weight_5_1_2
  · exact weight_5_1_3
  · exact weight_5_1_4
  · exact weight_5_2_0
  · exact weight_5_2_1
  · exact weight_5_2_2
  · exact weight_5_2_3
  · exact weight_5_2_4
  · exact weight_5_3_0
  · exact weight_5_3_1
  · exact weight_5_3_2
  · exact weight_5_3_3
  · exact weight_5_3_4
  · exact weight_5_4_0
  · exact weight_5_4_1
  · exact weight_5_4_2
  · exact weight_5_4_3
  · exact weight_5_4_4

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def representation_6 : Full.checkRepresentation 6 (denominator 6) (weights 6) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro i hi j hj
    have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
    have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
    interval_cases i <;> interval_cases j <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def representation_7 : Full.checkRepresentation 7 (denominator 7) (weights 7) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro i hi j hj
    have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
    have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
    interval_cases i <;> interval_cases j <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def representation_8 : Full.checkRepresentation 8 (denominator 8) (weights 8) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro i hi j hj
    have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
    have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
    interval_cases i <;> interval_cases j <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def representation_9 : Full.checkRepresentation 9 (denominator 9) (weights 9) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro i hi j hj
    have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
    have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
    interval_cases i <;> interval_cases j <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def representation_10 : Full.checkRepresentation 10 (denominator 10) (weights 10) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro i hi j hj
    have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
    have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
    interval_cases i <;> interval_cases j <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def representation_11 : Full.checkRepresentation 11 (denominator 11) (weights 11) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro i hi j hj
    have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
    have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
    interval_cases i <;> interval_cases j <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def representation_12 : Full.checkRepresentation 12 (denominator 12) (weights 12) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro i hi j hj
    have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
    have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
    interval_cases i <;> interval_cases j <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def representation_13 : Full.checkRepresentation 13 (denominator 13) (weights 13) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro i hi j hj
    have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
    have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
    interval_cases i <;> interval_cases j <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def representation_14 : Full.checkRepresentation 14 (denominator 14) (weights 14) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro i hi j hj
    have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
    have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
    interval_cases i <;> interval_cases j <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def representation_15 : Full.checkRepresentation 15 (denominator 15) (weights 15) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro i hi j hj
    have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
    have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
    interval_cases i <;> interval_cases j <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def representation_16 : Full.checkRepresentation 16 (denominator 16) (weights 16) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro i hi j hj
    have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
    have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
    interval_cases i <;> interval_cases j <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def representation_17 : Full.checkRepresentation 17 (denominator 17) (weights 17) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro i hi j hj
    have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
    have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
    interval_cases i <;> interval_cases j <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def representation_18 : Full.checkRepresentation 18 (denominator 18) (weights 18) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro i hi j hj
    have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
    have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
    interval_cases i <;> interval_cases j <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def representation_19 : Full.checkRepresentation 19 (denominator 19) (weights 19) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro i hi j hj
    have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
    have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
    interval_cases i <;> interval_cases j <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def representation_20 : Full.checkRepresentation 20 (denominator 20) (weights 20) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro i hi j hj
    have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
    have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
    interval_cases i <;> interval_cases j <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def representation_21 : Full.checkRepresentation 21 (denominator 21) (weights 21) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro i hi j hj
    have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
    have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
    interval_cases i <;> interval_cases j <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def representation_22 : Full.checkRepresentation 22 (denominator 22) (weights 22) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro i hi j hj
    have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
    have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
    interval_cases i <;> interval_cases j <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def representation_23 : Full.checkRepresentation 23 (denominator 23) (weights 23) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro i hi j hj
    have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
    have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
    interval_cases i <;> interval_cases j <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def representation_24 : Full.checkRepresentation 24 (denominator 24) (weights 24) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro i hi j hj
    have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
    have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
    interval_cases i <;> interval_cases j <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def representation_25 : Full.checkRepresentation 25 (denominator 25) (weights 25) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro i hi j hj
    have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
    have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
    interval_cases i <;> interval_cases j <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def representation_26 : Full.checkRepresentation 26 (denominator 26) (weights 26) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro i hi j hj
    have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
    have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
    interval_cases i <;> interval_cases j <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def representation_27 : Full.checkRepresentation 27 (denominator 27) (weights 27) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro i hi j hj
    have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
    have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
    interval_cases i <;> interval_cases j <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def representation_28 : Full.checkRepresentation 28 (denominator 28) (weights 28) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro i hi j hj
    have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
    have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
    interval_cases i <;> interval_cases j <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def representation_29 : Full.checkRepresentation 29 (denominator 29) (weights 29) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro i hi j hj
    have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
    have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
    interval_cases i <;> interval_cases j <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def representation_30 : Full.checkRepresentation 30 (denominator 30) (weights 30) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro i hi j hj
    have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
    have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
    interval_cases i <;> interval_cases j <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def representation_31 : Full.checkRepresentation 31 (denominator 31) (weights 31) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro i hi j hj
    have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
    have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
    interval_cases i <;> interval_cases j <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def representation_32 : Full.checkRepresentation 32 (denominator 32) (weights 32) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro i hi j hj
    have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
    have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
    interval_cases i <;> interval_cases j <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def representation_33 : Full.checkRepresentation 33 (denominator 33) (weights 33) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro i hi j hj
    have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
    have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
    interval_cases i <;> interval_cases j <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def representation_34 : Full.checkRepresentation 34 (denominator 34) (weights 34) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro i hi j hj
    have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
    have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
    interval_cases i <;> interval_cases j <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def representation_35 : Full.checkRepresentation 35 (denominator 35) (weights 35) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro i hi j hj
    have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
    have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
    interval_cases i <;> interval_cases j <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def representation_36 : Full.checkRepresentation 36 (denominator 36) (weights 36) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro i hi j hj
    have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
    have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
    interval_cases i <;> interval_cases j <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def representation_37 : Full.checkRepresentation 37 (denominator 37) (weights 37) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro i hi j hj
    have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
    have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
    interval_cases i <;> interval_cases j <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def representation_38 : Full.checkRepresentation 38 (denominator 38) (weights 38) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro i hi j hj
    have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
    have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
    interval_cases i <;> interval_cases j <;> decide +kernel

end MO121687.ThreeData

end

section



namespace MO121687.ThreeData
open Finset

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def representation_39 : Full.checkRepresentation 39 (denominator 39) (weights 39) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro i hi j hj
    have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
    have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
    interval_cases i <;> interval_cases j <;> decide +kernel

end MO121687.ThreeData

end

section


namespace MO121687.Full
open ThreeData

theorem three_endpoints_checked : ThreeEndpoints := by
  intro n hn hn'
  interval_cases n
  · exact endpoint_of_checks 5 (denominator 5) (weights 5) (by decide) representation_5 check_5
  · exact endpoint_of_checks 6 (denominator 6) (weights 6) (by decide) representation_6 (ThreeFalling.check_implies_original (by decide) falling_6)
  · exact endpoint_of_checks 7 (denominator 7) (weights 7) (by decide) representation_7 (ThreeFalling.check_implies_original (by decide) falling_7)
  · exact endpoint_of_checks 8 (denominator 8) (weights 8) (by decide) representation_8 (ThreeFalling.check_implies_original (by decide) falling_8)
  · exact endpoint_of_checks 9 (denominator 9) (weights 9) (by decide) representation_9 (ThreeFalling.check_implies_original (by decide) falling_9)
  · exact endpoint_of_checks 10 (denominator 10) (weights 10) (by decide) representation_10 (ThreeFalling.check_implies_original (by decide) falling_10)
  · exact endpoint_of_checks 11 (denominator 11) (weights 11) (by decide) representation_11 (ThreeFalling.check_implies_original (by decide) falling_11)
  · exact endpoint_of_checks 12 (denominator 12) (weights 12) (by decide) representation_12 (ThreeFalling.check_implies_original (by decide) falling_12)
  · exact endpoint_of_checks 13 (denominator 13) (weights 13) (by decide) representation_13 (ThreeFalling.check_implies_original (by decide) falling_13)
  · exact endpoint_of_checks 14 (denominator 14) (weights 14) (by decide) representation_14 (ThreeFalling.check_implies_original (by decide) falling_14)
  · exact endpoint_of_checks 15 (denominator 15) (weights 15) (by decide) representation_15 (ThreeFalling.check_implies_original (by decide) falling_15)
  · exact endpoint_of_checks 16 (denominator 16) (weights 16) (by decide) representation_16 (ThreeFalling.check_implies_original (by decide) falling_16)
  · exact endpoint_of_checks 17 (denominator 17) (weights 17) (by decide) representation_17 (ThreeFalling.check_implies_original (by decide) falling_17)
  · exact endpoint_of_checks 18 (denominator 18) (weights 18) (by decide) representation_18 (ThreeFalling.check_implies_original (by decide) falling_18)
  · exact endpoint_of_checks 19 (denominator 19) (weights 19) (by decide) representation_19 (ThreeFalling.check_implies_original (by decide) falling_19)
  · exact endpoint_of_checks 20 (denominator 20) (weights 20) (by decide) representation_20 (ThreeFalling.check_implies_original (by decide) falling_20)
  · exact endpoint_of_checks 21 (denominator 21) (weights 21) (by decide) representation_21 (ThreeFalling.check_implies_original (by decide) falling_21)
  · exact endpoint_of_checks 22 (denominator 22) (weights 22) (by decide) representation_22 (ThreeFalling.check_implies_original (by decide) falling_22)
  · exact endpoint_of_checks 23 (denominator 23) (weights 23) (by decide) representation_23 (ThreeFalling.check_implies_original (by decide) falling_23)
  · exact endpoint_of_checks 24 (denominator 24) (weights 24) (by decide) representation_24 (ThreeFalling.check_implies_original (by decide) falling_24)
  · exact endpoint_of_checks 25 (denominator 25) (weights 25) (by decide) representation_25 (ThreeFalling.check_implies_original (by decide) falling_25)
  · exact endpoint_of_checks 26 (denominator 26) (weights 26) (by decide) representation_26 (ThreeFalling.check_implies_original (by decide) falling_26)
  · exact endpoint_of_checks 27 (denominator 27) (weights 27) (by decide) representation_27 (ThreeFalling.check_implies_original (by decide) falling_27)
  · exact endpoint_of_checks 28 (denominator 28) (weights 28) (by decide) representation_28 (ThreeFalling.check_implies_original (by decide) falling_28)
  · exact endpoint_of_checks 29 (denominator 29) (weights 29) (by decide) representation_29 (ThreeFalling.check_implies_original (by decide) falling_29)
  · exact endpoint_of_checks 30 (denominator 30) (weights 30) (by decide) representation_30 (ThreeFalling.check_implies_original (by decide) falling_30)
  · exact endpoint_of_checks 31 (denominator 31) (weights 31) (by decide) representation_31 (ThreeFalling.check_implies_original (by decide) falling_31)
  · exact endpoint_of_checks 32 (denominator 32) (weights 32) (by decide) representation_32 (ThreeFalling.check_implies_original (by decide) falling_32)
  · exact endpoint_of_checks 33 (denominator 33) (weights 33) (by decide) representation_33 (ThreeFalling.check_implies_original (by decide) falling_33)
  · exact endpoint_of_checks 34 (denominator 34) (weights 34) (by decide) representation_34 (ThreeFalling.check_implies_original (by decide) falling_34)
  · exact endpoint_of_checks 35 (denominator 35) (weights 35) (by decide) representation_35 (ThreeFalling.check_implies_original (by decide) falling_35)
  · exact endpoint_of_checks 36 (denominator 36) (weights 36) (by decide) representation_36 (ThreeFalling.check_implies_original (by decide) falling_36)
  · exact endpoint_of_checks 37 (denominator 37) (weights 37) (by decide) representation_37 (ThreeFalling.check_implies_original (by decide) falling_37)
  · exact endpoint_of_checks 38 (denominator 38) (weights 38) (by decide) representation_38 (ThreeFalling.check_implies_original (by decide) falling_38)
  · exact endpoint_of_checks 39 (denominator 39) (weights 39) (by decide) representation_39 (ThreeFalling.check_implies_original (by decide) falling_39)

end MO121687.Full

end

section


namespace MO121687.FiniteGrid.Packed

/-- Wide radix packed integer costs for all degrees at once. -/
structure Param where
  bits : ℕ
  base : ℕ
  limit : ℕ
  guard : ℕ
  pad : ℕ

def param (g : ℕ) : Param :=
  let k := 24*g+32
  let B := 2^k
  let geom := (B^(3*g+1)-1)/(B-1)
  ⟨k,B,B^(3*g+1),geom*(B/2),geom*(B/8)⟩

def clean (p : Param) (x : ℕ) : Bool :=
  x< p.limit && (x &&& p.guard == 0)

def ge (p : Param) (x y : ℕ) : Bool :=
  clean p x && clean p y && ((p.guard+x-y) &&& p.guard == p.guard)

def minimum (p : Param) (x y : ℕ) : ℕ :=
  let sel := (p.guard+x-y) &&& p.guard
  let m := sel - (sel >>> (p.bits-1))
  x ^^^ ((x ^^^ y) &&& m)

def wt (r : Record) (i j : ℕ) :=
  if r.pointwise then 1 else r.us[i]?.getD 0 * r.vs[j]?.getD 0

def atomBound (p : Param) (r : Record) (i j : ℕ) : Bool :=
  wt r i j*r.g^2*(r.g+1)^(3*r.g) < p.base/2

def atom (p : Param) (r : Record) (i j : ℕ) : ℕ × ℕ :=
  let g := r.g
  let u := r.a+i
  let v := r.c+j
  let L := 2*u+v
  let A := 1+(g-1)*p.base
  let B := 1+g*p.base
  let w := wt r i j
  (w*g^2*A^L, w*((g-u)*(g-v)*B^L+u*(g-v)*B^(L-2)+(g-u)*v*B^(L-1)+u*v*B^(L-3)))

def stepOK (p : Param) (r : Record) (i j q sx sy best next : ℕ) : Bool :=
  decide (atomBound p r i j=true ∧ clean p (atom p r i j).1=true ∧
    clean p (atom p r i j).2=true ∧ clean p q=true ∧ clean p sx=true ∧
    clean p sy=true ∧ ge p best next=true ∧ ge p (q+sx) (next+sy)=true)

/-- Columns are held in descending order, preceded by the empty suffix. -/
def sweep (p : Param) (r : Record) (i : ℕ) : Nat → List ℕ → ℕ → ℕ → ℕ → Bool × List ℕ
  | 0,_,_,_,_ => (true,[])
  | k+1,[],_,_,_ => (false,[])
  | k+1,q::qs,s,t,best =>
    let cell := atom p r i k
    let sx := s+cell.1
    let sy := t+cell.2
    let next := minimum p best (q+sx-sy)
    let rest := sweep p r i k qs sx sy next
    (stepOK p r i k q sx sy best next && rest.1, next::rest.2)

def walk (p : Param) (r : Record) : ℕ → ℕ → List ℕ → Bool
  | 0,_,prev => ge p (prev.getLastD 0) p.pad
  | k+1,i,_::qs =>
    let row := sweep p r i r.w qs 0 0 p.pad
    row.1 && walk p r k (i+1) (p.pad::row.2)
  | _+1,_,[] => false

def pointCells (p : Param) (r : Record) : Bool :=
  (List.range r.h).all fun i => (List.range r.w).all fun j =>
    let c:=atom p r i j
    atomBound p r i j && ge p c.1 c.2

def packedCheck (r : Record) :=
  let p := param r.g
  if r.pointwise then pointCells p r else
    walk p r r.h 0 (List.replicate (r.w+1) p.pad)

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.GridDP.Fast

/-- Compose a single checked row, without normalizing earlier dynamic rows. -/
theorem checkedStep (b : ℕ) (w : Grid) (i : ℕ) (prev next : Array ℤ)
    (hprev : rows b w i = prev) (hnext : (scan b (w i) prev b).values = next) :
    rows b w (i+1) = next := by
  change (scan b (w i) (rows b w i) b).values = next
  rw [hprev,hnext]

theorem check_of_last (a b : ℕ) (w : Grid) (last : Array ℤ)
    (heq : rows b w a = last) (hpos : 0 ≤ read last b) : check a b w = true := by
  unfold check
  rw [heq]
  exact decide_eq_true hpos

/-- Local cell equations for an externally suggested row. Values in both arrays
use reversed column order. Verification is linear in the width. -/
def CellRow (b : ℕ) (w : ℕ → ℤ) (prev next q : Array ℤ) : Prop :=
  next.size = b+1 ∧ read q 0 = 0 ∧ read next 0 = read prev 0 ∧
  ∀ k ∈ Finset.range b,
    read q (k+1) = read q k + w (b-1-k) ∧
    read next (k+1) = min (read next k) (read prev (k+1) + read q (k+1))

instance (b : ℕ) (w : ℕ → ℤ) (prev next q : Array ℤ) : Decidable (CellRow b w prev next q) := by
  unfold CellRow
  infer_instance

theorem scan_eq_of_cellRow (b : ℕ) (w : ℕ → ℤ) (prev next q : Array ℤ)
    (h : CellRow b w prev next q) : (scan b w prev b).values = next := by
  obtain ⟨hs,hq0,hp0,hsteps⟩ := h
  have aux : ∀ k ≤ b, (scan b w prev k).cost = read q k ∧
      read (scan b w prev k).values k = read next k := by
    intro k hk
    induction k with
    | zero => exact ⟨hq0.symm,by simpa [scan,read] using hp0.symm⟩
    | succ k ih =>
      obtain ⟨hc,hv⟩ := ih (by omega)
      obtain ⟨hcost,hval⟩ := hsteps k (Finset.mem_range.mpr (by omega))
      have hc' : (scan b w prev (k+1)).cost = read q (k+1) := by
        change (scan b w prev k).cost + w (b-1-k) = _
        rw [hc,hcost]
      exact ⟨hc',by rw [scan_last,hv,hc',hval]⟩
  apply Array.ext (by rw [scan_size,hs])
  intro i hi hj
  have hi' : i ≤ b := by have := scan_size b w prev b; omega
  have hv := (scan_stable b w prev hi').trans (aux i hi').2
  simpa only [read,getElem?_pos (scan b w prev b).values i hi,
    getElem?_pos next i hj,Option.getD_some] using hv

end MO121687.GridDP.Fast

namespace MO121687.FiniteGrid
open MO121687.TopBox MO121687.GridDP

def recordGrid (r : Record) (d : ℕ) : Grid :=
  fun i j => (weight r.us i : ℤ)*weight r.vs j*cachedGap r.g d (r.a+i) (r.c+j)

/-- The boundary of the last certified row proves the record's executable
check without reducing its previous rows during elaboration. -/
theorem coreCheck_of_last (r : Record) (d : ℕ) (hp : r.pointwise = false)
    (last : Array ℤ) (hr : Fast.rows r.w (recordGrid r d) r.h = last)
    (hs : 0 ≤ Fast.read last r.w) : coreCheck r d = true := by
  simp only [coreCheck,hp,Bool.false_eq_true,ite_false]
  exact Fast.check_of_last _ _ _ _ hr hs

end MO121687.FiniteGrid

end

section


namespace MO121687.GridDP.Fast
open Finset

/-- Every valid Bellman lower-bound table is bounded above by the computed
table. This allows compact certificates other than literal row values. -/
theorem check_of_valid {a b : ℕ} {W P : Grid} (hP : Valid a b W P) : check a b W = true := by
  obtain ⟨h0,hmono,hstep,hfin⟩ := hP
  have lower : ∀ i ≤ a, ∀ k ≤ b, P i (b-k) ≤ read (rows b W i) k := by
    intro i hi
    induction i with
    | zero =>
      intro k hk
      have h := h0 (b-k) (mem_range.mpr (by omega))
      simpa [rows,read,show k< b+1 by omega] using h
    | succ i prev =>
      intro k hk
      have hia : i ∈ range a := mem_range.mpr (by omega)
      change P (i+1) (b-k) ≤ read (scan b (W i) (rows b W i) b).values k
      rw [scan_stable _ _ _ hk]
      induction k with
      | zero =>
        have hs := hstep i hia b (mem_range.mpr (by omega))
        rw [suffix_end,add_zero] at hs
        have hp := prev (by omega) 0 (Nat.zero_le _)
        rw [Nat.sub_zero] at hp
        simpa [scan,read] using hs.trans hp
      | succ k ih =>
        rw [scan_last,scan_cost _ _ _ _ hk]
        apply le_min
        · have hbound : b-(k+1)< b := by omega
          have hs := hmono i hia (b-(k+1)) (mem_range.mpr hbound)
          rw [show b-(k+1)+1=b-k by omega] at hs
          exact hs.trans (ih (by omega))
        · exact (hstep i hia (b-(k+1)) (mem_range.mpr (by omega))).trans
            (add_le_add (prev (by omega) (k+1) hk) le_rfl)
  apply decide_eq_true
  exact hfin.trans (by simpa using lower a le_rfl b le_rfl)

def tailState (b : ℕ) (f : ℕ → ℤ) : ℕ → ℤ × Bool
  | 0 => (0,true)
  | k+1 =>
    let p := tailState b f k
    let v := p.1 + f (b-1-k)
    (v, p.2 && decide (0 ≤ v))

def tailPass (b : ℕ) (f : ℕ → ℤ) : Bool := (tailState b f b).2

theorem tailPass_sound {b i : ℕ} {f : Grid} (h : tailPass b (f i) = true) :
    ∀ j ≤ b, 0 ≤ suffix b f i j := by
  have hs : ∀ k ≤ b, (tailState b (f i) k).1 = suffix b f i (b-k) := by
    intro k hk
    induction k with
    | zero => simp [tailState,suffix_end]
    | succ k ih =>
      change (tailState b (f i) k).1 + f i (b-1-k) = _
      rw [ih (by omega),suffix_adj b f i (b-(k+1)) (by omega)]
      rw [show b-(k+1)+1=b-k by omega,show b-1-k=b-(k+1) by omega]
  have hp : ∀ k, (tailState b (f i) k).2 = true →
      ∀ m ≤ k, 0 ≤ (tailState b (f i) m).1 := by
    intro k hk m hm
    induction k with
    | zero =>
      have he : m=0 := by omega
      subst m
      exact le_rfl
    | succ k ih =>
      obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hk
      rcases Nat.lt_or_ge k m with hkm|hmk
      · have : m=k+1 := by omega
        subst m
        exact of_decide_eq_true hr
      · exact ih hl hmk
  intro j hj
  have H := hp b h (b-j) (Nat.sub_le _ _)
  rwa [hs _ (Nat.sub_le _ _),show b-(b-j)=j by omega] at H

theorem check_of_row_tails {a b : ℕ} {W : Grid}
    (hr : ∀ i < a, tailPass b (W i) = true) : check a b W = true := by
  apply check_of_valid (P:=fun _ _ => 0)
  refine ⟨by simp,by simp,?_,by simp⟩
  intro i hi j hj
  simpa using tailPass_sound (hr i (mem_range.mp hi)) j (mem_range_succ_iff.mp hj)

theorem check_of_column_tails {a b : ℕ} {W : Grid}
    (hc : ∀ j < b, tailPass a (fun i => W i j) = true) : check a b W = true := by
  let V : Grid := fun j i => W i j
  let T : Grid := fun i j => suffix a V j i
  have ht : ∀ i ≤ a, ∀ j < b, 0 ≤ T i j := fun i hi j hj =>
    tailPass_sound (f:=V) (i:=j) (hc j hj) i hi
  have hlin (i : ℕ) (hi : i< a) (j : ℕ) :
      suffix b T i j = suffix b T (i+1) j + suffix b W i j := by
    unfold suffix
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v hv
    by_cases h : j ≤ v
    · simp only [h,ite_true]
      exact suffix_adj a V v i hi
    · simp [h]
  apply check_of_valid (P:=fun i j => -(suffix b T i j))
  refine ⟨?_,?_,?_,?_⟩
  · intro j _
    apply neg_nonpos.mpr
    apply sum_nonneg
    intro v hv
    by_cases hjv : j ≤ v
    · simpa [hjv] using ht 0 (by omega) v (mem_range.mp hv)
    · simp [hjv]
  · intro i hi j hj
    have he := suffix_adj b T (i+1) j (mem_range.mp hj)
    have non := ht (i+1) (mem_range.mp hi) j (mem_range.mp hj)
    linarith
  · intro i hi j _
    have he := hlin i (mem_range.mp hi) j
    linarith
  · have : suffix b T a 0 = 0 := by
      unfold suffix
      apply sum_eq_zero
      intro j _
      simp [T,suffix_end]
    simp [this]

end MO121687.GridDP.Fast

namespace MO121687.FiniteGrid
open MO121687.GridDP MO121687.TopBox

theorem coreCheck_of_row_tails (r : Record) (d : ℕ) (hp : r.pointwise = false)
    (h : ∀ i < r.h, Fast.tailPass r.w (recordGrid r d i) = true) :
    coreCheck r d = true := by
  simp only [coreCheck,hp,Bool.false_eq_true,ite_false]
  exact Fast.check_of_row_tails h

theorem coreCheck_of_column_tails (r : Record) (d : ℕ) (hp : r.pointwise = false)
    (h : ∀ j < r.w, Fast.tailPass r.h (fun i => recordGrid r d i j) = true) :
    coreCheck r d = true := by
  simp only [coreCheck,hp,Bool.false_eq_true,ite_false]
  exact Fast.check_of_column_tails h

end MO121687.FiniteGrid

end

section


namespace MO121687.FiniteGrid.Packed
open MO121687.GridDP

/-- The nonempty suffix entries of each row, listed in descending column order. -/
def suffixEntries (r : Record) : ℕ → List ℕ
  | 0 => List.replicate r.w (param r.g).pad
  | i+1 => (sweep (param r.g) r i r.w (suffixEntries r i) 0 0 (param r.g).pad).2

private theorem walk_trace (r : Record) (k i : ℕ)
    (ok : walk (param r.g) r k i ((param r.g).pad :: suffixEntries r i)=true) :
    (∀ j, i ≤ j → j < i+k →
      (sweep (param r.g) r j r.w (suffixEntries r j) 0 0 (param r.g).pad).1=true) ∧
    ge (param r.g) (((param r.g).pad :: suffixEntries r (i+k)).getLastD 0) (param r.g).pad=true := by
  induction k generalizing i with
  | zero =>
    exact ⟨fun j hj hj' => by omega,by simpa only [walk,Nat.add_zero] using ok⟩
  | succ k ih =>
    change (_ && walk (param r.g) r k (i+1) ((param r.g).pad :: suffixEntries r (i+1)))=true at ok
    obtain ⟨hrow,ht⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hrows,hend⟩ := ih (i+1) ht
    refine ⟨?_,by simpa only [show i+(k+1)=i+1+k by omega] using hend⟩
    intro j hlow hhigh
    by_cases he : i=j
    · subst j; exact hrow
    · exact hrows j (by omega) (by omega)

/-- A successful walk supplies a Bellman lower bound in any single degree.
The row decoder and comparison facts come from the packed arithmetic lemmas. -/
theorem check_of_walk (r : Record) (d : ℕ)
    (v : List ℕ → ℕ → ℤ) (bias : ℤ)
    (initial : ∀ k≤ r.w, v (List.replicate (r.w+1) (param r.g).pad) k=bias)
    (final : ∀ qs : List ℕ, qs.length=r.w →
      ge (param r.g) (((param r.g).pad::qs).getLastD 0) (param r.g).pad=true →
      bias≤ v ((param r.g).pad::qs) r.w)
    (row : ∀ i, i< r.h → ∀ qs : List ℕ, qs.length=r.w →
      (sweep (param r.g) r i r.w qs 0 0 (param r.g).pad).1=true →
      let ns := (sweep (param r.g) r i r.w qs 0 0 (param r.g).pad).2
      ns.length=r.w ∧
      (∀ j< r.w, v ((param r.g).pad::ns) (r.w-j) ≤ v ((param r.g).pad::ns) (r.w-(j+1))) ∧
      (∀ j≤ r.w, v ((param r.g).pad::ns) (r.w-j) ≤ v ((param r.g).pad::qs) (r.w-j) +
        suffix r.w (recordGrid r d) i j))
    (ok : walk (param r.g) r r.h 0 (List.replicate (r.w+1) (param r.g).pad)=true) :
    Fast.check r.h r.w (recordGrid r d)=true := by
  obtain ⟨checks,hend⟩ := walk_trace r r.h 0 ok
  simp only [Nat.zero_add] at checks hend
  have lengths (i : ℕ) (hi : i≤ r.h) : (suffixEntries r i).length=r.w := by
    induction i with
    | zero => simp [suffixEntries]
    | succ i ih =>
      exact (row i (by omega) (suffixEntries r i) (ih (by omega))
        (checks i (Nat.zero_le _) (by omega))).1
  let P : Grid := fun i j => v ((param r.g).pad::suffixEntries r i) (r.w-j)-bias
  apply Fast.check_of_valid (P:=P)
  refine ⟨?_,?_,?_,?_⟩
  · intro j _
    exact sub_nonpos.mpr (initial (r.w-j) (Nat.sub_le _ _)).le
  · intro i hi j hj
    have hi' := Finset.mem_range.mp hi
    have hr := row i hi' _ (lengths i hi'.le) (checks i (Nat.zero_le _) hi')
    exact sub_le_sub_right (hr.2.1 j (Finset.mem_range.mp hj)) _
  · intro i hi j hj
    have hi' := Finset.mem_range.mp hi
    have hr := row i hi' _ (lengths i hi'.le) (checks i (Nat.zero_le _) hi')
    have hh := sub_le_sub_right (hr.2.2 j (Finset.mem_range_succ_iff.mp hj)) bias
    exact hh.trans_eq (by dsimp [P]; ring)
  · have hf := final (suffixEntries r r.h) (lengths _ le_rfl) hend
    simpa only [P,Nat.sub_zero,sub_nonneg] using hf

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.Radix

open Finset

/-- Low digit first, including explicit trailing zero slots. -/
def enc (B : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0,_ => 0
  | n+1,f => f 0+B*enc B n (fun i => f (i+1))

theorem enc_add (B n : ℕ) (f h : ℕ → ℕ) :
    enc B n (fun i => f i+h i) = enc B n f + enc B n h := by
  induction n generalizing f h with
  | zero => simp [enc]
  | succ n ih => simp only [enc,ih,Nat.mul_add]; omega

theorem enc_congr (B n : ℕ) {f h : ℕ → ℕ} (he : ∀ i< n, f i=h i) :
    enc B n f = enc B n h := by
  induction n generalizing f h with
  | zero => rfl
  | succ n ih => rw [enc,enc,he 0 (by omega),ih (by intro i hi; exact he (i+1) (by omega))]

theorem enc_sum (B n : ℕ) (f : ℕ → ℕ) :
    enc B n f = ∑ j ∈ range n, f j*B^j := by
  induction n generalizing f with
  | zero => simp [enc]
  | succ n ih =>
    rw [enc,ih,sum_range_succ',Finset.mul_sum]
    simp only [pow_zero,mul_one]
    rw [Nat.add_comm]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [pow_succ]
    ring

def digit (B x i : ℕ) := x/B^i%B

theorem digit_enc (B n : ℕ) (hB : 0< B) (f : ℕ → ℕ)
    (hf : ∀ i< n, f i< B) (i : ℕ) (hi : i< n) : digit B (enc B n f) i=f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [digit,enc,Nat.mod_eq_of_lt (hf 0 (by omega))]
    | succ i =>
      have hs := ih (fun j => f (j+1)) (fun j hj => hf (j+1) (by omega)) i (by omega)
      simpa only [digit,enc,pow_succ',←Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hB,Nat.div_eq_of_lt (hf 0 (by omega)),Nat.zero_add] using hs

theorem guard_bit (k n i : ℕ) (hi : i< n) (f : ℕ → ℕ)
    (hf : ∀ i< n,f i<2^(k+1)) :
    (enc (2^(k+1)) n f).testBit (k+(k+1)*i) = (f i).testBit k := by
  have he := digit_enc (2^(k+1)) n (by positivity) f hf i hi
  have hb := congrArg (fun q : ℕ => q.testBit k) he
  rw [Nat.testBit_add]
  simpa only [digit,←pow_mul,Nat.testBit_mod_two_pow,
    show decide (k< k+1)=true by simp,Bool.true_and] using hb

theorem enc_digit (B : ℕ) (hB : 0< B) (n x : ℕ) (hx : x< B^n) :
    enc B n (digit B x)=x := by
  induction n generalizing x with
  | zero => simp [enc] at *; omega
  | succ n ih =>
    have ht : x/B < B^n := (Nat.div_lt_iff_lt_mul hB).mpr (by simpa [pow_succ] using hx)
    have he : enc B n (fun i => digit B x (i+1)) = enc B n (digit B (x/B)) := by
      apply enc_congr
      intro i _
      simp [digit,pow_succ',Nat.div_div_eq_div_mul]
    rw [enc,he,ih _ ht]
    simp [digit,Nat.mod_add_div]

theorem guard_geom (B H n : ℕ) (hb : 1< B) :
    enc B n (fun _ => H) = (B^n-1)/(B-1)*H := by
  have hsum := geom_sum_mul_of_one_le (Nat.le_of_lt hb) n
  have he := Nat.div_eq_of_eq_mul_left (by omega : 0< B-1) hsum.symm
  rw [he,enc_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  exact Nat.mul_comm _ _

/-- A guard-bit comparison proves every represented inequality simultaneously.
The numerical verifier supplies bounds on its two unsigned slot operands. -/
theorem guard_sound (k n : ℕ) (f h : ℕ → ℕ)
    (hf : ∀ i< n, f i<2^k) (hh : ∀ i< n,h i<2^k)
    (hc : let B:=2^(k+1)
          let guard:=enc B n (fun _ => 2^k)
          (guard+enc B n f-enc B n h) &&& guard=guard) :
    ∀ i< n,h i≤ f i := by
  let H := 2^k
  let B := 2^(k+1)
  let C := fun i => H+f i-h i
  have hH : 0< H := pow_pos (by decide) _
  have hB : B=H*2 := by simp [B,H,pow_succ]
  have hC : ∀ i< n,C i< B := by
    intro i hi
    have hfi := hf i hi
    change f i< H at hfi
    dsimp only [C]
    omega
  have he : enc B n C+enc B n h = enc B n (fun _ => H)+enc B n f := by
    rw [←enc_add,←enc_add]
    apply enc_congr
    intro i hi
    have hhi := hh i hi
    change h i< H at hhi
    dsimp [C]
    omega
  have he' : enc B n (fun _ => H)+enc B n f-enc B n h=enc B n C := by omega
  change (enc B n (fun _ => H)+enc B n f-enc B n h) &&& enc B n (fun _ => H)=
      enc B n (fun _ => H) at hc
  rw [he'] at hc
  intro i hi
  have hbit := congrArg (fun x : ℕ => x.testBit (k+(k+1)*i)) hc
  have hG := guard_bit k n i hi (fun _ => H) (fun j _ => by change H< B; omega)
  have hs := guard_bit k n i hi C hC
  dsimp only [B] at hbit
  simp only [Nat.testBit_and,hG,hs] at hbit
  have ht : H.testBit k=true := by simp [H]
  rw [ht,Bool.and_true] at hbit
  rw [Nat.testBit_eq_decide_div_mod_eq] at hbit
  have hm := of_decide_eq_true hbit
  by_contra hnot
  have hlt : C i<2^k := by dsimp [C,H]; omega
  rw [Nat.div_eq_of_lt hlt] at hm
  omega

end MO121687.Radix

end

section


namespace MO121687.FiniteGrid.Packed
open MO121687.Radix

abbrev slots (g : ℕ) := 3*g+1
abbrev lowBits (g : ℕ) := 24*g+31
abbrev half (g : ℕ) := 2^(lowBits g)

theorem base_eq (g : ℕ) : (param g).base=2^(lowBits g+1) := rfl

theorem base_double (g : ℕ) : (param g).base=half g*2 := by
  rw [base_eq,pow_succ]

theorem guard_eq (g : ℕ) :
    (param g).guard=enc (param g).base (slots g) (fun _ => half g) := by
  have b2 : 1<(param g).base := by rw [base_double]; have : 0< half g := pow_pos (by decide) _; omega
  rw [guard_geom _ _ _ b2]
  have hm : (param g).base/2=half g := by rw [base_double,Nat.mul_div_cancel _ (by decide : 0<2)]
  change _*((param g).base/2)=_ * half g
  rw [hm]
  rfl

theorem clean_spec {g x : ℕ} (h : clean (param g) x=true) :
    x<(param g).base^(slots g) ∧
    ∀ d< slots g,digit (param g).base x d< half g := by
  simp only [clean,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  refine ⟨h.1,?_⟩
  intro i hi
  let B := (param g).base
  let H := half g
  have Hp : 0< H := pow_pos (by decide) _
  have Htwo : B=H*2 := base_double g
  have Bp : 0< B := by omega
  have hlim : x< B^(slots g) := h.1
  have hr := enc_digit B Bp (slots g) x hlim
  have hb := congrArg (fun q : ℕ => q.testBit (lowBits g+(lowBits g+1)*i)) h.2
  have hg := guard_bit (lowBits g) (slots g) i hi (fun _ => H)
    (fun j _ => by change H< B; omega)
  have hv := guard_bit (lowBits g) (slots g) i hi (digit B x)
    (fun j _ => Nat.mod_lt _ Bp)
  change (enc B (slots g) (fun _ => H)).testBit _=_ at hg
  change (enc B (slots g) (digit B x)).testBit _=_ at hv
  rw [hr] at hv
  rw [Nat.testBit_and,guard_eq g,hg,hv] at hb
  have ht : H.testBit (lowBits g)=true := by simp [H,half]
  rw [ht,Bool.and_true] at hb
  have hfalse : (digit B x i).testBit (lowBits g)=false := by simpa using hb
  rw [Nat.testBit_eq_decide_div_mod_eq] at hfalse
  have hm := of_decide_eq_false hfalse
  have hbnd : digit B x i< B := Nat.mod_lt _ Bp
  by_contra hh
  have hdiv : digit B x i/H = 1 := by
    have hlo : 1≤ digit B x i/H := (Nat.le_div_iff_mul_le Hp).mpr (by simpa [H,B] using Nat.le_of_not_gt hh)
    have hup : digit B x i/H<2 := (Nat.div_lt_iff_lt_mul Hp).mpr (by omega)
    omega
  change digit B x i / H % 2 ≠ 1 at hm
  rw [hdiv] at hm
  omega

set_option maxHeartbeats 3000000 in
theorem ge_spec {g x y : ℕ} (h : ge (param g) x y=true) :
    clean (param g) x=true ∧ clean (param g) y=true ∧
    ∀ d< slots g,digit (param g).base y d ≤ digit (param g).base x d := by
  simp only [ge,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨hx,hy⟩,hcmp⟩ := h
  obtain ⟨xl,xd⟩ := clean_spec hx
  obtain ⟨yl,yd⟩ := clean_spec hy
  refine ⟨hx,hy,?_⟩
  have bp : 0<(param g).base := by rw [base_eq]; positivity
  let B := (param g).base
  let G := enc B (slots g) (fun _ => half g)
  let A := enc B (slots g) (digit B x)
  let C := enc B (slots g) (digit B y)
  have hG : G=(param g).guard := (guard_eq g).symm
  have hA : A=x := enc_digit B bp _ _ xl
  have hC : C=y := enc_digit B bp _ _ yl
  have he : (G+A-C) &&& G=G := by rw [hG,hA,hC]; exact hcmp
  exact guard_sound (lowBits g) (slots g) (digit B x) (digit B y) xd yd he

theorem digit_add_clean {g x y d : ℕ} (hx : clean (param g) x=true)
    (hy : clean (param g) y=true) (hd : d< slots g) :
    digit (param g).base (x+y) d=digit (param g).base x d+digit (param g).base y d := by
  obtain ⟨xl,xd⟩ := clean_spec hx
  obtain ⟨yl,yd⟩ := clean_spec hy
  let B := (param g).base
  have bp : 0< B := by dsimp [B]; rw [base_eq]; positivity
  have he := enc_add B (slots g) (digit B x) (digit B y)
  rw [enc_digit _ bp _ _ xl,enc_digit _ bp _ _ yl] at he
  change digit B (x+y) d=_
  rw [←he,digit_enc _ _ bp _ _ _ hd]
  intro j hj
  have h1 := xd j hj
  have h2 := yd j hj
  change digit B x j + digit B y j < B
  have hB : B=half g*2 := base_double g
  change digit B x j< half g at h1
  change digit B y j< half g at h2
  omega

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

def capRecord (g U V : ℕ) : Record :=
  ⟨g,0,0,g+1,g+1,U,V,#[],#[],true⟩

def packedCap (g U V : ℕ) : Bool :=
  let p := param g
  let r := capRecord g U V
  (List.range (g+1)).all fun i => (List.range (g+1)).all fun j =>
    if U< i ∨ V< j then
      let c := atom p r i j
      atomBound p r i j && ge p c.1 c.2
    else true

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed
open Finset
open MO121687.TopBox (cachedGap)

private def term (a e d : ℕ) := e.choose d * a^d

def atomPos (r : Record) (i j d : ℕ) : ℕ :=
  let g := r.g
  let L := 2*(r.a+i)+(r.c+j)
  wt r i j*g^2*term (g-1) L d

def atomNeg (r : Record) (i j d : ℕ) : ℕ :=
  let g := r.g
  let u := r.a+i
  let v := r.c+j
  let L := 2*u+v
  wt r i j*((g-u)*(g-v)*term g L d+u*(g-v)*term g (L-2) d+
    (g-u)*v*term g (L-1) d+u*v*term g (L-3) d)

private theorem pow_pack (a B e D : ℕ) (he : e≤ D) :
    (1+a*B)^e = ∑ d ∈ range (D+1), term a e d*B^d := by
  calc
    _ = ∑ d ∈ range (e+1), term a e d*B^d := by
      rw [add_comm 1,add_pow]
      apply sum_congr rfl
      intro d _
      simp [term,mul_pow,mul_assoc,mul_left_comm,mul_comm]
    _ = _ := by
      apply sum_subset (range_mono (by omega))
      intro d _ hd
      rw [mem_range] at hd
      simp [term,Nat.choose_eq_zero_of_lt (by omega : e< d)]

theorem atom_fst_eq_sum (p : Param) (r : Record) (i j : ℕ)
    (hu : r.a+i≤ r.g) (hv : r.c+j≤ r.g) :
    (atom p r i j).1 = ∑ d ∈ range (3*r.g+1), atomPos r i j d*p.base^d := by
  dsimp only [atom,atomPos]
  rw [pow_pack _ _ _ (3*r.g) (by omega),mul_sum]
  apply sum_congr rfl
  intro d _
  ac_rfl

theorem atom_snd_eq_sum (p : Param) (r : Record) (i j : ℕ)
    (hu : r.a+i≤ r.g) (hv : r.c+j≤ r.g) :
    (atom p r i j).2 = ∑ d ∈ range (3*r.g+1), atomNeg r i j d*p.base^d := by
  dsimp only [atom,atomNeg]
  rw [pow_pack _ _ _ (3*r.g) (by omega),pow_pack _ _ _ (3*r.g) (by omega),
    pow_pack _ _ _ (3*r.g) (by omega),pow_pack _ _ _ (3*r.g) (by omega)]
  simp only [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro d _
  ring

theorem atom_signed (r : Record) (i j d : ℕ) :
    (atomPos r i j d:ℤ) - atomNeg r i j d =
      (wt r i j:ℤ)*cachedGap r.g d (r.a+i) (r.c+j) := by
  simp only [atomPos,atomNeg,term,cachedGap,MO121687.CertifiedChoose.choose_eq,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_add]
  ring

theorem atom_signed_recordGrid (r : Record) (i j d : ℕ) (hp : r.pointwise=false) :
    (atomPos r i j d:ℤ) - atomNeg r i j d = recordGrid r d i j := by
  rw [atom_signed]
  simp [recordGrid,wt,MO121687.TopBox.weight,hp,mul_assoc]

/-- The sum of all positive-side radix coefficients is bounded by its value at one. -/
theorem atomPos_sum_le (r : Record) (i j : ℕ) (hu : r.a+i≤ r.g) (hv : r.c+j≤ r.g) :
    (∑ d ∈ range (3*r.g+1), atomPos r i j d) ≤ wt r i j*r.g^2*(r.g+1)^(3*r.g) := by
  let p : Param := { param r.g with base:=1 }
  have hh := atom_fst_eq_sum p r i j hu hv
  simp only [p,atom,mul_one,one_pow] at hh
  rw [← hh]
  apply Nat.mul_le_mul_left
  exact (Nat.pow_le_pow_left (by omega : 1+(r.g-1)≤ r.g+1) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

/-- The four nonnegative flags sum to g² before their powers are inserted. -/
theorem atomNeg_sum_le (r : Record) (i j : ℕ) (hu : r.a+i≤ r.g) (hv : r.c+j≤ r.g) :
    (∑ d ∈ range (3*r.g+1), atomNeg r i j d) ≤ wt r i j*r.g^2*(r.g+1)^(3*r.g) := by
  let p : Param := { param r.g with base:=1 }
  have hh := atom_snd_eq_sum p r i j hu hv
  simp only [p,atom,mul_one,one_pow] at hh
  rw [← hh]
  let g := r.g
  let u := r.a+i
  let v := r.c+j
  let L := 2*u+v
  let M := (g+1)^(3*g)
  have hL : L≤3*g := by dsimp [L,u,v,g]; omega
  have hP (e : ℕ) (he : e≤3*g) : (1+g)^e≤ M := by
    dsimp [M]
    rw [add_comm 1]
    exact Nat.pow_le_pow_right (by omega) he
  have hflag : (g-u)*(g-v)+u*(g-v)+(g-u)*v+u*v = g^2 := by
    calc
      _ = ((g-u)+u)*((g-v)+v) := by ring
      _ = _ := by rw [Nat.sub_add_cancel hu,Nat.sub_add_cancel hv]; ring
  change wt r i j*((g-u)*(g-v)*(1+g)^L+u*(g-v)*(1+g)^(L-2)+
    (g-u)*v*(1+g)^(L-1)+u*v*(1+g)^(L-3))≤ wt r i j*g^2*M
  calc
    _ ≤ wt r i j*((g-u)*(g-v)*M+u*(g-v)*M+(g-u)*v*M+u*v*M) := by
      apply Nat.mul_le_mul_left
      exact add_le_add (add_le_add (add_le_add (Nat.mul_le_mul_left _ (hP _ hL))
        (Nat.mul_le_mul_left _ (hP _ (by omega)))) (Nat.mul_le_mul_left _ (hP _ (by omega))))
        (Nat.mul_le_mul_left _ (hP _ (by omega)))
    _ = wt r i j*((g-u)*(g-v)+u*(g-v)+(g-u)*v+u*v)*M := by ring
    _ = _ := by rw [hflag]

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed
open MO121687.Radix MO121687.TopBox Finset

theorem digits_atom (r : Record) (i j d : ℕ) (hu : r.a+i≤ r.g) (hv : r.c+j≤ r.g)
    (hd : d< slots r.g) (hb : atomBound (param r.g) r i j=true) :
    digit (param r.g).base (atom (param r.g) r i j).1 d=atomPos r i j d ∧
    digit (param r.g).base (atom (param r.g) r i j).2 d=atomNeg r i j d := by
  let B := (param r.g).base
  have bp : 0< B := by dsimp only [B]; rw [base_eq]; positivity
  have hbound : wt r i j*r.g^2*(r.g+1)^(3*r.g)< B/2 := of_decide_eq_true hb
  have hB : B/2≤ B := Nat.div_le_self _ _
  have hpos := atomPos_sum_le r i j hu hv
  have hneg := atomNeg_sum_le r i j hu hv
  rw [atom_fst_eq_sum _ _ _ _ hu hv,atom_snd_eq_sum _ _ _ _ hu hv,←enc_sum,←enc_sum]
  constructor
  · apply digit_enc _ _ bp _ _ _ hd
    intro t ht
    have hh := Finset.single_le_sum (fun z _ => Nat.zero_le (atomPos r i j z)) (mem_range.mpr ht)
    exact lt_of_le_of_lt (hh.trans hpos) (hbound.trans_le hB)
  · apply digit_enc _ _ bp _ _ _ hd
    intro t ht
    have hh := Finset.single_le_sum (fun z _ => Nat.zero_le (atomNeg r i j z)) (mem_range.mpr ht)
    exact lt_of_le_of_lt (hh.trans hneg) (hbound.trans_le hB)

theorem cell_gap (r : Record) (i j d : ℕ) (hp : r.pointwise=true)
    (hu : r.a+i≤ r.g) (hv : r.c+j≤ r.g) (hd : d< slots r.g)
    (hb : atomBound (param r.g) r i j=true)
    (h : ge (param r.g) (atom (param r.g) r i j).1 (atom (param r.g) r i j).2=true) :
    0≤ cachedGap r.g d (r.a+i) (r.c+j) := by
  obtain ⟨ha,hb'⟩ := digits_atom r i j d hu hv hd hb
  have cmp := (ge_spec h).2.2 d hd
  rw [ha,hb'] at cmp
  have he := atom_signed r i j d
  simp only [wt,hp,ite_true,Nat.cast_one,one_mul] at he
  exact he ▸ sub_nonneg.mpr (by exact_mod_cast cmp)

theorem packed_pointwise (r : Record) (d : ℕ) (hp : r.pointwise=true)
    (ha : r.a+r.h≤ r.g+1) (hc : r.c+r.w≤ r.g+1) (hd : d< slots r.g)
    (ok : pointCells (param r.g) r=true) : coreCheck r d=true := by
  simp only [coreCheck,hp,ite_true,pointCheck,List.all_eq_true,List.mem_range]
  intro i hi j hj
  have e1 := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp e1 j (List.mem_range.mpr hj))
  exact decide_eq_true (cell_gap r i j d hp (by omega) (by omega) hd h1 h2)

theorem packed_cap (g U V : ℕ) (ok : packedCap g U V=true) : CapOK g U V := by
  intro d _ htop u hu v hv hor
  let r := capRecord g U V
  have e1 := List.all_eq_true.mp ok u (List.mem_range.mpr (by omega))
  have e2 := List.all_eq_true.mp e1 v (List.mem_range.mpr (by omega))
  simp only [hor,ite_true,Bool.and_eq_true] at e2
  have h := cell_gap r u v d rfl (by simpa [r,capRecord] using hu)
    (by simpa [r,capRecord] using hv) (by change d<3*g+1; omega) e2.1 e2.2
  simpa only [r,capRecord,Nat.zero_add,cachedGap_eq] using h

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed
open MO121687.Radix MO121687.GridDP

def lane (g d x : ℕ) : ℤ := digit (param g).base x d

def val (g d : ℕ) (xs : List ℕ) (k : ℕ) : ℤ := lane g d (xs[k]?.getD 0)

theorem clean_zero (g : ℕ) : clean (param g) 0=true := by
  have hb : 0<(param g).limit := by change 0<(2^(24*g+32))^(3*g+1); positivity
  simp [clean,hb]

private theorem lane_add {g d x y : ℕ} (hx : clean (param g) x=true)
    (hy : clean (param g) y=true) (hd : d< slots g) :
    lane g d (x+y)=lane g d x+lane g d y := by
  simp only [lane,digit_add_clean hx hy hd,Nat.cast_add]

set_option maxHeartbeats 3000000 in
private theorem sweep_aux (r : Record) (d i : ℕ) (hp : r.pointwise=false) (hi : i< r.h)
    (ha : r.a+r.h≤ r.g+1) (hc : r.c+r.w≤ r.g+1) (hd : d< slots r.g)
    (k : ℕ) (qs : List ℕ) (s t best : ℕ) (hk : k≤ r.w) (hq : qs.length=k)
    (hsc : clean (param r.g) s=true) (htc : clean (param r.g) t=true)
    (hcost : lane r.g d s-lane r.g d t=suffix r.w (recordGrid r d) i k)
    (ok : (sweep (param r.g) r i k qs s t best).1=true) :
    let ns := (sweep (param r.g) r i k qs s t best).2
    ns.length=k ∧
    ∀ j< k, val r.g d (best::ns) (k-j) ≤ val r.g d (best::ns) (k-(j+1)) ∧
      val r.g d (best::ns) (k-j) ≤ val r.g d qs (k-1-j)+suffix r.w (recordGrid r d) i j := by
  induction k generalizing qs s t best with
  | zero => simp [sweep]
  | succ k IH =>
    cases qs with
    | nil => simp at hq
    | cons q qs =>
      let p := param r.g
      let cell := atom p r i k
      let sx := s+cell.1
      let sy := t+cell.2
      let next := minimum p best (q+sx-sy)
      let ns := (sweep p r i k qs sx sy next).2
      have hop : stepOK p r i k q sx sy best next=true ∧ (sweep p r i k qs sx sy next).1=true :=
        Bool.and_eq_true_iff.mp ok
      obtain ⟨hb,haP,haN,hqC,hxC,hyC,hbest,hsum⟩ := of_decide_eq_true hop.1
      have hkd : k< r.w := by omega
      have hatom := digits_atom r i k d (by omega) (by omega) hd hb
      have hval : lane r.g d cell.1-lane r.g d cell.2=recordGrid r d i k := by
        change (digit (param r.g).base (atom (param r.g) r i k).1 d:ℤ)-
          digit (param r.g).base (atom (param r.g) r i k).2 d=recordGrid r d i k
        rw [hatom.1,hatom.2,atom_signed_recordGrid _ _ _ _ hp]
      have hsuf : lane r.g d sx-lane r.g d sy=suffix r.w (recordGrid r d) i k := by
        rw [GridDP.Fast.suffix_adj _ _ _ _ hkd]
        dsimp only [sx,sy]
        rw [lane_add hsc haP hd,lane_add htc haN hd]
        linarith
      have hsmall := ge_spec hbest
      have hmono : lane r.g d next ≤ lane r.g d best := by
        change (digit (param r.g).base next d:ℤ)≤ digit (param r.g).base best d
        exact_mod_cast hsmall.2.2 d hd
      have hsum' : lane r.g d (next+sy)≤ lane r.g d (q+sx) := by
        change (digit (param r.g).base (next+sy) d:ℤ)≤ digit (param r.g).base (q+sx) d
        exact_mod_cast (ge_spec hsum).2.2 d hd
      rw [lane_add hsmall.2.1 hyC hd,lane_add hqC hxC hd] at hsum'
      have hstep : lane r.g d next≤ lane r.g d q+suffix r.w (recordGrid r d) i k := by
        linarith
      have ih := IH qs sx sy next (by omega) (by simpa using hq) hxC hyC hsuf hop.2
      change (next::ns).length=k+1 ∧ _
      refine ⟨by simpa [ns] using congrArg Nat.succ ih.1,?_⟩
      intro j hj
      change val r.g d (best::next::ns) (k+1-j)≤ val r.g d (best::next::ns) (k+1-(j+1)) ∧
        val r.g d (best::next::ns) (k+1-j)≤ val r.g d (q::qs) (k+1-1-j)+_
      by_cases he : j=k
      · subst j
        simpa [val] using And.intro hmono hstep
      · have hjk : j< k := by omega
        obtain ⟨h1,h2⟩ := ih.2 j hjk
        have e1 : k+1-j=(k-j)+1 := by omega
        have e2 : k+1-(j+1)=(k-(j+1))+1 := by omega
        have e3 : k+1-1-j=(k-1-j)+1 := by omega
        rw [e1,e2,e3]
        simpa only [val,List.getElem?_cons_succ] using And.intro h1 h2

/-- A checked packed row gives the original integer Bellman inequalities
simultaneously in every degree. -/
theorem sweep_result (r : Record) (d i : ℕ) (qs : List ℕ)
    (hp : r.pointwise=false) (hi : i< r.h) (ha : r.a+r.h≤ r.g+1)
    (hc : r.c+r.w≤ r.g+1) (hd : d< slots r.g) (hq : qs.length=r.w)
    (ok : (sweep (param r.g) r i r.w qs 0 0 (param r.g).pad).1=true) :
    let p:=param r.g
    let ns:=(sweep p r i r.w qs 0 0 p.pad).2
    ns.length=r.w ∧
    (∀j< r.w,val r.g d (p.pad::ns) (r.w-j)≤ val r.g d (p.pad::ns) (r.w-(j+1))) ∧
    (∀j≤ r.w,val r.g d (p.pad::ns) (r.w-j)≤ val r.g d (p.pad::qs) (r.w-j)+
      suffix r.w (recordGrid r d) i j) := by
  have hs := sweep_aux r d i hp hi ha hc hd r.w qs 0 0 (param r.g).pad le_rfl hq
    (clean_zero _) (clean_zero _) (by rw [sub_self,GridDP.Fast.suffix_end]) ok
  refine ⟨hs.1,fun j hj => (hs.2 j hj).1,?_⟩
  intro j hj
  rcases Nat.eq_or_lt_of_le hj with he|hlt
  · subst j
    simp [val,GridDP.Fast.suffix_end]
  · have hb := (hs.2 j hlt).2
    have he : r.w-j=(r.w-1-j)+1 := by omega
    conv_rhs => rw [he]
    simpa only [val,List.getElem?_cons_succ] using hb

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed
open MO121687.GridDP MO121687.Radix

/-- The packed integer verifier implies every ordinary upper-set grid check
on the reference rectangle, together with the off-rectangle cap estimates. -/
theorem packed_core (r : Record) (ha : r.a+r.h≤ r.g+1) (hc : r.c+r.w≤ r.g+1)
    (ok : packedCheck r=true) (cap : packedCap r.g r.capU r.capV=true) : CoreResult r := by
  refine ⟨packed_cap _ _ _ cap,?_⟩
  intro d _ hd
  have hslot : d< slots r.g := by dsimp [slots]; omega
  cases hp : r.pointwise with
  | true =>
    apply packed_pointwise r d hp ha hc hslot
    simpa only [packedCheck,hp,ite_true] using ok
  | false =>
    simp only [coreCheck,hp,Bool.false_eq_true,ite_false]
    have hwalk : walk (param r.g) r r.h 0 (List.replicate (r.w+1) (param r.g).pad)=true := by
      simpa only [packedCheck,hp,Bool.false_eq_true,ite_false] using ok
    let bias : ℤ := digit (param r.g).base (param r.g).pad d
    refine check_of_walk r d (val r.g d) bias ?_ ?_ ?_ hwalk
    · intro k hk
      simp only [val,lane,bias,List.getElem?_replicate_of_lt (by omega : k< r.w+1),Option.getD_some]
    · intro qs hq hcmp
      have hv := (ge_spec hcmp).2.2 d hslot
      have e : (((param r.g).pad::qs).getLastD 0) =
          (((param r.g).pad::qs)[r.w]?.getD 0) := by
        rw [List.getLastD_eq_getLast?,List.getLast?_eq_getElem?]
        simp only [List.length_cons,hq,Nat.add_sub_cancel]
      rw [e] at hv
      change (digit (param r.g).base (param r.g).pad d : ℤ) ≤
        (digit (param r.g).base (((param r.g).pad::qs)[r.w]?.getD 0) d : ℤ)
      exact_mod_cast hv
    · intro i hi qs hq hr
      exact sweep_result r d i qs hp hi ha hc hslot hq hr

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

def recordPass (g U V : ℕ) (r : Record) : Bool :=
  decide (r.g=g ∧ r.capU=U ∧ r.capV=V ∧ r.a+r.h≤ r.g+1 ∧ r.c+r.w≤ r.g+1) && packedCheck r

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericCap_2 : packedCap 2 1 1=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericRecords_2 (i : ℕ) (hi : i<9) :
    recordPass 2 1 1 (recordAt 2 i)=true := by
  interval_cases i <;> decide +kernel

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericCap_3 : packedCap 3 2 2=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericRecords_3 (i : ℕ) (hi : i<9) :
    recordPass 3 2 2 (recordAt 3 i)=true := by
  interval_cases i <;> decide +kernel

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericCap_4 : packedCap 4 3 3=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericRecords_4 (i : ℕ) (hi : i<6) :
    recordPass 4 3 3 (recordAt 4 i)=true := by
  interval_cases i <;> decide +kernel

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericCap_5 : packedCap 5 4 3=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericRecords_5 (i : ℕ) (hi : i<6) :
    recordPass 5 4 3 (recordAt 5 i)=true := by
  interval_cases i <;> decide +kernel

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericCap_6 : packedCap 6 5 4=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericRecords_6 (i : ℕ) (hi : i<6) :
    recordPass 6 5 4 (recordAt 6 i)=true := by
  interval_cases i <;> decide +kernel

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericCap_7 : packedCap 7 5 4=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericRecords_7 (i : ℕ) (hi : i<6) :
    recordPass 7 5 4 (recordAt 7 i)=true := by
  interval_cases i <;> decide +kernel

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericCap_8 : packedCap 8 6 5=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericRecords_8 (i : ℕ) (hi : i<6) :
    recordPass 8 6 5 (recordAt 8 i)=true := by
  interval_cases i <;> decide +kernel

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericCap_9 : packedCap 9 7 5=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericRecords_9 (i : ℕ) (hi : i<7) :
    recordPass 9 7 5 (recordAt 9 i)=true := by
  interval_cases i <;> decide +kernel

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericCap_10 : packedCap 10 8 6=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericRecords_10 (i : ℕ) (hi : i<7) :
    recordPass 10 8 6 (recordAt 10 i)=true := by
  interval_cases i <;> decide +kernel

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericCap_11 : packedCap 11 9 7=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericRecords_11 (i : ℕ) (hi : i<8) :
    recordPass 11 9 7 (recordAt 11 i)=true := by
  interval_cases i <;> decide +kernel

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericCap_12 : packedCap 12 9 7=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericRecords_12 (i : ℕ) (hi : i<7) :
    recordPass 12 9 7 (recordAt 12 i)=true := by
  interval_cases i <;> decide +kernel

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericCap_13 : packedCap 13 10 8=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericRecords_13 (i : ℕ) (hi : i<8) :
    recordPass 13 10 8 (recordAt 13 i)=true := by
  interval_cases i <;> decide +kernel

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericCap_14 : packedCap 14 11 8=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericRecords_14 (i : ℕ) (hi : i<8) :
    recordPass 14 11 8 (recordAt 14 i)=true := by
  interval_cases i <;> decide +kernel

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericCap_15 : packedCap 15 12 9=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericRecords_15 (i : ℕ) (hi : i<10) :
    recordPass 15 12 9 (recordAt 15 i)=true := by
  interval_cases i <;> decide +kernel

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericCap_16 : packedCap 16 13 10=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericRecords_16 (i : ℕ) (hi : i<10) :
    recordPass 16 13 10 (recordAt 16 i)=true := by
  interval_cases i <;> decide +kernel

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericCap_17 : packedCap 17 13 10=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericRecords_17 (i : ℕ) (hi : i<10) :
    recordPass 17 13 10 (recordAt 17 i)=true := by
  interval_cases i <;> decide +kernel

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericCap_18 : packedCap 18 14 11=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericRecords_18 (i : ℕ) (hi : i<11) :
    recordPass 18 14 11 (recordAt 18 i)=true := by
  interval_cases i <;> decide +kernel

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericCap_19 : packedCap 19 15 11=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericRecords_19 (i : ℕ) (hi : i<12) :
    recordPass 19 15 11 (recordAt 19 i)=true := by
  interval_cases i <;> decide +kernel

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericCap_20 : packedCap 20 16 12=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericRecords_20 (i : ℕ) (hi : i<12) :
    recordPass 20 16 12 (recordAt 20 i)=true := by
  interval_cases i <;> decide +kernel

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericCap_21 : packedCap 21 17 13=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericRecords_21 (i : ℕ) (hi : i<15) :
    recordPass 21 17 13 (recordAt 21 i)=true := by
  interval_cases i <;> decide +kernel

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericCap_22 : packedCap 22 17 13=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericRecords_22 (i : ℕ) (hi : i<12) :
    recordPass 22 17 13 (recordAt 22 i)=true := by
  interval_cases i <;> decide +kernel

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericCap_23 : packedCap 23 18 14=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericRecords_23 (i : ℕ) (hi : i<13) :
    recordPass 23 18 14 (recordAt 23 i)=true := by
  interval_cases i <;> decide +kernel

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericCap_24 : packedCap 24 19 14=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericRecords_24 (i : ℕ) (hi : i<13) :
    recordPass 24 19 14 (recordAt 24 i)=true := by
  interval_cases i <;> decide +kernel

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericCap_25 : packedCap 25 20 15=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericRecords_25 (i : ℕ) (hi : i<16) :
    recordPass 25 20 15 (recordAt 25 i)=true := by
  interval_cases i <;> decide +kernel

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericCap_26 : packedCap 26 20 15=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericRecords_26 (i : ℕ) (hi : i<14) :
    recordPass 26 20 15 (recordAt 26 i)=true := by
  interval_cases i <;> decide +kernel

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericCap_27 : packedCap 27 21 16=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericRecords_27 (i : ℕ) (hi : i<15) :
    recordPass 27 21 16 (recordAt 27 i)=true := by
  interval_cases i <;> decide +kernel

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericCap_28 : packedCap 28 22 17=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericRecords_28 (i : ℕ) (hi : i<17) :
    recordPass 28 22 17 (recordAt 28 i)=true := by
  interval_cases i <;> decide +kernel

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericCap_29 : packedCap 29 23 17=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericRecords_29 (i : ℕ) (hi : i<18) :
    recordPass 29 23 17 (recordAt 29 i)=true := by
  interval_cases i <;> decide +kernel

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericCap_30 : packedCap 30 24 18=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericRecords_30 (i : ℕ) (hi : i<18) :
    recordPass 30 24 18 (recordAt 30 i)=true := by
  interval_cases i <;> decide +kernel

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericCap_31 : packedCap 31 24 18=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericRecords_31 (i : ℕ) (hi : i<17) :
    recordPass 31 24 18 (recordAt 31 i)=true := by
  interval_cases i <;> decide +kernel

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericCap_32 : packedCap 32 25 19=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericRecords_32 (i : ℕ) (hi : i<19) :
    recordPass 32 25 19 (recordAt 32 i)=true := by
  interval_cases i <;> decide +kernel

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericCap_33 : packedCap 33 26 20=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericRecords_33 (i : ℕ) (hi : i<19) :
    recordPass 33 26 20 (recordAt 33 i)=true := by
  interval_cases i <;> decide +kernel

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericCap_34 : packedCap 34 27 20=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericRecords_34 (i : ℕ) (hi : i<19) :
    recordPass 34 27 20 (recordAt 34 i)=true := by
  interval_cases i <;> decide +kernel

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericCap_35 : packedCap 35 28 21=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericRecords_35 (i : ℕ) (hi : i<21) :
    recordPass 35 28 21 (recordAt 35 i)=true := by
  interval_cases i <;> decide +kernel

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericCap_36 : packedCap 36 28 21=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericRecords_36 (i : ℕ) (hi : i<18) :
    recordPass 36 28 21 (recordAt 36 i)=true := by
  interval_cases i <;> decide +kernel

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericCap_37 : packedCap 37 29 22=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def numericRecords_37 (i : ℕ) (hi : i<17) :
    recordPass 37 29 22 (recordAt 37 i)=true := by
  interval_cases i <;> decide +kernel

end MO121687.FiniteGrid.Packed

end

section


namespace MO121687.FiniteGrid
open Packed

private theorem core_of_pass (g U V : ℕ) (r : Record)
    (h : recordPass g U V r=true) (cap : packedCap g U V=true) : CoreResult r := by
  obtain ⟨h0,ok⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hg,hu,hv,ha,hc⟩ := of_decide_eq_true h0
  exact packed_core r ha hc ok (by simpa only [hg,hu,hv] using cap)

theorem packed_results (g i : ℕ) (hi : i<(recordsFor g).size) (ha : Active g i) :
    CoreResult (recordAt g i) := by
  have hg : g≤37 := by unfold Active at ha; omega
  interval_cases g
  · simp [recordsFor] at hi
  · simp [recordsFor] at hi
  · exact core_of_pass 2 1 1 _ (numericRecords_2 i hi) numericCap_2
  · exact core_of_pass 3 2 2 _ (numericRecords_3 i hi) numericCap_3
  · exact core_of_pass 4 3 3 _ (numericRecords_4 i hi) numericCap_4
  · exact core_of_pass 5 4 3 _ (numericRecords_5 i hi) numericCap_5
  · exact core_of_pass 6 5 4 _ (numericRecords_6 i hi) numericCap_6
  · exact core_of_pass 7 5 4 _ (numericRecords_7 i hi) numericCap_7
  · exact core_of_pass 8 6 5 _ (numericRecords_8 i hi) numericCap_8
  · exact core_of_pass 9 7 5 _ (numericRecords_9 i hi) numericCap_9
  · exact core_of_pass 10 8 6 _ (numericRecords_10 i hi) numericCap_10
  · exact core_of_pass 11 9 7 _ (numericRecords_11 i hi) numericCap_11
  · exact core_of_pass 12 9 7 _ (numericRecords_12 i hi) numericCap_12
  · exact core_of_pass 13 10 8 _ (numericRecords_13 i hi) numericCap_13
  · exact core_of_pass 14 11 8 _ (numericRecords_14 i hi) numericCap_14
  · exact core_of_pass 15 12 9 _ (numericRecords_15 i hi) numericCap_15
  · exact core_of_pass 16 13 10 _ (numericRecords_16 i hi) numericCap_16
  · exact core_of_pass 17 13 10 _ (numericRecords_17 i hi) numericCap_17
  · exact core_of_pass 18 14 11 _ (numericRecords_18 i hi) numericCap_18
  · exact core_of_pass 19 15 11 _ (numericRecords_19 i hi) numericCap_19
  · exact core_of_pass 20 16 12 _ (numericRecords_20 i hi) numericCap_20
  · exact core_of_pass 21 17 13 _ (numericRecords_21 i hi) numericCap_21
  · exact core_of_pass 22 17 13 _ (numericRecords_22 i hi) numericCap_22
  · exact core_of_pass 23 18 14 _ (numericRecords_23 i hi) numericCap_23
  · exact core_of_pass 24 19 14 _ (numericRecords_24 i hi) numericCap_24
  · exact core_of_pass 25 20 15 _ (numericRecords_25 i hi) numericCap_25
  · exact core_of_pass 26 20 15 _ (numericRecords_26 i hi) numericCap_26
  · exact core_of_pass 27 21 16 _ (numericRecords_27 i hi) numericCap_27
  · exact core_of_pass 28 22 17 _ (numericRecords_28 i hi) numericCap_28
  · exact core_of_pass 29 23 17 _ (numericRecords_29 i hi) numericCap_29
  · exact core_of_pass 30 24 18 _ (numericRecords_30 i hi) numericCap_30
  · exact core_of_pass 31 24 18 _ (numericRecords_31 i hi) numericCap_31
  · exact core_of_pass 32 25 19 _ (numericRecords_32 i hi) numericCap_32
  · exact core_of_pass 33 26 20 _ (numericRecords_33 i hi) numericCap_33
  · exact core_of_pass 34 27 20 _ (numericRecords_34 i hi) numericCap_34
  · exact core_of_pass 35 28 21 _ (numericRecords_35 i (by unfold Active at ha; omega)) numericCap_35
  · exact core_of_pass 36 28 21 _ (numericRecords_36 i (by unfold Active at ha; omega)) numericCap_36
  · exact core_of_pass 37 29 22 _ (numericRecords_37 i (by unfold Active at ha; omega)) numericCap_37

end MO121687.FiniteGrid

end

section


namespace MO121687.Full

/-- The registered coefficient inequality in every dimension at least three. -/
theorem coefficient_inequality : OMA.R_mo_121687_R1.RootStatement :=
  root_two_obligations three_endpoints_checked
    (MO121687.FiniteGrid.finite_of_cores MO121687.FiniteGrid.packed_results)

end MO121687.Full

end

theorem OMA.solution : type_of% @OMA.S_mo_121687.main :=
  MO121687.Full.coefficient_inequality
