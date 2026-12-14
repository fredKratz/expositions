import OMAStatements.S_oeis_a373634

/-!
# A373634. The largest exception for a practical number plus a 17-gonal number

We prove the conjecture of Somu and Tran. Write P(k) = k(15k−13)/2.
For n in [P(BJ), P(BY)] with B a power of 3, find a root of P modulo
B·3⁷·5⁴ and write it as x+B·X, x<B. For each parity choose an A of this
parity with P(x+B·A) congruent to n modulo 2¹⁶. The 3,5 permutation and
binary branches were discussed by @jh005479-sudo and @goncalomsdias
in Left to Solve notes 562950 and 643694. A single modulus gives a short-root
obstruction. We combine many moduli within one search.

For each X we establish that one parity works for *every* A of that parity.
There are j<J, c a power of two and d dividing 3⁷·5⁴ such that j agrees
with X modulo d and with A modulo 2c. We also require cd to be practical
and 15(Y²−j²) ≤ 2c(2c−1)dσ(d). These inequalities guarantee that
n−P(x+B·j) is positive, divisible by Bcd and sufficiently small to apply
Margenstern's multiplication lemma. A chain of 94 checked windows covers
a factor of three in the index. Scaling then proves the full infinite tail.

The finite range below P(16153) is handled by periodic tables of small
polygonal values modulo certified practical divisors, supplemented by
individual representations. The kernel checks all masks and inequalities.
No data from outside this file is needed beyond the original statement.

Sources
* https://oeis.org/A373634
* S. T. Somu and D. V. K. Tran, On Sums of Practical Numbers and Polygonal
  Numbers, Journal of Integer Sequences 27 (2024), Article 24.5.1.
* https://github.com/lefttosolve2/open-math-agents/pull/143629
  The practical-number lemmas and endpoint argument below are excerpts
  from this Apache-2.0 reduction, with their original credits preserved.
-/

/-! ## The product lemma and the exceptional endpoint -/

/- The following two excerpts, selected from @jh005479-sudo's reduction
reductions/oeis-a373634.R2.lean, are used under the repository's
Apache-2.0 license. The source is PR #143629 in lefttosolve2/open-math-agents,
blob b7e161340fb251d1fc602e2d99ce643b9c0c9a6f. The product lemmas adapt
@timzbinden08-afk's PR #34231. The 36 endpoint witnesses are due to
@shakayami in PR #99503. The other results of that reduction are omitted. -/

/- The complete-divisor and product lemmas are adapted from @timzbinden08-afk,
proofs/oeis-a373421.R1.H2.R1.H1.lean, under the upstream Apache-2.0 license.
Margenstern's product lemma is also Lemma 4 in Somu and Tran (2024). -/
namespace PracticalPolygonal
open OMA.S_oeis_a373634

/-- Every number up to the total of a complete finset is a sum of some of its elements. -/
lemma complete_subsetSum (S : Finset ℕ) (hS : (∀ x ∈ S, x ≤ 1 + ∑ y ∈ S.filter (· < x), y)) :
    ∀ N ≤ ∑ y ∈ S, y, ∃ T ⊆ S, ∑ y ∈ T, y = N := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro N hN
    exact ⟨∅, Finset.empty_subset _, by simp at hN ⊢; omega⟩
  | insert M S hlt ih =>
    have hMS : M ∉ S := fun h => lt_irrefl _ (hlt M h)
    have hS' : (∀ x ∈ S, x ≤ 1 + ∑ y ∈ S.filter (· < x), y) := by
      intro x hx
      have h1 := hS x (Finset.mem_insert_of_mem hx)
      have hxM := hlt x hx
      rwa [Finset.filter_insert, if_neg (by omega)] at h1
    have hM := hS M (Finset.mem_insert_self M S)
    rw [Finset.filter_insert, if_neg (lt_irrefl M), Finset.filter_true_of_mem hlt] at hM
    intro N hN
    rw [Finset.sum_insert hMS] at hN
    by_cases h : N ≤ ∑ y ∈ S, y
    · obtain ⟨T, hT, hsum⟩ := ih hS' N h
      exact ⟨T, hT.trans (Finset.subset_insert M S), hsum⟩
    · obtain ⟨T, hT, hsum⟩ := ih hS' (N - M) (by omega)
      refine ⟨insert M T, Finset.insert_subset_insert M hT, ?_⟩
      have hMT : M ∉ T := fun h => hMS (hT h)
      rw [Finset.sum_insert hMT, hsum]
      omega

/-- The divisors of a practical number form a complete finset. -/
lemma complete_divisors {m : ℕ} (hm : IsPractical m) : (∀ x ∈ m.divisors, x ≤ 1 + ∑ y ∈ m.divisors.filter (· < x), y) := by
  intro x hx
  have hxm : x ≤ m := Nat.divisor_le hx
  have hx0 : 0 < x := Nat.pos_of_mem_divisors hx
  obtain ⟨T, hT, hsum⟩ := hm.2 (x - 1) (by omega)
  have hsub : T ⊆ m.divisors.filter (· < x) := by
    intro d hd
    rw [Finset.mem_filter]
    refine ⟨hT hd, ?_⟩
    have hdle : d ≤ ∑ i ∈ T, i := Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hd
    omega
  have h2 : ∑ i ∈ T, i ≤ ∑ y ∈ m.divisors.filter (· < x), y :=
    Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) hsub
  omega

/-- A practical number represents every number up to the sum of its divisors. -/
lemma practical_subsetSum_sigma {m : ℕ} (hm : IsPractical m) {N : ℕ}
    (hN : N ≤ ∑ d ∈ m.divisors, d) : ∃ T ⊆ m.divisors, ∑ d ∈ T, d = N :=
  complete_subsetSum _ (complete_divisors hm) N hN

/-- Margenstern's lemma: if `m` is practical and `0 < n ≤ σ(m) + 1` then `m * n` is practical. -/
lemma practical_mul {m n : ℕ} (hm : IsPractical m) (hn0 : 0 < n)
    (hn : n ≤ ∑ d ∈ m.divisors, d + 1) : IsPractical (m * n) := by
  have hmn : 0 < m * n := Nat.mul_pos hm.1 hn0
  refine ⟨hmn, ?_⟩
  intro N hN
  rcases eq_or_lt_of_le hN with rfl | hN
  · exact ⟨{m*n},Finset.singleton_subset_iff.mpr (Nat.mem_divisors_self _ hmn.ne'),by simp⟩
  have hr : N % n < n := Nat.mod_lt _ hn0
  have hq : N / n < m := (Nat.div_lt_iff_lt_mul hn0).mpr hN
  obtain ⟨R, hR, hRs⟩ := practical_subsetSum_sigma hm (N := N % n) (by omega)
  obtain ⟨Q, hQ, hQs⟩ := hm.2 (N / n) hq.le
  refine ⟨R ∪ Q.image (n * ·), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Nat.mem_divisors.mpr
        ⟨Dvd.dvd.mul_right (Nat.dvd_of_mem_divisors (hR hx)) n, hmn.ne'⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      refine Nat.mem_divisors.mpr ⟨?_, hmn.ne'⟩
      rw [Nat.mul_comm m n]
      exact Nat.mul_dvd_mul_left n (Nat.dvd_of_mem_divisors (hQ hd))
  · have hdisj : Disjoint R (Q.image (n * ·)) := by
      rw [Finset.disjoint_left]
      intro x hxR hxQ
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hxQ
      have hd0 : 0 < d := Nat.pos_of_mem_divisors (hQ hd)
      have h1 : n * d ≤ N % n := by
        rw [← hRs]; exact Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hxR
      have h2 : n ≤ n * d := Nat.le_mul_of_pos_right n hd0
      omega
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hn0 h),
      ← Finset.mul_sum, hRs, hQs]
    have := Nat.div_add_mod N n
    omega

lemma practical_one : IsPractical 1 := by
  refine ⟨by decide,?_⟩
  intro m hm
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl|rfl
  · exact ⟨∅,Finset.empty_subset _,by simp⟩
  · exact ⟨{1},by simp,by simp⟩

lemma one_le_sigma {m : ℕ} (hm : 0 < m) : 1 ≤ ∑ d ∈ m.divisors, d :=
  Finset.single_le_sum (f := fun d => d) (fun i _ => Nat.zero_le i)
    (Nat.one_mem_divisors.mpr hm.ne')

lemma practical_two_pow (a : ℕ) : IsPractical (2 ^ a) := by
  induction a with
  | zero => simpa using practical_one
  | succ a ih =>
    rw [pow_succ]
    exact practical_mul ih (by norm_num) (by have := one_le_sigma ih.1; omega)

/-- Scaling every divisor of m by k gives distinct divisors of k*m. -/
theorem sigma_mul_lower (k m : ℕ) (hk : 0 < k) (hm : 0 < m) :
    k * (∑ d ∈ m.divisors, d) ≤ ∑ d ∈ (k*m).divisors, d := by
  let S := m.divisors.image (k * ·)
  have sub : S ⊆ (k*m).divisors := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left k (Nat.dvd_of_mem_divisors hd),
      (Nat.mul_pos hk hm).ne'⟩
  have H := Finset.sum_le_sum_of_subset (f:=fun x : ℕ => x) sub
  dsimp [S] at H
  rwa [Finset.sum_image (fun x _ y _ eq => Nat.eq_of_mul_eq_mul_left hk eq),
    ← Finset.mul_sum] at H


end PracticalPolygonal
namespace PracticalPolygonal
open OMA.S_oeis_a373634

/-- The 36 divisor-gap witnesses for 9314 are due to @shakayami,
https://github.com/lefttosolve2/open-math-agents/pull/99503 .
A missing subsum among the divisors at most w obstructs practicality. -/
theorem endpoint_9314 : ¬ IsRepresentable 9314 := by
  rintro ⟨p,k,pr,eq⟩
  unfold polygonal at eq
  have short : k<36 := by
    by_contra! large
    have bound : 36*(15*36-13) ≤ k*(15*k-13) := Nat.mul_le_mul large (by omega)
    omega
  let witnesses : List ℕ := [4,2,2,4,43,2,2,64,13,2,2,121,16,2,2,8,4,2,
    2,4,92,2,2,61,4,2,2,4,64,2,2,8,13,2,2,13]
  have table : ∀ i : Fin 36,
      let z := 9314-polygonal i.val
      let w := witnesses[i.val]?.getD 0
      w ≤ z ∧ (∑ e ∈ (Finset.range (w+1)).filter (fun e => e ∣ z),e)<w := by
    decide +kernel
  let w := witnesses[k]?.getD 0
  have row := table ⟨k,short⟩
  have yp : 9314-polygonal k=p := by unfold polygonal; omega
  change w ≤ 9314-polygonal k ∧ (∑ e ∈ (Finset.range (w+1)).filter (fun e => e ∣ 9314-polygonal k),e)<w at row
  rw [yp] at row
  obtain ⟨D,ds,total⟩ := pr.2 w row.1
  have sub : D ⊆ (Finset.range (w+1)).filter (fun e => e ∣ p) := by
    intro e mem
    have le := Finset.single_le_sum (f:=fun j : ℕ => j) (fun _ _ => Nat.zero_le _) mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Nat.dvd_of_mem_divisors (ds mem)⟩
  have upper := Finset.sum_le_sum_of_subset (f:=fun j : ℕ => j) sub
  omega

end PracticalPolygonal

/-! ## Periodic extension and soundness of natural-number masks -/

namespace JointRoots

def marks (P : ℕ → Prop) (a : ℕ) := ∀ i, a.testBit i → P i

lemma empty (P : ℕ → Prop) : marks P 0 := by intro i h; simp at h

lemma union {P : ℕ → Prop} {a b : ℕ} (ha : marks P a) (hb : marks P b) :
    marks P (Nat.lor a b) := by
  intro i h
  rw [Nat.lor_eq,Nat.testBit_or,Bool.or_eq_true] at h
  exact h.elim (ha i) (hb i)

def full (n v : ℕ) := Nat.beq (Nat.land n v) n

def ones (n : ℕ) := Nat.sub (Nat.shiftLeft 1 n) 1

lemma all_ones (n i : ℕ) : (ones n).testBit i ↔ i<n := by
  change ((1 <<< n)-1:ℕ).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]

lemma full_ok {P : ℕ → Prop} {v n : ℕ} (hv : marks P v) (hc : full (ones n) v)
    (i : ℕ) (hi : i<n) : P i := by
  unfold full at hc
  rw [Nat.beq_eq,Nat.land_eq] at hc
  have hh := congrArg (fun q : ℕ => q.testBit i) hc
  simp only [Nat.testBit_and,(all_ones n i).mpr hi,Bool.true_and] at hh
  exact hv i hh

def widen (step a : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => a
  | t+1,n =>
    if Nat.ble n 1 then a else
    let b := widen step a t (Nat.div (Nat.add n 1) 2)
    Nat.lor b (Nat.shiftLeft b (Nat.mul step (Nat.div n 2)))

lemma widen_ok {P : ℕ → Prop} {a : ℕ} (ha : marks P a) (step : ℕ)
    (hp : ∀ i j, i ≡ j [MOD step] → P i → P j) (t n : ℕ) :
    marks P (widen step a t n) := by
  induction t generalizing n with
  | zero => exact ha
  | succ t ih =>
    rw [widen]; split
    · exact ha
    apply union (ih _)
    intro i hi
    change (_ <<< (step*(n/2)):ℕ).testBit i = true at hi
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hi
    apply hp _ i _ (ih _ _ hi.2)
    have h (x : ℕ) : x ≡ x + step*(n/2) [MOD step] := by simp [Nat.ModEq]
    simpa only [Nat.sub_add_cancel hi.1] using (h (i-step*(n/2)))

def line (p n l b : ℕ) :=
  let a := Nat.shiftLeft (ones (Nat.sub b l)) (Nat.mod l p)
  widen p (Nat.lor a (Nat.shiftRight a p)) 30 n

lemma line_ok (p n l b : ℕ) :
    marks (fun i => ∃ j, l ≤ j ∧ j < b ∧ j ≡ i [MOD p]) (line p n l b) := by
  have h : marks (fun i => ∃ j, l ≤ j ∧ j < b ∧ j ≡ i [MOD p])
      (ones (b-l) <<< (l%p)) := by
    intro i hi
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,all_ones] at hi
    refine ⟨l + (i-l%p),by omega,by omega,?_⟩
    simpa only [Nat.add_sub_of_le hi.1] using (Nat.mod_modEq l p).symm.add_right (i-l%p)
  unfold line
  refine widen_ok ?_ p ?_ 30 n
  · apply union h
    intro i hi
    change (_ >>> p:ℕ).testBit i = true at hi
    rw [Nat.testBit_shiftRight] at hi
    obtain ⟨j,hj,hb,hh⟩ := h _ hi
    exact ⟨j,hj,hb,hh.trans (by rw [Nat.ModEq,Nat.add_mod]; simp)⟩
  · rintro i j he ⟨k,hk,hb,hh⟩; exact ⟨k,hk,hb,hh.trans he⟩

end JointRoots

/-! ## Combining both lifts of a binary residue

Each line is specified by a lower endpoint l and an index i. Its
22-bit word stores i in the low 6 bits and l in the next 16. The odd
divisor is 3^(i mod 8) times 5^(i div 8). Each bit t records a guarantee
for A congruent to t modulo q and X congruent to t modulo m. -/

namespace JointRoots

def oddPart (i : ℕ) : ℕ := 3^(i%8)*5^(i/8)

def oddSum (i : ℕ) : ℕ := ((3^(i%8+1)-1)/2)*((5^(i/8+1)-1)/4)

def Hit (J Y A X : ℕ) : Prop :=
  ∃ j e i : ℕ, j<J ∧ 1≤e ∧ e≤16 ∧ i<40 ∧
    (2 ≤ e ∨ 1 ≤ i%8 ∨ i/8=0) ∧
    A ≡ j [MOD 2*2^e] ∧ X ≡ j [MOD oddPart i] ∧
    15*Y*Y ≤ 15*j*j + 2*2^e*(2*2^e-1)*oddPart i*oddSum i

def Proven (J Y q m t : ℕ) : Prop :=
  ∀ A X, A ≡ t [MOD q] → X ≡ t [MOD m] → Hit J Y A X

lemma periodic (J Y q m i j : ℕ) (h : i ≡ j [MOD q*m]) :
    Proven J Y q m i → Proven J Y q m j := by
  intro p A X ha hx
  exact p A X (ha.trans (h.symm.of_dvd (dvd_mul_right _ _)))
    (hx.trans (h.symm.of_dvd (dvd_mul_left _ _)))

lemma split_root {A t q m : ℕ} (ha : A ≡ t [MOD q]) (hm : m%2=1) :
    A ≡ t [MOD 2*q] ∨ A ≡ t+q*m [MOD 2*q] := by
  obtain ⟨u,hu⟩ := Nat.modEq_iff_dvd.mp ha.symm
  have hc : 2 ∣ u ∨ (2:ℤ) ∣ u-m := by omega
  rcases hc with ⟨v,h⟩|⟨v,h⟩
  · left; symm; rw [Nat.modEq_iff_dvd]
    refine ⟨v,?_⟩
    push_cast
    linear_combination hu + (q:ℤ)*h
  right; symm; rw [Nat.modEq_iff_dvd]
  refine ⟨v,?_⟩
  push_cast
  linear_combination hu + (q:ℤ)*h

def both (p z : ℕ) : ℕ := Nat.land z (Nat.shiftRight z p)

lemma both_ok {J Y q m z : ℕ} (h : marks (Proven J Y (2*q) m) z) (hm : m%2=1) :
    marks (Proven J Y q m) (both (q*m) z) := by
  intro t ht A X ha hx
  change (z &&& (z >>> (q*m))).testBit t = true at ht
  rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight] at ht
  rcases split_root ha hm with hv|hv
  · exact h t ht.1 A X hv hx
  have he : t+q*m=q*m+t := Nat.add_comm _ _
  exact h (t+q*m) (he.symm ▸ ht.2) A X hv (hx.trans (by simp [Nat.ModEq]))

def liftBoth (q m d z : ℕ) : ℕ :=
  if Nat.beq (Nat.mod d 2) 1 && Nat.beq (Nat.mod m d) 0 then
    widen (Nat.mul q d) (both (Nat.mul q d) z) 30 (Nat.div m d)
  else 0

lemma liftBoth_ok {J Y q m d z : ℕ} (h : marks (Proven J Y (2*q) d) z) :
    marks (Proven J Y q m) (liftBoth q m d z) := by
  unfold liftBoth
  split
  next he =>
    simp only [Bool.and_eq_true,Nat.beq_eq] at he
    have hdiv : d ∣ m := Nat.dvd_of_mod_eq_zero he.2
    have p := widen_ok (both_ok h he.1) (q*d) (periodic J Y q d) 30 (m/d)
    exact fun t ht A X ha hx => p t ht A X ha (hx.of_dvd hdiv)
  exact empty _

def tile (J Y e m l i : ℕ) : ℕ :=
  let c := 2^e
  let d := oddPart i
  if 1≤e ∧ e≤16 ∧ i<40 ∧ (2≤e ∨ 1 ≤ i % 8 ∨ i/8=0) ∧
     m % d = 0 ∧ 15*Y*Y ≤ 15*l*l + 2*c*(2*c-1)*d*oddSum i then
    line (2*c*d) (m/d) l J
  else 0

lemma tile_ok (J Y e m l i : ℕ) :
    marks (Proven J Y (2*2^e) m) (tile J Y e m l i) := by
  unfold tile; dsimp only
  split
  next h =>
    obtain ⟨he,he',hi,hc,hm,hl⟩ := h
    intro t ht A X ha hx
    obtain ⟨j,hj,hJ,hw⟩ := line_ok _ _ _ _ _ ht
    refine ⟨j,e,i,hJ,he,he',hi,hc,ha.trans (hw.symm.of_dvd (dvd_mul_right _ _)),
      (hx.of_dvd (Nat.dvd_of_mod_eq_zero hm)).trans (hw.symm.of_dvd (dvd_mul_left _ _)),?_⟩
    exact hl.trans (Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left _ hj) hj) _)
  exact empty _

def tiles (J Y e m : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | u+1,v => Nat.lor (tile J Y e m ((v>>>6)%65536) (v%64)) (tiles J Y e m u (v>>>22))

lemma tiles_ok (J Y e m u v : ℕ) :
    marks (Proven J Y (2*2^e) m) (tiles J Y e m u v) := by
  induction u generalizing v with
  | zero => exact empty _
  | succ u ih => rw [tiles]; exact union (tile_ok _ _ _ _ _ _) (ih _)

end JointRoots

/-! ## One parity class of indices for each odd parameter

A stage gives an odd period m, a count and a string of line words.
The outermost stage uses q=4. We combine the two lifts at each level,
repeat to the next odd period and add the lines of the current stage. -/

namespace JointRoots

abbrev Stage := ℕ × ℕ × ℕ

def periodUnion (q m d z : ℕ) : ℕ :=
  if Nat.beq (Nat.mod m d) 0 then widen (Nat.mul q d) z 30 (Nat.div m d) else 0

lemma periodUnion_ok {J Y q m d z : ℕ} (h : marks (Proven J Y q d) z) :
    marks (Proven J Y q m) (periodUnion q m d z) := by
  unfold periodUnion
  split
  next he =>
    have hd : d ∣ m := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp he)
    have hw := widen_ok h (q*d) (periodic J Y q d) 30 (m/d)
    exact fun i hi A X ha hx => hw i hi A X ha (hx.of_dvd hd)
  exact empty _

-- First combine lines at smaller odd periods. Only two masks need to be expanded
-- to the full period. Soundness uses divisibility, and the final coverage test
-- still checks every residue even if a branch supplies no bits.
def compactTiles (J Y e u v : ℕ) : ℕ → ℕ → ℕ
  | 0,m => tiles J Y e m u v
  | t+1,m =>
    if Nat.ble (Nat.mul (2*2^e) m) 900000 then tiles J Y e m u v
    else
      Nat.lor
        (periodUnion (2*2^e) m (Nat.div m 3) (compactTiles J Y e u v t (Nat.div m 3)))
        (periodUnion (2*2^e) m (Nat.div m 5) (compactTiles J Y e u v t (Nat.div m 5)))

lemma compactTiles_ok (J Y e u v t m : ℕ) :
    marks (Proven J Y (2*2^e) m) (compactTiles J Y e u v t m) := by
  induction t generalizing m with
  | zero => exact tiles_ok _ _ _ _ _ _
  | succ t ih =>
    rw [compactTiles]
    split
    · exact tiles_ok _ _ _ _ _ _
    · exact union (periodUnion_ok (ih _)) (periodUnion_ok (ih _))

def row (J Y e : ℕ) : List Stage → ℕ × ℕ
  | [] => (1,0)
  | (m,u,v)::rest =>
    let prev := row J Y (e+1) rest
    (m,Nat.lor (compactTiles J Y e u v 6 m) (liftBoth (2*2^e) m prev.1 prev.2))

lemma row_ok (J Y e : ℕ) (s : List Stage) :
    marks (Proven J Y (2*2^e) (row J Y e s).1) (row J Y e s).2 := by
  induction s generalizing e with
  | nil => exact empty _
  | cons a rest ih =>
    obtain ⟨m,u,v⟩ := a
    simp only [row]
    apply union (compactTiles_ok _ _ _ _ _ _ _)
    apply liftBoth_ok
    rw [show 2*(2*2^e) = 2*2^(e+1) by rw [pow_succ]; ring]
    exact ih _

def Wide (J Y : ℕ) : Prop :=
  ∀ X, ∃ t, ∀ A, A ≡ t [MOD 2] → Hit J Y A X

def accept (J Y : ℕ) (s : List Stage) : Bool :=
  let z := row J Y 1 s
  let r := both (Nat.mul 2 z.1) z.2
  Nat.beq (Nat.mod z.1 2) 1 && full (ones z.1) (Nat.lor r (Nat.shiftRight r z.1))

lemma accept_ok {J Y : ℕ} (s : List Stage) (h : accept J Y s) : Wide J Y := by
  unfold accept at h
  dsimp only at h
  rw [Bool.and_eq_true,Nat.beq_eq] at h
  let m := (row J Y 1 s).1
  let r := both (2*m) (row J Y 1 s).2
  have hm : m%2=1 := h.1
  have hr : marks (Proven J Y 2 m) r := both_ok (row_ok J Y 1 s) hm
  have hz : marks (fun t => ∃ a, ∀ A X, A ≡ a [MOD 2] → X ≡ t [MOD m] → Hit J Y A X)
      (Nat.lor r (Nat.shiftRight r m)) := by
    refine union (fun t ht => ⟨t,hr t ht⟩) ?_
    intro t ht
    change (r >>> m).testBit t = true at ht
    rw [Nat.testBit_shiftRight] at ht
    exact ⟨m+t, fun A X ha hx => hr _ ht A X ha (hx.trans (by simp [Nat.ModEq]))⟩
  intro X
  obtain ⟨a,ha⟩ := full_ok hz h.2 (X%m) (Nat.mod_lt X (show 0 < m by omega))
  exact ⟨a,fun A hA => ha A X hA (Nat.mod_modEq X m).symm⟩

end JointRoots

/-! ## Two permutation arguments for ordinary 17-gonal numbers -/

namespace JointRoots
open OMA.S_oeis_a373634

lemma doubled (x : ℕ) : 2 * polygonal x + 13*x = 15*x*x := by
  by_cases h : x = 0
  · subst x; decide
  have hm : x*(15*x-13)%2=0 := by
    rw [Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one x with h2|h2
    · simp [h2]
    rw [h2,one_mul]
    omega
  rw [polygonal,Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)]
  have hl : 13 ≤ 15*x := by omega
  zify [hl]
  ring

lemma delta {x y : ℕ} (h : y < x) :
    2 * polygonal x = 2 * polygonal y + (x-y)*(15*(x+y)-13) := by
  have ha := doubled x
  have hb := doubled y
  have hc : 13 ≤ 15*(x+y) := by omega
  zify [h.le,hc] at ha hb ⊢
  linear_combination ha - hb

lemma increasing : StrictMono polygonal := by
  intro y x h
  have hd := delta h
  have hp : 0 < (x-y)*(15*(x+y)-13) := Nat.mul_pos (by omega) (by omega)
  omega

lemma diff {x y : ℕ} (h : y < x) :
    2 * (polygonal x-polygonal y) = (x-y)*(15*(x+y)-13) := by
  rw [Nat.mul_sub_left_distrib,delta h,Nat.add_sub_cancel_left]

lemma pcongr {x y m : ℕ} (h : x ≡ y [MOD m]) :
    2 * polygonal x ≡ 2 * polygonal y [MOD m] := by
  apply Nat.ModEq.add_right_cancel' (13*x)
  rw [doubled]
  exact (((h.mul_left 15).mul h).trans (by rw [← doubled])).trans
    ((h.symm.mul_left 13).add_left _)

lemma preimage (f : ℕ → ℕ) {m : ℕ} (hm : 0 < m)
    (step : ∀ x y, y < x → f y ≡ f x [MOD m] → y ≡ x [MOD m])
    (n : ℕ) : ∃ x, f x ≡ n [MOD m] := by
  let g (i : Fin m) : Fin m := ⟨f i.val % m,Nat.mod_lt _ hm⟩
  have hg : Function.Injective g := by
    intro x y e
    have he : f x.val ≡ f y.val [MOD m] := congrArg Fin.val e
    apply Fin.ext
    rcases lt_trichotomy x.val y.val with lt|eq|gt
    · exact (step _ _ lt he).eq_of_lt_of_lt x.isLt y.isLt
    · exact eq
    exact (step _ _ gt he.symm).symm.eq_of_lt_of_lt x.isLt y.isLt
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective hg ⟨n%m,Nat.mod_lt _ hm⟩
  exact ⟨x.val,congrArg Fin.val hx⟩

lemma root_odd (a n : ℕ) : ∃ r, polygonal r ≡ n [MOD 3^a*1366875] := by
  apply preimage polygonal (by positivity)
  intro x y h e
  have hd := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left 2 (increasing h).le)).mp (e.mul_left 2)
  rw [← Nat.mul_sub_left_distrib,diff h] at hd
  apply (Nat.modEq_iff_dvd' h.le).mpr
  apply Nat.Coprime.dvd_of_dvd_mul_right _ hd
  have h3 := Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬ 3 ∣ 15*(x+y)-13 by omega)
  have h5 := (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr
    (show ¬ 5 ∣ 15*(x+y)-13 by omega)
  exact (h3.pow_left a).mul_left ((h3.pow_left 7).mul_left (h5.pow_left 4))

lemma root_binary (a n k t : ℕ) :
    ∃ A, A ≡ t [MOD 2] ∧ polygonal (k+3^a*A) ≡ n [MOD 2^16] := by
  let f (j : ℕ) := polygonal (k+3^a*(t+2*j))
  suffices h : ∃ j, f j ≡ n [MOD 2^16] by
    obtain ⟨j,hj⟩ := h
    exact ⟨t+2*j,by simp [Nat.ModEq],hj⟩
  apply preimage f (by positivity)
  intro x y h e
  let u := k+3^a*(t+2*x)
  let v := k+3^a*(t+2*y)
  have hv : v < u := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
    (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 2)) _) (by positivity)) _
  have hd := (Nat.modEq_iff_dvd' (increasing hv).le).mp e
  have hs : u-v = 2*(3^a*(x-y)) := by
    dsimp [u,v] at hv ⊢
    zify [hv.le,h.le]
    ring
  have hp : polygonal u - polygonal v = 3^a*(x-y)*(15*(u+v)-13) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [diff hv,hs,Nat.mul_assoc]
  rw [hp] at hd
  apply (Nat.modEq_iff_dvd' h.le).mpr
  have ht : Nat.Coprime (2^16) (15*(u+v)-13) := by
    apply Nat.Coprime.pow_left
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    omega
  exact (((show Nat.Coprime 2 3 by decide).pow_left 16).pow_right a).dvd_of_dvd_mul_left
    (ht.dvd_of_dvd_mul_right hd)

end JointRoots

/-! ## Divisor sums and practical scaling -/

namespace JointRoots
open OMA.S_oeis_a373634 PracticalPolygonal ArithmeticFunction

def Good (n s : ℕ) := IsPractical n ∧ sigma 1 n = s

lemma good_one : Good 1 1 := ⟨practical_one,by simp⟩

lemma apply_practical {m n : ℕ} (hm : IsPractical m) (hn : 0 < n)
    (h : n ≤ sigma 1 m + 1) : IsPractical (m*n) := by
  rw [sigma_one_apply] at h
  exact practical_mul hm hn h

lemma practical_power {m p : ℕ} (hm : IsPractical m) (hp : 0 < p)
    (h : p ≤ sigma 1 m + 1) (a : ℕ) : IsPractical (m*p^a) := by
  induction a with
  | zero => simpa
  | succ a ih =>
    rw [pow_succ,← Nat.mul_assoc]
    apply apply_practical ih hp
    have hs := sigma_mul_lower (p^a) m (pow_pos hp _) hm.1
    rw [Nat.mul_comm (p^a) m] at hs
    have hu : sigma 1 m ≤ p^a * sigma 1 m := Nat.le_mul_of_pos_left _ (pow_pos hp _)
    rw [sigma_one_apply] at h hu
    rw [sigma_one_apply]
    omega

lemma grow {m s p : ℕ} (h : Good m s) (hp : p.Prime) (hc : m.Coprime p)
    (e : ℕ) (he : p ≤ s + 1 ∨ e = 0) :
    Good (m*p^e) (s*((p^(e+1)-1)/(p-1))) := by
  refine ⟨?_,?_⟩
  · rcases he with he|rfl
    · exact practical_power h.1 hp.pos (by rw [h.2]; exact he) e
    simpa using h.1
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right e),h.2,
    sigma_one_apply_prime_pow hp,Nat.geomSum_eq hp.two_le]

lemma base_good {e i : ℕ} (he : 1 ≤ e) (hi : 2 ≤ e ∨ 1 ≤ i%8 ∨ i/8=0) :
    Good (2^e*oddPart i) ((2*2^e-1)*oddSum i) := by
  have h2 : Good (2^e) (2*2^e-1) := by
    refine ⟨practical_two_pow e,?_⟩
    rw [sigma_one_apply_prime_pow Nat.prime_two,Nat.geomSum_eq (by decide),pow_succ]
    simp [Nat.mul_comm]
  have hs : 2 ≤ 2^e := Nat.le_self_pow (by omega) _
  have h3 := grow h2 Nat.prime_three ((show Nat.Coprime 2 3 by decide).pow_left e)
    (i%8) (Or.inl (by omega))
  have cop : Nat.Coprime (2^e*3^(i%8)) 5 :=
    ((show Nat.Coprime 2 5 by decide).pow_left e).mul_left
      ((show Nat.Coprime 3 5 by decide).pow_left _)
  have bound : 5 ≤ (2*2^e-1)*((3^(i%8+1)-1)/(3-1))+1 ∨ i/8=0 := by
    rcases hi with h|h|h
    · have h4 : 4 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0 < 2) h
      have hge : 3 ≤ 3^(i%8+1) := Nat.le_self_pow (by omega) _
      have hm := Nat.mul_le_mul (show 7 ≤ 2*2^e-1 by omega)
        (show 1 ≤ (3^(i%8+1)-1)/(3-1) by omega)
      omega
    · have h9 : 9 ≤ 3^(i%8+1) := Nat.pow_le_pow_right (by decide : 0 < 3)
        (show 2 ≤ i%8+1 by omega)
      have hm := Nat.mul_le_mul (show 3 ≤ 2*2^e-1 by omega)
        (show 4 ≤ (3^(i%8+1)-1)/(3-1) by omega)
      omega
    · exact Or.inr h
  simpa only [oddPart,oddSum,Nat.mul_assoc] using grow h3 (by decide : Nat.Prime 5)
    cop (i/8) bound

lemma represent {m k n : ℕ} (hm : IsPractical m) (hk : polygonal k < n)
    (hc : polygonal k ≡ n [MOD m]) (hs : n - polygonal k ≤ m*(sigma 1 m + 1)) :
    IsRepresentable n := by
  obtain ⟨r,hr⟩ := (Nat.modEq_iff_dvd' hk.le).mp hc
  have hp : 0 < r := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,Nat.mul_zero] at hr
    omega
  rw [hr] at hs
  exact ⟨m*r,k,apply_practical hm hp (Nat.le_of_mul_le_mul_left hs hm.1),by omega⟩

end JointRoots

/-! ## From congruences and the size bound to a representation -/

namespace JointRoots
open OMA.S_oeis_a373634 PracticalPolygonal ArithmeticFunction

lemma large_bound {B d s j Y n k : ℕ} (hb : 0 < B) (hd : Good d s)
    (hj : B*j ≤ k) (hy : j ≤ Y) (hu : n ≤ polygonal (B*Y))
    (bound : 15*Y*Y ≤ 15*j*j + 2*d*s) :
    n - polygonal k ≤ B*d*(sigma 1 (B*d)+1) := by
  have hw : B*s ≤ sigma 1 (B*d) := by
    rw [← hd.2,sigma_one_apply,sigma_one_apply]
    exact sigma_mul_lower B d hb hd.1.1
  have hv : B*d * (B*s) ≤ B*d*(sigma 1 (B*d)+1) :=
    Nat.mul_le_mul_left _ (by omega)
  apply le_trans _ hv
  rw [Nat.sub_le_iff_le_add]
  linarith only [doubled (B*Y),doubled (B*j),increasing.monotone hj,
    Nat.mul_le_mul_left B hy,hu,Nat.mul_le_mul_left (B*B) bound]

lemma practical_lift {d : ℕ} (h : IsPractical d) (hd : 2 ≤ d) (a : ℕ) :
    IsPractical (3^a*d) := by
  have hw : d ≤ sigma 1 d := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self _ h.1.ne')
  rw [Nat.mul_comm]
  exact practical_power h (by decide) (by omega) a

lemma scaled {J Y : ℕ} (h : Wide J Y) (a n : ℕ) (hl : polygonal (3^a*J) ≤ n)
    (hu : n ≤ polygonal (3^a*Y)) : IsRepresentable n := by
  have hB : 0 < 3^a := by positivity
  have hJ : J ≤ Y := Nat.le_of_mul_le_mul_left
    (increasing.le_iff_le.mp (hl.trans hu)) hB
  obtain ⟨r,hr⟩ := root_odd a n
  let x := r % 3^a
  let X := r / 3^a
  have hx : x < 3^a := Nat.mod_lt _ hB
  have hX : x+3^a*X = r := Nat.mod_add_div r (3^a)
  obtain ⟨t,ht⟩ := h X
  obtain ⟨A,hA,hw⟩ := root_binary a n x t
  obtain ⟨j,e,i,hj,he,he',hi,hc,ha,hz,hsize⟩ := ht A hA
  let k := x+3^a*j
  have hk : k < 3^a*J := by
    have eh := Nat.mul_le_mul_left (3^a) hj
    rw [Nat.mul_succ] at eh
    dsimp [k]; omega
  have hd := base_good he hc
  have h2 : 2 ≤ 2^e*oddPart i := (Nat.le_self_pow (by omega) 2).trans
    (Nat.le_mul_of_pos_right _ (by unfold oddPart; positivity))
  refine represent (practical_lift hd.1 h2 a) ((increasing hk).trans_le hl) ?_
    (large_bound hB hd (show 3^a*j ≤ k by dsimp [k]; omega) (hj.le.trans hJ) hu ?_)
  · have cop : Nat.Coprime (3^a*oddPart i) 2 := by
      have h3 : Nat.Coprime 3 2 := by decide
      have h5 : Nat.Coprime 5 2 := by decide
      exact (h3.pow_left a).mul_left ((h3.pow_left _).mul_left (h5.pow_left _))
    rw [show 3^a*(2^e*oddPart i)=3^a*oddPart i*2^e by ring]
    apply (Nat.modEq_and_modEq_iff_modEq_mul (cop.pow_right e)).mp
    constructor
    · have dvd : oddPart i ∣ 1366875 := by
        exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 3 (show i%8 ≤ 7 by omega))
          (Nat.pow_dvd_pow 5 (show i/8 ≤ 4 by omega))
      have hxa : k ≡ r [MOD 3^a*oddPart i] := by
        rw [← hX]
        exact (hz.symm.mul_left' (3^a)).add_left x
      exact (Nat.ModEq.cancel_left_of_coprime cop (pcongr hxa)).trans
        (hr.of_dvd (Nat.mul_dvd_mul_left _ dvd))
    · have hxa := (ha.symm.mul_left (3^a)).add_left x
      exact (Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) (pcongr hxa)).trans
        (hw.of_dvd (Nat.pow_dvd_pow _ he'))
  · convert hsize using 1; ring

def Band (l r : ℕ) : Prop :=
  ∀ a n : ℕ, polygonal (3^a*l) ≤ n → n ≤ polygonal (3^a*r) → IsRepresentable n

lemma glue {l m r : ℕ} (h : Band l m) (g : Band m r) : Band l r := by
  intro a n hl hr
  exact (le_total n (polygonal (3^a*m))).elim (h a n hl) (fun e => g a n e hr)

lemma triple {l r : ℕ} (h : Band l r) : Band (3*l) (3*r) := by
  intro a
  simpa only [pow_succ,Nat.mul_assoc] using (h (a+1))

lemma window {l r : ℕ} (h : Wide l r) : Band l r := scaled h

lemma onward {l : ℕ} (hl : 0 < l) (h : Band l (3*l)) (n : ℕ)
    (hn : polygonal l ≤ n) : IsRepresentable n := by
  have all (a : ℕ) : n ≤ polygonal (3^a*l) → IsRepresentable n := by
    induction a with
    | zero =>
      intro he
      apply h 0 n (by simpa)
      exact he.trans (increasing.monotone (Nat.mul_le_mul_left _ (by omega)))
    | succ a ih =>
      intro he
      rcases le_total n (polygonal (3^a*l)) with q|q
      · exact ih q
      apply h a n q
      rwa [pow_succ,Nat.mul_assoc] at he
  exact all n ((Nat.lt_pow_self (show 1 < 3 by decide) (n:=n)).le.trans
    ((Nat.le_mul_of_pos_right _ hl).trans (increasing.id_le _)))

end JointRoots

/-! ## Checks of the 94 windows -/

namespace JointRoots

def pack0 : List Stage := [
    (1366875,9,2777648670210802783581953780999008390188132456312317659),
    (1366875,11,37069940728041453699042494998977468718749534501170412415889737482145),
    (1366875,10,8436427988913042990240340471716533015760378388134769061773779),
    (1366875,12,98943481122502335416862386958296288650306892511286434021429572443541844377),
    (1366875,12,49471751513741352406742363247721040108070858930487175401755613292101856210),
    (455625,10,10445097862369698499203882683930787262914934334308852905772376),
    (151875,10,12855505503444148752856645504389186015053823296322867827815178),
    (30375,9,478905267567985657281361842350265893204113682301173968),
    (10125,8,251195724584683029008773327078493957781430691209),
    (3375,7,130668450964905113593281353598582985271618),
    (675,6,3894227595661955403626556496527745),
    (225,5,4951760821224346108306553985),
    (45,4,147574095388754288320)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack0 : {s : List Stage // accept 16153 16544 s} :=
  ⟨pack0, by decide +kernel⟩

theorem wide0 : Wide 16153 16544 :=
  accept_ok checkedPack0.val checkedPack0.property

def pack1 : List Stage := [
    (1366875,9,2777648670210802816064970038721746006379220189653755163),
    (1366875,13,652141293943179156560638097728072880816662309582239076447542474427694314335249562),
    (1366875,11,35384943659609931866137130763389566031324649556238646699133051600787),
    (1366875,12,98943481122502335416862386958434622990024932747200371682956139258333622169),
    (1366875,13,207499565261091409365009121140105946427697664089543253269212934524630179712606987),
    (455625,12,183752104846939603416928084638815002267713325029185636621512341727193602257),
    (151875,10,12855505503444148752856645504395999638399536604373955373953290),
    (30375,9,478905267567985657281369547290836570782908643437182608),
    (10125,9,1053591232408434367303627964823610367837897218881234690),
    (3375,8,548063206555905377564756781820663226294915310984),
    (675,6,3894227595661955777425394556206913),
    (225,5,4951760821224346198232448897),
    (45,4,147574095524582644992),
    (15,3,140737493477440)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack1 : {s : List Stage // accept 16544 16785 s} :=
  ⟨pack1, by decide +kernel⟩

theorem wide1 : Wide 16544 16785 :=
  accept_ok checkedPack1.val checkedPack1.property

def pack2 : List Stage := [
    (1366875,11,48864912172373146039305233170662608265311671282699256449145299295572),
    (1366875,13,652141293943179156560641052379919966811896027135231214949130135697030664638450458),
    (1366875,12,148415210731276575665866720025300502844665403015708032009538494329145806944),
    (1366875,14,1740632127789223527624894377653623911561430931277411675329859551599445264396690501164562),
    (1366875,14,870316256572856742665295216836306706554177988952685679849266781335325990796999244407704),
    (455625,12,183752104846939603416928084638976334236794300910628750913360176842082893649),
    (151875,10,12855505503444148752856645504400238345948798265608144411432970),
    (30375,10,2008674279381472514277897439181426736714447011797326011325385),
    (10125,9,1053591232408434367303636085711103938990245611276619202),
    (3375,8,548063206555905377564758255199218676750101793800),
    (675,6,3894227595661956010486718490748481),
    (225,5,4951760821224346254335470017),
    (45,4,147574095606992340032),
    (15,3,140737493488704)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack2 : {s : List Stage // accept 16785 16937 s} :=
  ⟨pack2, by decide +kernel⟩

theorem wide2 : Wide 16785 16937 :=
  accept_ok checkedPack2.val checkedPack2.property

def pack3 : List Stage := [
    (1366875,12,204954296584233376856999590165369448323871472178596395361811827467112972257),
    (1366875,13,652141293943179156560642805555093479736988308892864023030928514230393966213227418),
    (1366875,14,2610947999005823536397384737124990868197084414338400641410386121926368623085305105254105),
    (1366875,14,1740632127789223527624894377654561799035589619783340613621374440977167206114922566022738),
    (1366875,14,870316256572856742665295216837465273481218980243506774628782032472645826024463402040280),
    (455625,13,770712188367938166370035133114000369087395172394277083691323983670966329069831754),
    (151875,12,226156444511603237912897450056400270344434766960820535867712124263280445840),
    (30375,10,2008674279381472514277909900696759241701913258840320874935305),
    (10125,9,1053591232408434367303640978050668099979644730023634434),
    (3375,9,2298743699510260148741379611767466339182166748838267329),
    (675,6,3894227595661956156853734029147841),
    (225,6,20769190219504560539437195485806976),
    (45,4,147574095657995083008),
    (15,3,140737493495808)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack3 : {s : List Stage // accept 16937 17033 s} :=
  ⟨pack3, by decide +kernel⟩

theorem wide3 : Wide 16937 17033 :=
  accept_ok checkedPack3.val checkedPack3.property

def pack4 : List Stage := [
    (1366875,12,204954296584233377561947695344382438860898838348162425638828357885099020961),
    (1366875,15,11472590970294588865318216794722999012988740391483448918640827650703452886896050635429054029331),
    (1366875,14,2610947999005823536397387205382421458407538786904936839949023001321595512433366914865561),
    (1366875,14,1740632127789223527624894377655285137087259023091728963578367911326893295775255320627410),
    (1366875,15,3650370956208559327188018389165950332627490787331653622537399792631195897325054174868932698500),
    (455625,13,770712188367938166370035133114301438456394218034573543522476314990546545468807434),
    (151875,12,226156444511603237912897450056436160613549407743819610289969056407169834064),
    (30375,10,2008674279381472514277919454525177527686477095094281265252041),
    (10125,9,1053591232408434367303644662160631136881193432336332994),
    (3375,9,2298743699510260148741382503595827845268250263773289537),
    (675,6,3894227595661956268317845744538049),
    (225,6,20769190219504560653153108088624128),
    (45,4,147574095696649793536),
    (15,3,140737493501248)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack4 : {s : List Stage // accept 17033 17107 s} :=
  ⟨pack4, by decide +kernel⟩

theorem wide4 : Wide 17033 17107 :=
  accept_ok checkedPack4.val checkedPack4.property

def pack5 : List Stage := [
    (1366875,12,204954296584233378211725947898705906925251170761999523336297935299050251233),
    (1366875,15,11472590970294588865318237176446021810501012531680685703109127502237012723158420450296623836947),
    (1366875,14,2610947999005823536397389442240718505472230293892239112971714252970317431534514514995865),
    (1366875,14,1740632127789223527624894377655941045321976810115226832375699507345175362659063715371538),
    (1366875,16,15310765503109385220262014281766321319832986243768288983895939726174744702987206770484483238032094161),
    (455625,13,770712188367938166370035133114570354786584389996239097466927509811635145438964234),
    (151875,12,226156444511603237912897450056468914839788967771134188100913755508811279696),
    (30375,10,2008674279381472514277928177585920184704629064930724408236041),
    (10125,9,1053591232408434367303647969936789174453877176840260098),
    (3375,9,2298743699510260148741385137932628123424227011029151105),
    (675,6,3894227595661956371900656501416705),
    (225,6,20769190219504560756735919650809152),
    (45,4,147574095731814842752),
    (15,3,140737493506240)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack5 : {s : List Stage // accept 17107 17175 s} :=
  ⟨pack5, by decide +kernel⟩

theorem wide5 : Wide 17107 17175 :=
  accept_ok checkedPack5.val checkedPack5.property

def pack6 : List Stage := [
    (1366875,12,204954296584233378806334350751344172526248563739787756595135769020462052257),
    (1366875,15,11472590970294588865318255617052601752034649970353046300672712032128270988557961454172396109587),
    (1366875,14,2610947999005823536397391499121923945610424611184837385965687313076773139586972273130137),
    (1366875,14,1740632127789223527624894377656541783705531410298930443315331948539694451169359278680594),
    (1366875,16,15310765503109385220262014281779262097524228180430749656030568972935031464153976970552235256181736337),
    (455625,13,770712188367938166370035133114812964084863461200827080916668784413464167053310474),
    (151875,12,226156444511603237912897450056499229921440901164351532993608502266276396304),
    (30375,10,2008674279381472514277936236032506492906759483178862198695881),
    (10125,9,1053591232408434367303650980607309449330768226806700546),
    (3375,9,2298743699510260148741387534584912524580412459091803457),
    (675,6,3894227595661956466476266661376833),
    (225,6,20769190219504560853563330429760768),
    (45,4,147574095764295537088),
    (15,3,140737493510848)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack6 : {s : List Stage // accept 17175 17238 s} :=
  ⟨pack6, by decide +kernel⟩

theorem wide6 : Wide 17175 17238 :=
  accept_ok checkedPack6.val checkedPack6.property

def pack7 : List Stage := [
    (1366875,13,859640625980436400000625706183434601423570363130665512023829424000928485083239693),
    (1366875,15,11472590970294588865318272547901962645038273822417430489134906729035053715544854649223917915603),
    (1366875,14,2610947999005823536397393427448042935148406631592415431607733322444286408015368693008729),
    (1366875,15,7300740296114851398811204987784709242873183064593147447451576961838911630287729320674429293771),
    (1366875,16,15310765503109385220262014281791232316904053585037391052617954234947461002049078962069755657284801105),
    (455625,13,770712188367938166370035133115036573860463433677186424606271150925658859880106186),
    (151875,12,226156444511603237912897450056527802757041892274461530313984865162782362640),
    (30375,10,2008674279381472514277943796018455732466870495956353776924361),
    (10125,10,4419081920455625900519184153311470449649422790011456297424200),
    (3375,9,2298743699510260148741389772780843563005647801132567553),
    (675,6,3894227595661956555422376213381697),
    (225,6,20769190219504560942509440518636544),
    (45,4,147574095794091876608),
    (15,3,140737493515200)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack7 : {s : List Stage // accept 17238 17297 s} :=
  ⟨pack7, by decide +kernel⟩

theorem wide7 : Wide 17238 17297 :=
  accept_ok checkedPack7.val checkedPack7.property

def pack8 : List Stage := [
    (1366875,9,2777648670210802931292447474413745622360845531065928795),
    (1366875,11,37069940728041453699043651153418791610240739026563995554076641240993),
    (1366875,9,2011401173809300181923022730339565362813744617865886426),
    (1366875,12,98943481122502335416862386958924542592526488395845732604264176473762485785),
    (1366875,12,49471751513741352406742363248491112913845698016538972114423656008763086098),
    (455625,10,10445097862369698499203882683994229220612322487834085717749016),
    (151875,10,12855505503444148752856645504420540566753484279874287775569802),
    (30375,8,114179913417812742538785190823841960430725545411),
    (10125,8,251195724584683029008786899161254165157117988745),
    (10125,8,548063135777182144531202652747808696967655085890),
    (675,5,928456210055817873390063880),
    (225,5,4951760821224346523844720513),
    (45,4,147574095984144204928),
    (15,3,140737493543424)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack8 : {s : List Stage // accept 17297 17683 s} :=
  ⟨pack8, by decide +kernel⟩

theorem wide8 : Wide 17297 17683 :=
  accept_ok checkedPack8.val checkedPack8.property

def pack9 : List Stage := [
    (1366875,9,2777648670210802966267766957093911541367606014723036507),
    (1366875,11,37069940728041453699043876251606928429992310052157130862639105241441),
    (1366875,11,35384943659609931866137654482579778306019004158787228343351053987347),
    (1366875,12,98943481122502335416862386959072981960403376682396734793249102364077530969),
    (1366875,12,49471751513741352406742363248664989080430022697968524709170640754326953810),
    (455625,12,91876091178391729667007364044188040628071859678360927387593133346599813508),
    (151875,10,12855505503444148752856645504428106857846144908561416620941450),
    (30375,9,478905267567985657281405180165153725073717966117350672),
    (10125,8,251195724584683029008789713692044998919316363721),
    (10125,8,548063135777182144531208744601140178355546530434),
    (675,6,3894227595661957548466284637793729),
    (225,5,4951760821224346624508036545),
    (45,4,147574096118361951680),
    (15,3,140737493564160)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack9 : {s : List Stage // accept 17683 17968 s} :=
  ⟨pack9, by decide +kernel⟩

theorem wide9 : Wide 17683 17968 :=
  accept_ok checkedPack9.val checkedPack9.property

def pack10 : List Stage := [
    (1366875,9,2777648670210802998667706643343580354155919307778906779),
    (1366875,12,155482600675387181415715366701219955997373419076070942425534532096359500557),
    (1366875,11,35384943659609931866137770864621946162167857238022363534538740691667),
    (1366875,12,98943481122502335416862386959210270953437927057963102548399569762323096601),
    (1366875,12,49471751513741352406742363248824230379073203925167143950644233217906910546),
    (455625,13,385356256733893145309247655042455244512971795784714428611447261197988605623110097),
    (151875,10,12855505503444148752856645504435177972828644034089089582065034),
    (30375,9,478905267567985657281412885105743292147717810928316880),
    (10125,8,251195724584683029008792249603191951269385281481),
    (10125,8,548063135777182144531213282795850381928262855042),
    (675,6,3894227595661957939153628547871361),
    (225,5,4951760821224346718460464961),
    (45,4,147574096241573843712),
    (15,3,140737493583616)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack10 : {s : List Stage // accept 17968 18237 s} :=
  ⟨pack10, by decide +kernel⟩

theorem wide10 : Wide 17968 18237 :=
  accept_ok checkedPack10.val checkedPack10.property

def pack11 : List Stage := [
    (1366875,7,157891046808959065411159858482369270990114),
    (1366875,10,8838162595758784699212206110948357934207021256531646868471252),
    (1366875,10,11248568321214105738094301131715882123607409292200657814652250),
    (1366875,10,5624285740992851027434789270930379853017126723426846992605920),
    (1366875,10,2812143493073412651412034122655366710532226436331200501041561),
    (455625,10,5222551134147109318462717285778486680361464225462131321048843),
    (151875,9,3064991355763470829214249969590435964405246328430488017),
    (151875,9,3064991652630882021713365491980010230017296021511525834),
    (10125,7,59889727731867558719825349201402350602512),
    (10125,8,548063135777182144531222609470935323793006108610),
    (675,5,928456210055818302618442248),
    (225,5,4951760821224346956831198209),
    (45,3,35184406410369),
    (15,3,140737493633536)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack11 : {s : List Stage // accept 18237 18931 s} :=
  ⟨pack11, by decide +kernel⟩

theorem wide11 : Wide 18237 18931 :=
  accept_ok checkedPack11.val checkedPack11.property

def pack12 : List Stage := [
    (1366875,9,2777648670210803124030550399110259318346070749908987547),
    (1366875,11,37069940728041453699044797202874324807455808784127240117338076499297),
    (1366875,10,11248568321214105738094415860716458778229856713182700677229210),
    (1366875,12,98943481122502335416862386959740959117801678759301001369997746756555798489),
    (1366875,12,49471751513741352406742363249424956851981415320550587509364146969056001170),
    (455625,11,21904967112157757202865448962698991163600225074562516753758404366872),
    (151875,10,12855505503444148752856645504462749379225176657666594502244618),
    (151875,10,12855506748596318987200455736502781758888536566724409607479683),
    (10125,8,251195724584683029008801500720500987505685968713),
    (10125,8,548063135777182144531226954048776229831679542402),
    (675,5,928456210055818431467486920),
    (225,5,4951760821224347086485550081),
    (45,4,147574096705161947072),
    (15,3,140737493660928)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack12 : {s : List Stage // accept 18931 19315 s} :=
  ⟨pack12, by decide +kernel⟩

theorem wide12 : Wide 18931 19315 :=
  accept_ok checkedPack12.val checkedPack12.property

def pack13 : List Stage := [
    (1366875,9,2777648670210803149119734543786430887960638839692896155),
    (1366875,12,155482600675387181415718963457465838913822298662495902828242556169919583437),
    (1366875,12,197886906640122704523270966590485306577213762271008118238466124671148539475),
    (1366875,12,98943481122502335416862386959847236130564534938029257186104325626303525017),
    (1366875,13,207499565261091409365009121147011543401453906671296945701175689292751699163929739),
    (455625,13,385356256733893145309247655048606705751926010071364051725863279840925506621068241),
    (151875,10,12855505503444148752856645504468334965877191280471300862292490),
    (151875,11,53919903377664535113290820297495548040727907785466274564056523390288),
    (10125,8,251195724584683029008803276330578895633514656009),
    (10125,8,548063135777182144531229310510036239622574587586),
    (675,6,3894227595661959780000343186914817),
    (225,5,4951760821224347161110622273),
    (45,4,147574096796161581248),
    (15,3,140737493676800)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack13 : {s : List Stage // accept 19315 19538 s} :=
  ⟨pack13, by decide +kernel⟩

theorem wide13 : Wide 19315 19538 :=
  accept_ok checkedPack13.val checkedPack13.property

def pack14 : List Stage := [
    (1366875,9,2777648670210803172879690395572020487769954555736022555),
    (1366875,13,652141293943179156560677961009421546749788981448667598237918364161446083919287258),
    (1366875,13,444641820558200830549234048975901947977059761243841750605279868916480142696707219),
    (1366875,13,1007854443665081287469097270380420910607322104788487912802775919047744556509619993),
    (1366875,13,207499565261091409365009121147477762538750703981317361334720930708071489433965195),
    (455625,13,385356256733893145309247655049352071713800279313176177641207593914252479540955601),
    (455625,11,10109992855686993367149675190732413813358900544282760884910816421962),
    (151875,11,53919903377664535113290820297546972554459844619703452191478867227536),
    (10125,8,251195724584683029008804943326215312857843804169),
    (10125,8,548063135777182144531231463909514968017367365250),
    (675,6,3894227595661960074986178640802881),
    (225,5,4951760821224347231709161857),
    (45,4,147574096882060941120),
    (15,3,140737493691904)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack14 : {s : List Stage // accept 19538 19751 s} :=
  ⟨pack14, by decide +kernel⟩

theorem wide14 : Wide 19538 19751 :=
  accept_ok checkedPack14.val checkedPack14.property

def pack15 : List Stage := [
    (1366875,9,2777648670210803195476571493554233303753254217079525979),
    (1366875,13,652141293943179156560680075853709315251727668935039226400804641051671566990133082),
    (1366875,13,444641820558200830549241429475210123059735692143033920623627458885617087572813907),
    (1366875,13,1007854443665081287469097270382816311886382541652592251816117212297132461939432217),
    (1366875,13,207499565261091409365009121147919136141940790191566862378257547855153418619536907),
    (455625,13,385356256733893145309247655050034593097603437653666158617173053205686570844372305),
    (455625,12,42404361569630746656887340334932368799976764417554604445042390432113433674),
    (151875,11,53919903377664535113290820297592830925682133479087410317312545466256),
    (10125,9,1053591232408434367303753184951478852960235408959162754),
    (10125,9,2298743402642778177535930612574110400612754066116921352),
    (675,6,3894227595661960356461212528224257),
    (225,5,4951760821224347299354910849),
    (45,4,147574096963128462208),
    (15,3,140737493706304)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack15 : {s : List Stage // accept 19751 19955 s} :=
  ⟨pack15, by decide +kernel⟩

theorem wide15 : Wide 19751 19955 :=
  accept_ok checkedPack15.val checkedPack15.property

def pack16 : List Stage := [
    (1366875,9,2777648670210803216910377817926023984977970555692205083),
    (1366875,13,652141293943179156560682055838363180522141923222579652721016484918577959244363930),
    (1366875,13,444641820558200830549246860640115780144446973598060501953592461225605350089251283),
    (1366875,13,1007854443665081287469097270384318735660155507741497640745800890744178243617901785),
    (1366875,13,207499565261091409365009121148335664210675716407548657054866048937842410859493195),
    (455625,13,385356256733893145309247655050660115910233257765157120450174572053235700788850385),
    (455625,12,42404361569630746656887340335263395609803354757167588786465353586944724490),
    (151875,11,53919903377664535113290820297634036998661683548076435841919090907408),
    (10125,9,1053591232408434367303759364749174996974180683507530434),
    (10125,9,2298743402642778177535938337321315583186063428005624136),
    (675,7,54445182601577758613869318074777157720513),
    (225,5,4951760821224347363242562753),
    (45,4,147574097039901015360),
    (15,3,140737493720064)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack16 : {s : List Stage // accept 19955 20150 s} :=
  ⟨pack16, by decide +kernel⟩

theorem wide16 : Wide 19955 20150 :=
  accept_ok checkedPack16.val checkedPack16.property

def pack17 : List Stage := [
    (1366875,9,3448115629191299260811826773802689152296975811352963278),
    (1366875,11,37069940728041453699045548110935822436433265246854496839507698227169),
    (1366875,11,25274961249022046021608320250081502906856077343046516976676802608090),
    (1366875,12,240291224399824449412607495877002564252150494939802975600288595059817031372),
    (1366875,12,49471751513741352406742363250084222793995746700255979879240097101056804882),
    (455625,11,21904967112157757202865448962940329163912576651474566273341448232024),
    (455625,11,10109987633140265144559702953303153392729333955701526258181767111313),
    (151875,10,12855506748596318987200455736570878372607016398983416218102403),
    (10125,8,251195724584683029008811304354926084427191911241),
    (10125,8,548063135777182144531239369152404533850376721346),
    (675,6,12980743074793284385097658152472200),
    (225,5,4951760821224347510345223553),
    (45,3,35184406569921),
    (15,3,140737493751744)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack17 : {s : List Stage // accept 20150 20600 s} :=
  ⟨pack17, by decide +kernel⟩

theorem wide17 : Wide 20150 20600 :=
  accept_ok checkedPack17.val checkedPack17.property

def pack18 : List Stage := [
    (1366875,10,14462445175979583858682476711280553235106685969510743693061147),
    (1366875,12,155482600675387181415722017996530052392191598280669602065544120014822708813),
    (1366875,13,444641820558200830549260677622086941703745119837376334123840678105499920525164819),
    (1366875,13,1007854443665081287469097270387876030946130604769943988855726868595330906995291225),
    (1366875,13,207499565261091409365009121149710937588354484000580728288114759625258912695197067),
    (455625,13,385356256733893145309247655052625835977269637896853437085410112369929377134417233),
    (455625,12,42404361569630746656887340336078418390925046887030903887556535328705869194),
    (151875,11,53919903377664535113290820297760147521696801145730833948799516541008),
    (10125,8,251195724584683029008812806067725468112897947849),
    (10125,8,548063135777182144531241177819100739360806635970),
    (675,7,54445182601577775864674973962301303161089),
    (225,5,4951760821224347577722537217),
    (45,4,147574097292767257984),
    (15,3,140737493766336)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack18 : {s : List Stage // accept 20600 20808 s} :=
  ⟨pack18, by decide +kernel⟩

theorem wide18 : Wide 20600 20808 :=
  accept_ok checkedPack18.val checkedPack18.property

def pack19 : List Stage := [
    (1366875,13,1067140099365402742044194390754443290643721161319583940910241218260961365039795937),
    (1366875,13,652141293943179156560689466988372845521293515932282799820344607325686117975734234),
    (1366875,15,7822221630387703938290154719394540928537811572489548109012112074504980986429003717416555138764),
    (1366875,15,17730362878647494684104078896990919235282360276074944972442040389244022486070756628588731320082),
    (1366875,14,870316256572856742665295216875569252100301775122146124390652447514585238822011417152408),
    (455625,13,385356256733893145309247655052904982843312568649065820526681291078997479852879441),
    (455625,13,177856783348948519225969199121401813162077093191077231879828094195597568533352131),
    (151875,12,226156466416551870283816140738250449019863862214323110426825656432470541641),
    (10125,9,1053591232408434367303782558797694224785312381081500098),
    (10125,9,2298743402642778177535966542552299152267924495020603528),
    (675,7,54445182601577777574171773617329526807041),
    (225,6,20769190219504566076614066109173760),
    (45,4,147574097330079792832),
    (15,3,140737493773248)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack19 : {s : List Stage // accept 20808 20907 s} :=
  ⟨pack19, by decide +kernel⟩

theorem wide19 : Wide 20808 20907 :=
  accept_ok checkedPack19.val checkedPack19.property

def pack20 : List Stage := [
    (1366875,14,4475909987328706208772002413050224419805681411829762176717420731765572942385737243060749),
    (1366875,15,11472590970294588865319022681606022036395747484546039693698668310639354917167037165276809683987),
    (1366875,16,32808775473221668179186208805481874046614082772865685390954864660873178549733946594240622405499510873),
    (1366875,16,74366531943362701543516474533979482404350383875284715254936033756564117113471604227440826102351948235),
    (1366875,16,15310765503109385220262014282414222919217449080996477802710709713993851580546850777564135749890369489),
    (455625,14,1616301289043994954943158676579571279659577136279694402940659736995047639864448833052682),
    (455625,14,745985417827628169983559515752519658362783944087131552622813590500512293018559009022608),
    (151875,13,948568971716809175738891174363152961510451120641033101386871176163586199799491202),
    (10125,10,4419081920455625900519730299945665339711647054047666479852040),
    (10125,10,9641628648678215081151821591741563679298790732964326301524609),
    (675,7,54445182601577778353362306341228923594241),
    (225,6,20769190219504566139664474314136512),
    (45,4,147574097347796536000),
    (15,3,140737493776576)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack20 : {s : List Stage // accept 20907 20954 s} :=
  ⟨pack20, by decide +kernel⟩

theorem wide20 : Wide 20907 20954 :=
  accept_ok checkedPack20.val checkedPack20.property

def pack21 : List Stage := [
    (1366875,10,14462445175979584676144221479434627635303438139825184623062107),
    (1366875,11,37069940728041453699045932450423848590916086585609246876975544684129),
    (1366875,11,25274961249022046021609016103144396336966892333554023497169122882970),
    (1366875,13,1007854443665081287469097270389954286500210245445424410781308783749292292018828441),
    (1366875,12,49471751513741352406742363250430929776742454068993221309903535851332452178),
    (455625,11,21904967112157757202865448963053396642012551388327803299425892455128),
    (455625,12,42404361569630746656887340336563459725768220120643089811692335544745096650),
    (151875,10,12855506748596318987200455736600628551937921900059330734219395),
    (10125,8,251195724584683029008816366732677300517929761417),
    (10125,8,548063135777182144531245390170797218672474852546),
    (675,6,12980743074793287218987951845541768),
    (225,5,4951760821224347739589151617),
    (45,4,147574097481208980992),
    (15,3,140737493801536)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack21 : {s : List Stage // accept 20954 21312 s} :=
  ⟨pack21, by decide +kernel⟩

theorem wide21 : Wide 20954 21312 :=
  accept_ok checkedPack21.val checkedPack21.property

def pack22 : List Stage := [
    (1366875,10,14462445175979584904029980750729828329218727761709722529733467),
    (1366875,13,652141293943179156560694971713543836854153904449715699852883703543293320375880794),
    (1366875,13,444641820558200830549271803541740731105897247438396281845512601365990095789010899),
    (1366875,13,1007854443665081287469097270390639730849655557155385352998803694071411806850818905),
    (1366875,13,207499565261091409365009121151103748988817266716017141086237533026289163724704587),
    (455625,13,385356256733893145309247655054502404443731936906158024649961146064120045288866641),
    (455625,12,42404361569630746656887340336723746372922577721689092916400011944335287434),
    (151875,11,53919903377664535113290820297877119602657038363222435344345780760336),
    (10125,9,1053591232408434367303799870154254240998075665680223874),
    (10125,9,2298743402642778177535986904193928214738900607560895816),
    (675,7,54445182601577786253882157261836770389889),
    (225,5,4951760821224347798376528961),
    (45,4,147574097549123163392),
    (15,3,140737493814400)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack22 : {s : List Stage // accept 21312 21496 s} :=
  ⟨pack22, by decide +kernel⟩

theorem wide22 : Wide 21312 21496 :=
  accept_ok checkedPack22.val checkedPack22.property

def pack23 : List Stage := [
    (1366875,13,1067140099365402812826606709620126995573377474013206813536466037793825400531778401),
    (1366875,13,652141293943179156560695854431168293859896514454540853896398257659599896741995738),
    (1366875,15,7822221630387703938290344733133695115983491455455545340558838400061853397354328647349120072460),
    (1366875,15,17730362878647494684104078897037970386594259096361981463521055227414400968431629184383604552594),
    (1366875,14,870316256572856742665295216881368216641672167484602994861648710600205039018459778054168),
    (455625,13,385356256733893145309247655054755244277515318006796105240748410290692837524954065),
    (455625,13,177856783348948519225969199124025209279168166326561711346036602493020044052986627),
    (151875,12,226156466416551870283816140738732702707058876185200924712004129389267972617),
    (10125,9,1053591232408434367303802662947483439780253637383874242),
    (10125,9,2298743402642778177535990152549219374441686722634114440),
    (675,7,54445182601577787510031770057778620844097),
    (225,6,20769190219504566997600385864367232),
    (45,4,147574097584556649920),
    (15,3,140737493821120)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack23 : {s : List Stage // accept 21496 21593 s} :=
  ⟨pack23, by decide +kernel⟩

theorem wide23 : Wide 21496 21593 :=
  accept_ok checkedPack23.val checkedPack23.property

def pack24 : List Stage := [
    (1366875,13,1067140099365402817017501521366522708974693124804132188869270943418723692021352481),
    (1366875,15,11472590970294588865319135374207464767045496932315452430520022941476297586070681604698729156883),
    (1366875,16,32808775473221668179187000353113880412540431274302069201934601865399998744170794167755958433581698457),
    (1366875,15,17730362878647494684104078897041132841063809720462499478866264273582457362120131022559879954578),
    (1366875,16,15310765503109385220262014282516670741543726996988530381923510680593832124426666374682374650096587985),
    (455625,14,1616301289043994954943158676587331838598483971027609583007863486632363894762559688215818),
    (455625,14,745985417827628169983559515763437159410764979374697428203497808474170614761463880159120),
    (151875,12,226156466416551870283816140738766502279317312411690338235070846439601274569),
    (10125,9,1053591232408434367303804128668754406254338427275506626),
    (10125,10,9641628648678215081151920785399664856138978185915241296367553),
    (675,7,54445182601577788156996045764928652760321),
    (225,6,20769190219504567065154395038878016),
    (45,4,147574097603078699712),
    (15,3,140737493824640)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack24 : {s : List Stage // accept 21593 21644 s} :=
  ⟨pack24, by decide +kernel⟩

theorem wide24 : Wide 21593 21644 :=
  accept_ok checkedPack24.val checkedPack24.property

def pack25 : List Stage := [
    (1366875,9,2202963162089544385594072579534236795052353546674825250),
    (1366875,8,502391378390642824980015665455438248998725755931),
    (1366875,11,25274961249022046021609905693982377289132122273209978751020292185434),
    (1366875,11,35384943659609931866134522620603106429571114696603505911699963424595),
    (1366875,10,2812143493073412651412034122754679236578216036793242099155609),
    (455625,9,1245153220688607530227355309944929210351657250431675282),
    (455625,11,10109987633140265144559702953687881919853965282592404755920004122193),
    (151875,9,3064991652630882021713365492020273131782095594583264394),
    (10125,7,59889727731867558719831480853336545343120),
    (10125,7,130668434089942489750684317389714751724809),
    (675,5,3094850319574663749923167554),
    (225,5,4951760821224348099561175297),
    (45,3,35184406731713),
    (15,3,140737493880448)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack25 : {s : List Stage // accept 21644 22449 s} :=
  ⟨pack25, by decide +kernel⟩

theorem wide25 : Wide 21644 22449 :=
  accept_ok checkedPack25.val checkedPack25.property

def pack26 : List Stage := [
    (1366875,9,2202963162089544667888901182889607067035242476013462882),
    (1366875,8,502391378390642824980020453936111350844449155163),
    (1366875,11,25274961249022046021610395613579728082910096339558876236050635020506),
    (1366875,11,35384943659609931866135383987269217366039698658687119057082442411667),
    (1366875,10,2812143493073412651412034122773357280424426619188312332911449),
    (455625,11,55604895223549328723610037079929467568156117911629420852693913952395),
    (455625,11,10109987633140265144559702953805767856905914854793705041019654226577),
    (151875,9,3064991652630882021713365492026081643549069209838636234),
    (10125,7,59889727731867558719832599998053595051408),
    (10125,7,130668434089942489750685573894264996521545),
    (675,6,12980743074793292179703523899205960),
    (675,6,3894227595661946091309654020028417),
    (225,5,4951760821224343023983364033),
    (15,3,140737493930304)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack26 : {s : List Stage // accept 22449 23172 s} :=
  ⟨pack26, by decide +kernel⟩

theorem wide26 : Wide 22449 23172 :=
  accept_ok checkedPack26.val checkedPack26.property

def pack27 : List Stage := [
    (1366875,9,2202963162089544836451653038837613124319500860889911266),
    (1366875,8,502391378390642824980024666287951945382042638491),
    (1366875,11,25274961249022046021610806435207080558996092008979527109019327431130),
    (1366875,12,148415210731276575665861658843465535879919718521141106909290431064839723168),
    (1366875,10,2812143493073412651412034122789896163353846919307743607517401),
    (455625,11,55604895223549328723610037080211679306917282892788838002898490526027),
    (455625,11,10109987633140265144559702953904463059836766157831559331538187742225),
    (151875,10,12855505503444148752856645504192363458665183245412436486257162),
    (10125,7,59889727731867558719833586286560699359568),
    (10125,8,548063135777182144531264090745808496811643934274),
    (675,6,12980743074793293593834007414870472),
    (675,6,3894227595661949435232578669257665),
    (225,5,4951760821224344427363981441),
    (15,3,140737493975104)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack27 : {s : List Stage // accept 23172 23825 s} :=
  ⟨pack27, by decide +kernel⟩

theorem wide27 : Wide 23172 23825 :=
  accept_ok checkedPack27.val checkedPack27.property

def pack28 : List Stage := [
    (1366875,9,2202963162089544953922197805268957896982204795411946914),
    (1366875,10,8838162595758784699212892491202501342964705893602282165451156),
    (1366875,11,25274961249022046021611131538328128523557441999441170148499717033626),
    (1366875,12,148415210731276575665863523720073262516416724846075471791923348569677309152),
    (1366875,10,2812143493073412651412034122803483796516533389823278654587161),
    (455625,11,55604895223549328723610037080364623619245798153620664349730461390283),
    (455625,11,10109987633140265144559702953982472146913576494356189824398617147729),
    (151875,10,12855505503444148752856645504267253883281636752222535277775370),
    (10125,7,59889727731867558719834393556950940299408),
    (10125,8,548063135777182144531267802526639777549389341314),
    (675,6,12980743074793294701719681909595656),
    (675,6,3894227595661951401053982983369409),
    (225,5,4951760821224344965308679233),
    (15,3,140737494012352)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack28 : {s : List Stage // accept 23825 24370 s} :=
  ⟨pack28, by decide +kernel⟩

theorem wide28 : Wide 23825 24370 :=
  accept_ok checkedPack28.val checkedPack28.property

def pack29 : List Stage := [
    (1366875,9,2202963162089545043146643581019970314862470734238143842),
    (1366875,10,8838162595758784699212942752647401782646800366536090969419604),
    (1366875,11,25274961249022046021611396011285623391855622397077664886501706007834),
    (1366875,12,148415210731276575665864970607083786316712456159842617793675469746865675040),
    (1366875,13,800354970280081056509075055125055004562408028723037983580511635642900122151928786),
    (455625,11,55604895223549328723610037080472540330404499039150307020241519479883),
    (455625,11,10109987633140265144559702954045776645662327282327741419431113748625),
    (151875,10,12855505503444148752856645504303025401938872417604217360286538),
    (10125,8,251195724584683029008839090764470163993762709449),
    (10125,8,548063135777182144531270872065499909500597409986),
    (675,6,12980743074793295596810247435949192),
    (675,6,3894227595661952812932606018923329),
    (225,5,4951760821224345333870596929),
    (15,3,140737494043712)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack29 : {s : List Stage // accept 24370 24830 s} :=
  ⟨pack29, by decide +kernel⟩

theorem wide29 : Wide 24370 24830 :=
  accept_ok checkedPack29.val checkedPack29.property

def pack30 : List Stage := [
    (1366875,9,2202963162089545113678817635567980975809934533556943522),
    (1366875,11,37069940728041453699047819302955754344555118267872691967980230685665),
    (1366875,11,25274961249022046021611613792048138855377666414814922451842500127130),
    (1366875,12,148415210731276575665866129578187779674279721571896300186306710591424167712),
    (1366875,13,800354970280081056509075055129389818586335565369522644338639285395335228998297426),
    (455625,12,233223834455713843662752472967119610945601092431501888673201887949274757016),
    (455625,11,10109987633140265144559702954098031933962743963129523307574340343121),
    (151875,10,12855505503444148752856645504327823819530643131549060840253962),
    (10125,8,251195724584683029008841451948179973287137780553),
    (10125,8,548063135777182144531273431588676308717754907906),
    (675,6,12980743074793296332023004447373448),
    (675,6,3894227595661953897174334419996993),
    (225,5,4951760821224345611432889217),
    (15,3,140737494070208)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack30 : {s : List Stage // accept 24830 25220 s} :=
  ⟨pack30, by decide +kernel⟩

theorem wide30 : Wide 24830 25220 :=
  accept_ok checkedPack30.val checkedPack30.property

def pack31 : List Stage := [
    (1366875,10,9239897202604827668216577346708790131631999729332725357254158),
    (1366875,11,37069940728041453699047968439222998685581341749730715721558069381217),
    (1366875,11,25274961249022046021611795334091897490854604067817424334485955559194),
    (1366875,13,622498512031036266421648930723822196336637361557065814367588597010609207651112012),
    (1366875,13,800354970280081056509075055131615685721460917094753756575352669211813171902839762),
    (455625,12,233223834455713843662752472967393143562223670170745527579510819923280038936),
    (455625,11,10109987633140265144559702954141481084632117831360987864642763631377),
    (151875,11,53919898155117806890701639665462965525869713325851982627473207105347),
    (10125,9,1724057734669849550336206057412705466060405564214114313),
    (10125,8,548063135777182144531275580265884255765317308930),
    (675,6,12980743074793296942260853545651656),
    (675,6,3894227595661954759613763456329729),
    (225,6,20769190219504558610772146492316672),
    (15,3,140737494092736)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack31 : {s : List Stage // accept 25220 25552 s} :=
  ⟨pack31, by decide +kernel⟩

theorem wide31 : Wide 25220 25552 :=
  accept_ok checkedPack31.val checkedPack31.property

def pack32 : List Stage := [
    (1366875,11,38754937796474239938244558400484630928754883626319855452438914459995),
    (1366875,11,37069940728041453699048095274740142966739807500969152581492236931297),
    (1366875,11,25274961249022046021611948303299888981959643143781902601129217787994),
    (1366875,14,2610947999005823536397401603545900386876735482855418287820057702354273264863184097439769),
    (1366875,13,800354970280081056509075055133182415597591527056296805040526571274026658796454994),
    (455625,12,233223834455713843662752472967615802597963649446808173502088264633980343384),
    (455625,12,42404361569630746656887340339521096788881922413409045178529537090483974410),
    (151875,11,53919898155117806890701639665525356173022948994823608715407257034627),
    (10125,9,1724057734669849550336253614118949983137544043100684425),
    (10125,8,548063135777182144531277407822104939568811252546),
    (675,6,12980743074793297455671296696817416),
    (675,6,3894227595661955464427190770741825),
    (225,6,20769190219504559352740278248727616),
    (15,3,140737494112064)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack32 : {s : List Stage // accept 25552 25837 s} :=
  ⟨pack32, by decide +kernel⟩

theorem wide32 : Wide 25552 25837 :=
  accept_ok checkedPack32.val checkedPack32.property

def pack33 : List Stage := [
    (1366875,11,38754937796474240630996473875013698776127669692488729327053810771803),
    (1366875,11,37069940728041453699048203642448432799617909762599667863535851474721),
    (1366875,12,106010871066618163716631626356555225409454956259374654389078893647879550995),
    (1366875,14,2610947999005823536397413199213806931631531796538973803062921937359101236012507452747289),
    (1366875,13,800354970280081056509075055134377924040417626253348920540374436821922474429579986),
    (455625,12,233223834455713843662752472967800132223075201699659659677630636922544657048),
    (455625,12,42404361569630746656887340339651765249431809899751740995849026152439557898),
    (151875,12,226156444511603237912897450055884217504602133345861746620007002862159214480),
    (10125,9,1724057734669849550336279323659140351084551043068526345),
    (10125,8,548063135777182144531278966203379804795374721538),
    (675,7,54445182601577828514345712179073074673665),
    (675,6,3894227595661956048769315973394945),
    (225,6,20769190219504559965229907296461376),
    (15,3,140737494128640)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack33 : {s : List Stage // accept 25837 26082 s} :=
  ⟨pack33, by decide +kernel⟩

theorem wide33 : Wide 25837 26082 :=
  accept_ok checkedPack33.val checkedPack33.property

def pack34 : List Stage := [
    (1366875,11,38754937796474241503513129070656447832164790076844817323307604473755),
    (1366875,11,37069940728041453699048343022137658941126497591826221313239627161505),
    (1366875,11,25274961249022046021612243788239400157209288663615882720836270495962),
    (1366875,13,622498512031036266421658468978520945828620109394025326516649883614038088549493580),
    (1366875,13,800354970280081056509075055135780965745362898026186485246811513906367464392446866),
    (455625,12,233223834455713843662752472968029760244680485499023714692713103777724982040),
    (455625,11,10109987633140265144559702954248899348087749267598339514031966586193),
    (151875,11,53919898155117806890701639665638257491641723610676419302006151802371),
    (30375,10,2008674279381472514277295963428599571912194619709392523186121),
    (10125,8,548063135777182144531280963764832152511787379522),
    (675,6,12980743074793298444211582676838152),
    (675,6,3894227595661956777226650458309761),
    (225,6,20769190219504560725212446957597312),
    (15,3,140737494150080)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack34 : {s : List Stage // accept 26082 26399 s} :=
  ⟨pack34, by decide +kernel⟩

theorem wide34 : Wide 26082 26399 :=
  accept_ok checkedPack34.val checkedPack34.property

def pack35 : List Stage := [
    (1366875,11,38754937796474242301493187172904715016265740831112536322546454872923),
    (1366875,11,37069940728041453699048473690596298064240409518463363271921107577761),
    (1366875,11,25274961249022046021612397802795321290193198432081633082605942957466),
    (1366875,13,622498512031036266421661674960007955337150785648109395204103729240003282359400204),
    (1366875,13,800354970280081056509075055136994012229092371059442927358155365306843636428283794),
    (455625,12,233223834455713843662752472968238132866192270290599235186297311784125181720),
    (455625,11,10109987633140265144559702954285785433903757583825488664241288860241),
    (151875,11,53919898155117806890701639665694085075704420603316324347376704272835),
    (30375,10,2008674279381472514277445003138820490824285623828522238319561),
    (10125,8,548063135777182144531282829099998210074814805954),
    (675,6,12980743074793298958747928956072904),
    (675,6,3894227595661957441507684616049217),
    (225,6,20769190219504561415389185952038464),
    (15,3,140737494170240)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack35 : {s : List Stage // accept 26399 26698 s} :=
  ⟨pack35, by decide +kernel⟩

theorem wide35 : Wide 26399 26698 :=
  accept_ok checkedPack35.val checkedPack35.property

def pack36 : List Stage := [
    (1366875,11,38754937796474242807172858572607746520087370442839239517625353106459),
    (1366875,12,204954296584233310273120741251313229375837692280894873614158463242742652065),
    (1366875,13,444641820558200830549330252934042431069050401894421919954609855513120503431300179),
    (1366875,14,2610947999005823536397449785988516194977545745175348694831833679165717856502579828751001),
    (1366875,14,1740632127789223527624894377608170092096240766021394766474869325134642478770403201896594),
    (455625,13,978211661752938397330057348381124059840723802612831995885835046342463399592071492),
    (455625,12,42404361569630746656887340340071298120082050100787232986458073412501371786),
    (151875,12,226156444511603237912897450056525015573543677093846467134085359556017914832),
    (30375,10,2008674279381472514277519522995713584187187548867440959671561),
    (10125,8,548063135777182144531284028581344941899014318338),
    (675,7,54445182601577834370081160869872110535745),
    (675,6,3894227595661957858090707593020545),
    (225,6,20769190219504561847734812188208960),
    (15,3,140737494183296)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack36 : {s : List Stage // accept 26698 26891 s} :=
  ⟨pack36, by decide +kernel⟩

theorem wide36 : Wide 26698 26891 :=
  accept_ok checkedPack36.val checkedPack36.property

def pack37 : List Stage := [
    (1366875,13,681784075855344345469129566687644484717424110911577465938806681892805553453416532),
    (1366875,14,3605594116112247098805777824206537735975880216049742351538381838931164255192770072425690),
    (1366875,14,1864962966534543976376381882432406777774563015208906801167188555078373318150126049048608),
    (1366875,16,45932282950806129059324443003541840050399669756886931844319323783582822936975320690747152179811467410),
    (1366875,15,7300740296114851398811204987599487127330940643321258292557876475404393545000475212931269276683),
    (455625,14,4102917085736996531675048856545537515406826868433784307930905405770981751808909616229777),
    (455625,12,42404361569630746656887340340123217055041970656204870147123651337877329226),
    (151875,13,948568879840795507191017426362200244824260234784446567011587104668441903575482185),
    (30375,11,8424990564706827692524406033189554094154826038419507159338434836098),
    (10125,9,2298743402642778177536145360551824420944304581809681800),
    (675,7,54445182601577835092603358849745580334593),
    (675,6,3894227595661958076515319853702913),
    (225,6,20769190219504562072914826305865984),
    (15,3,140737494190144)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack37 : {s : List Stage // accept 26891 26993 s} :=
  ⟨pack37, by decide +kernel⟩

theorem wide37 : Wide 26891 26993 :=
  accept_ok checkedPack37.val checkedPack37.property

def pack38 : List Stage := [
    (1366875,11,38754937796474243754226117482181615948733817600752851033571309801947),
    (1366875,12,204954296584233310273124168472812708536622292672995278140880931950111111777),
    (1366875,11,25274961249022046021612682834258692965659620966391997818851030595098),
    (1366875,14,2610947999005823536397465803950981027626084360747945844340134849676323325123165710604313),
    (1366875,14,1740632127789223527624894377622440691911519576183194893049266714921774688027226534457042),
    (455625,12,233223834455713843662752472968613761105520673351611181996904892322450914776),
    (455625,12,42404361569630746656887340340258415355540307857703436996860473805104634122),
    (151875,11,53919898155117806890701639665793112576661628196954475854003464456323),
    (30375,10,2008674279381472514277639485844061498553486569006576625658633),
    (10125,8,548063135777182144531286304762485081133855410114),
    (675,6,12980743074793299906755817484452808),
    (675,6,3894227595661958637213553186677889),
    (225,6,20769190219504562652753363692309696),
    (15,3,140737494208192)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack38 : {s : List Stage // accept 26993 27261 s} :=
  ⟨pack38, by decide +kernel⟩

theorem wide38 : Wide 26993 27261 :=
  accept_ok checkedPack38.val checkedPack38.property

def pack39 : List Stage := [
    (1366875,11,38754937796474244389979463525619668814144178472688362494009775133211),
    (1366875,12,204954296584233310273125856507312890336402412046455091845175433968100211425),
    (1366875,11,25274961249022046021612808972877134408373412376161856529850632386330),
    (1366875,14,2610947999005823536397476576866339192546590684587894440553650208002884430799013622224985),
    (1366875,14,1740632127789223527624894377629502432231961669500284006740166978856437511974270153682770),
    (455625,12,233223834455713843662752472968776835332615645874878298622306137374870634072),
    (455625,12,42404361569630746656887340340385250874512277015197276008260246783689136458),
    (151875,11,53919898155117806890701639665835564802590632293358677390577727342787),
    (30375,10,2008674279381472514277710848785831288884571866151441219087305),
    (10125,8,548063135777182144531287858421397967092280084674),
    (675,6,12980743074793300326716557630260424),
    (675,6,3894227595661959157379385309914753),
    (225,6,20769190219504563189807700055330048),
    (15,3,140737494225280)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack39 : {s : List Stage // accept 27261 27515 s} :=
  ⟨pack39, by decide +kernel⟩

theorem wide39 : Wide 27261 27515 :=
  accept_ok checkedPack39.val checkedPack39.property

def pack40 : List Stage := [
    (1366875,11,38754937796474244831353051383939733542799333258037159182155076255579),
    (1366875,12,204954296584233310273126894173552054106623483637487539466627911818688505953),
    (1366875,13,444641820558200830549337308545098307202054488805495982260662922198069463515582227),
    (1366875,14,2610947999005823536397484058771755167302179908084482610967980641883595487775982163248537),
    (1366875,14,1740632127789223527624894377633842460197063605026288452068996740886740893649835969387730),
    (455625,14,4102917085736996531675048856553488103626189916362587797927670661942833950520115814129169),
    (455625,12,42404361569630746656887340340474105427596477840410578448449942220093179466),
    (151875,12,226156444511603237912897450057095426912378518525182417317276973910466416208),
    (30375,10,2008674279381472514277757537928413316012273147281926501603657),
    (10125,8,548063135777182144531288944565926592042562647682),
    (675,7,54445182601577839966086438366139991641793),
    (675,6,3894227595661959517667408381351169),
    (225,6,20769190219504563560228826046446208),
    (15,3,140737494237376)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack40 : {s : List Stage // accept 27515 27694 s} :=
  ⟨pack40, by decide +kernel⟩

theorem wide40 : Wide 27515 27694 :=
  accept_ok checkedPack40.val checkedPack40.property

def pack41 : List Stage := [
    (1366875,11,38754937796474245395492803260195551261831803656558183903748775672283),
    (1366875,12,204954296584233310273128114527517836540914893883947150412117778498066244385),
    (1366875,12,106010871066618163716635538797315406898229179917884945692199256817525262739),
    (1366875,14,2610947999005823536397493648980406258445056186568168968348711227658243602485094311985177),
    (1366875,14,1740632127789223527624894377638948736084594676867738036240738716603362509587086871025618),
    (455625,12,233223834455713843662752472969033293947010972592673667026331361828885161624),
    (455625,12,42404361569630746656887340340588048325093629476428372245038245562870857994),
    (151875,12,226156444511603237912897450057251183705295226724035686495846969755477674192),
    (30375,10,2008674279381472514277814362436721206057393370390829626741833),
    (10125,8,548063135777182144531290347109080500968506438082),
    (675,7,54445182601577841548079497232011002317121),
    (675,6,3894227595661959977034638824198401),
    (225,6,20769190219504564033106860203242752),
    (15,3,140737494252928)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack41 : {s : List Stage // accept 27694 27926 s} :=
  ⟨pack41, by decide +kernel⟩

theorem wide41 : Wide 27694 27926 :=
  accept_ok checkedPack41.val checkedPack41.property

def pack42 : List Stage := [
    (1366875,11,38754937796474245924556508871525744405152039510989952331233957196251),
    (1366875,12,204954296584233310273129178500803546279418803028321108899324859737179888417),
    (1366875,13,444641820558200830549341201084650469214879162187609669969965693083981573191844179),
    (1366875,14,2610947999005823536397502673546718650823663813660118460157233378247267449580615141898201),
    (1366875,14,1740632127789223527624894377643405233805800043099049375286467180750898431566866521198546),
    (455625,12,233223834455713843662752472969168143789476369956969612856005694374427696792),
    (455625,12,42404361569630746656887340340695719136508312641745034552641265592950274250),
    (151875,12,226156444511603237912897450057396487022653972169944371984926372877393674384),
    (30375,10,2008674279381472514277865454648306921550547880858019211971657),
    (10125,8,548063135777182144531291678816720278347948157506),
    (675,7,54445182601577843040347578286657012187393),
    (675,6,3894227595661960408254368374753857),
    (225,6,20769190219504564474459693210348800),
    (15,3,140737494267776)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack42 : {s : List Stage // accept 27926 28147 s} :=
  ⟨pack42, by decide +kernel⟩

theorem wide42 : Wide 27926 28147 :=
  accept_ok checkedPack42.val checkedPack42.property

def pack43 : List Stage := [
    (1366875,11,38754937796474246421467172189490406263269190700384791482681993684699),
    (1366875,12,204954296584233315416185156315371487914417871075483020343528995426672529505),
    (1366875,13,444641820558200830549342984909863411640511595076515170611991639242568717204944403),
    (1366875,14,2610947999005823536397511158181701052584770200957937225961574538211459961226576130698457),
    (1366875,14,1740632127789223527624894377647359072938448835599948399116853565784599135261487183643922),
    (455625,12,233223834455713843662752472969293933952875635962723727830325385249192367000),
    (455625,12,42404361569630746656887340340797466311067331127083709108914626282154323402),
    (151875,12,226156444511603237912897450057532033762576055485022613548731522351386817936),
    (30375,10,2008674279381472514277911728407556213915243996733277367648713),
    (10125,8,548063135777182144531292934966481693110787841986),
    (675,7,54445182601577844452335414495817311680001),
    (675,6,3894227595661960811326596764582081),
    (225,6,20769190219504564887665025056727552),
    (15,3,140737494281856)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack43 : {s : List Stage // accept 28147 28357 s} :=
  ⟨pack43, by decide +kernel⟩

theorem wide43 : Wide 28147 28357 :=
  accept_ok checkedPack43.val checkedPack43.property

def pack44 : List Stage := [
    (1366875,11,38754937796474246890609298474531555471334771438038363103483420973403),
    (1366875,12,204954296584233331587078951203264697947527090509213875619696733800275608353),
    (1366875,13,444641820558200830549344670655341277622501518895514166214491831370599116970895507),
    (1366875,14,2610947999005823536397519154307401529928342985567359600418185524897428178469363744743257),
    (1366875,14,1740632127789223527624894377650908333204463980140922927063505432431381820148519135836178),
    (455625,12,233223834455713843662752472969412406683093559353956144890894364455993050712),
    (455625,12,42404361569630746656887340340893638297914411973430991854190429400328806474),
    (151875,12,226156444511603237912897450057658869272741888061246892473524962531686983696),
    (30375,10,2008674279381472514277953931405315747365080690347197786190985),
    (10125,8,548063135777182144531294129725465319766673281730),
    (675,7,54445182601577845784043009237191621322881),
    (675,6,3894227595661961189629024251081857),
    (225,6,20769190219504565276100555462907008),
    (15,3,140737494295232)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack44 : {s : List Stage // accept 28357 28557 s} :=
  ⟨pack44, by decide +kernel⟩

theorem wide44 : Wide 28357 28557 :=
  accept_ok checkedPack44.val checkedPack44.property

def pack45 : List Stage := [
    (1366875,11,38754937796474247326136880480426960595413508886257145182142349428955),
    (1366875,12,204954296584233339586706434504135048621435888587804017201233781880447021793),
    (1366875,13,444641820558200830549346246061115355727780726388664396929936830637492846951389203),
    (1366875,14,2610947999005823536397526584790769438489810581643580172159904581985530479337942992801497),
    (1366875,14,1740632127789223527624894377654095924476066717638446816475884488826113926513903842076562),
    (455625,12,233223834455713843662752472969522168183306001677896755627281489511669544472),
    (455625,12,42404361569630746656887340340983538198679024309463052408614688769567346634),
    (151875,12,226156444511603237912897450057776296654531708738469630118518683388560004944),
    (30375,10,2008674279381472514277992312871854538612412694996202305594441),
    (10125,8,548063135777182144531295244204201849136497787586),
    (675,7,54445182601577847026025625041440754882497),
    (675,6,3894227595661961540909850483696897),
    (225,6,20769190219504565635262684533081152),
    (15,3,140737494307840)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack45 : {s : List Stage // accept 28557 28745 s} :=
  ⟨pack45, by decide +kernel⟩

theorem wide45 : Wide 28557 28745 :=
  accept_ok checkedPack45.val checkedPack45.property

def pack46 : List Stage := [
    (1366875,11,38754937796474247729511419496058546980187381455819237006004356642139),
    (1366875,12,204954296584233345496009924065842280100061810882435798957541278697794559841),
    (1366875,13,444641820558200830549347717257167809420601549442961592419932103960497235854885971),
    (1366875,14,2610947999005823536397533475342819616398103864688087657869809706647202310078833142528857),
    (1366875,14,1740632127789223527624894377656958626649160832351333246715258988906174848029043837359186),
    (455625,13,978211661752938397330057348386385466656066345437779629012120850058942044572487748),
    (455625,12,42404361569630746656887340341067514462504895195973527341084464657926454282),
    (151875,12,226156444511603237912897450057884664357255398076957568091990881233750721488),
    (30375,10,2008674279381472514278027038960691867802907957900732731740425),
    (10125,8,548063135777182144531296287847425372859190194114),
    (675,7,54445182601577848183005629517334264415297),
    (675,6,3894227595661961866294975100834433),
    (225,6,20769190219504565968529111719342208),
    (15,3,140737494319616)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack46 : {s : List Stage // accept 28745 28921 s} :=
  ⟨pack46, by decide +kernel⟩

theorem wide46 : Wide 28745 28921 :=
  accept_ok checkedPack46.val checkedPack46.property

def pack47 : List Stage := [
    (1366875,11,38754937796474248106578923812995728010445605017383115116525989404443),
    (1366875,13,859640625980436278104729847106525029558527882480147754242429481088910867488849229),
    (1366875,13,444641820558200830549349096503468811634972627680581845419913831954433084447534611),
    (1366875,14,2610947999005823536397539954518613994321858273044159314329803794118198415823802346513689),
    (1366875,14,1740632127789223527624894377659563869534851932969801323780334354633615151855944626601554),
    (455625,14,4102917085736996531675048856568083593776408162386602902971276171957924301574236853255313),
    (455625,12,42404361569630746656887340341145915538784981962772760852870386286707090954),
    (151875,12,226156444511603237912897450057985366177654017799551302913245400176925617552),
    (30375,10,2008674279381472514278059023516233293410147096160709119834889),
    (10125,8,548063135777182144531297265377503499705376299522),
    (675,7,54445182601577849269150123239381260840449),
    (675,6,3894227595661962170287998535171457),
    (225,6,20769190219504566279277537815960192),
    (15,3,140737494330752)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack47 : {s : List Stage // accept 28921 29087 s} :=
  ⟨pack47, by decide +kernel⟩

theorem wide47 : Wide 28921 29087 :=
  accept_ok checkedPack47.val checkedPack47.property

def pack48 : List Stage := [
    (1366875,11,38754937796474248458800895068569489681181215037441888084931295069851),
    (1366875,13,859640625980436295151131005169228760699627102047413309215694583069496603804722317),
    (1366875,13,444641820558200830549350383800015439367270850318115226853789921500794100245091731),
    (1366875,14,2610947999005823536397545970896147415939173417768756646436583798329134718197528740514969),
    (1366875,14,1740632127789223527624894377661948433027582301766884263463864098038493477934594852136466),
    (455625,14,4102917085736996531675048856569634479551680329277003949022245939982415245999289493382097),
    (455625,12,42404361569630746656887340341219438325806738691833930657532704987037846858),
    (151875,12,226156444511603237912897450058079447463241825778947146588767401581559436496),
    (30375,10,2008674279381472514278088349615248359032000732348470854951561),
    (10125,8,548063135777182144531298181516804964344246567362),
    (675,7,54445182601577850284459108459381826278721),
    (675,6,3894227595661962454014820693550529),
    (225,6,20769190219504566568633862192906752),
    (15,3,140737494341184)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack48 : {s : List Stage // accept 29087 29243 s} :=
  ⟨pack48, by decide +kernel⟩

theorem wide48 : Wide 29087 29243 :=
  accept_ok checkedPack48.val checkedPack48.property

def pack49 : List Stage := [
    (1366875,11,38754937796474248789100336885890781555822760736739885716103784852379),
    (1366875,13,859640625980436309960674209463971259429408756104304496718594133227678801732602189),
    (1366875,13,444641820558200830549351591406777865552201755265191871816088287276000748188236435),
    (1366875,14,2610947999005823536397551627319460843807590397799785367943516398718043846939482934505881),
    (1366875,15,7300740296114851398811204987814174081227165110647352425125978658821884387938153642660212805259),
    (1366875,15,3650372572508484803589641023450303217189020540955010036508783901259521955356973626491372603601),
    (455625,12,42404361569630746656887340341288431272796969193687216398927772159657669194),
    (151875,12,226156444511603237912897450058166908214018822015145108563290977086849448464),
    (30375,10,2008674279381472514278115432641545168581287215891589428430857),
    (10125,8,548063135777182144531299045710062732515628296002),
    (675,7,54445182601577851233654950534305967536705),
    (675,6,3894227595661962718601341751249857),
    (225,6,20769190219504566838849885469173504),
    (45,4,147574093915581283456)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack49 : {s : List Stage // accept 29243 29390 s} :=
  ⟨pack49, by decide +kernel⟩

theorem wide49 : Wide 29243 29390 :=
  accept_ok checkedPack49.val checkedPack49.property

def pack50 : List Stage := [
    (1366875,11,38754937796474249096015747976077927519977087466927045572858365120155),
    (1366875,14,3605594116112247991288075927933922893237360428047739669909113167622943399316393075454490),
    (1366875,13,444641820558200830549352725453735330649697664922559730429317750667766829909056851),
    (1366875,14,2610947999005823536397556898077551699766889769310167360124750920486488608382477462705241),
    (1366875,15,7300740296114851398811204987822581582637873831831010693807643425508036274597974886540338049355),
    (1366875,15,3650372572508484803589898760540441178660183870046029736215610854897208835053469673306418096977),
    (455625,12,42404361569630746656887340341352894379921826967805746728266886395861964106),
    (151875,12,226156444511603237912897450058248445328355537359661964421000076264021466320),
    (30375,10,2008674279381472514278140355671913072696505734320902704491273),
    (10125,9,2298743402642778177536209079815556671911861147798385288),
    (3375,9,2298743699510260148741255342431859978635668158328642817),
    (675,6,3894227595661962965173461615112001),
    (225,6,20769190219504567089925607376325120),
    (45,4,147574094292733108352)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack50 : {s : List Stage // accept 29390 29528 s} :=
  ⟨pack50, by decide +kernel⟩

theorem wide50 : Wide 29390 29528 :=
  accept_ok checkedPack50.val checkedPack50.property

def pack51 : List Stage := [
    (1366875,11,38754937796474249383931633251123719405024793324022842664201939103579),
    (1366875,14,3605594116112248040139507053536462208069565328917502244969913836319103554548640987796186),
    (1366875,14,1864962966534543976376476781787027998414177443137591505271072726273368037748162193839584),
    (1366875,14,2610947999005823536397561834592443530091308319155463151221372873920592053790529109669145),
    (1366875,15,7300740296114851398811204987830346308720539263347088670498500324906351075859109656335287636427),
    (1366875,15,3650372572508484803590018894062790003180015452327034364976521873243777453673391061687103966225),
    (455625,12,42404361569630746656887340341413176096408115824719701289406399096658114058),
    (151875,12,226156444511603237912897450058324407255478775623027893805751050513277566352),
    (30375,11,8424990564706827692526958075239351456820552345640411806091005711362),
    (10125,9,2298743402642778177536212268749806226179253957302211400),
    (3375,9,2298743699510260148741281151006634859269859104771587521),
    (675,6,3894227595661963195982980367257793),
    (225,6,20769190219504567325238727903324864),
    (45,4,147574094546404622976)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack51 : {s : List Stage // accept 29528 29658 s} :=
  ⟨pack51, by decide +kernel⟩

theorem wide51 : Wide 29528 29658 :=
  accept_ok checkedPack51.val checkedPack51.property

def pack52 : List Stage := [
    (1366875,11,38754937796474249654309495393706574387062066507545708452362227338843),
    (1366875,14,3605594116112248084245987000078242170023173894178680559270776112211517104651895637340570),
    (1366875,14,1864962966534543976376480972682403703271234633693770040447380951182780430462967376311456),
    (1366875,14,2610947999005823536397566488286166011031400289803546599358327614392422410886077981971545),
    (1366875,15,7300740296114851398811204987837545392525805769767171503105507116597138823887866423336324886731),
    (1366875,15,3650372572508484803590107969726578270083113796928114306018034667788777047859192183169740499729),
    (455625,12,42404361569630746656887340341470321769687016907195884920075159722105033994),
    (151875,12,226156444511603237912897450058395839342985871447482820761749956247580105872),
    (30375,11,8424990564706827692527048672036575833536123515674896575294217188098),
    (10125,9,2298743402642778177536215279420652344411017023036649992),
    (3375,9,2298743699510260148741299016958070461230370401116019905),
    (675,6,3894227595661963413281698358243457),
    (225,6,20769190219504567547041047669164544),
    (45,4,147574094746120610432)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack52 : {s : List Stage // accept 29658 29781 s} :=
  ⟨pack52, by decide +kernel⟩

theorem wide52 : Wide 29658 29781 :=
  accept_ok checkedPack52.val checkedPack52.property

def pack53 : List Stage := [
    (1366875,11,38754937796474249908610836041157395384312398890840493167292918328219),
    (1366875,14,3605594116112248124254554564703904258603189214268155288650391725077252613803670429830874),
    (1366875,14,1864962966534543976376484932178651994964692421877698856692061426433962305780505078731232),
    (1366875,14,2610947999005823536397570859158725272570790646795631267645718151115168093269241106330009),
    (1366875,15,7300740296114851398811204987844255967073667797538019072612227482701059407771790665232494169547),
    (1366875,15,3650372572508484803590180114543859566310861290067137772627523225152318208473229022449320658961),
    (455625,12,42404361569630746656887340341523982950780956673720830331151239194013921866),
    (151875,12,226156444511603237912897450058462741590876824833026745288997919366299056592),
    (30375,11,8424990564706827692527132648298740168298901222984079715211325280322),
    (10125,9,2298743402642778177536218092021049675676834877052620616),
    (3375,9,2298743699510260148741313119571734689595653136530078209),
    (675,6,3894227595661963615943715412790913),
    (225,6,20769190219504567754206666230130496),
    (45,4,147574094912282165440)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack53 : {s : List Stage // accept 29781 29897 s} :=
  ⟨pack53, by decide +kernel⟩

theorem wide53 : Wide 29781 29897 :=
  accept_ok checkedPack53.val checkedPack53.property

def pack54 : List Stage := [
    (1366875,11,38754937796474250146835655193476265473485912945169754645269130839835),
    (1366875,14,3605594116112248160596568868376856132362602584765382275439109902911512841230648096926234),
    (1366875,14,1864962966534543976376488634564751905387840973544448429611729450423597739618789549223200),
    (1366875,14,2610947999005823536397574921499106476584933019890670125728559633756223558693680047787289),
    (1366875,15,7300740296114851398811204987850426610346709060432314628215095166365627678353448653043361720651),
    (1366875,15,3650372572508484803590240936183540659196335225406246139549890421518073936867454809217462772625),
    (455625,12,42404361569630746656887340341574159639523781644628458944724640858042600906),
    (151875,12,226156444511603237912897450058525113999068559029923110145438451928435332368),
    (30375,11,8424990564706827692527210700924214991960402243152148553112471022466),
    (10125,9,2298743402642778177536220746165084199471981485509913224),
    (3375,9,2298743699510260148741324845340480988723455037684913537),
    (675,6,3894227595661963806220831344585345),
    (225,6,20769190219504567947861483761500864),
    (45,4,147574095054284528960)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack54 : {s : List Stage // accept 29897 30006 s} :=
  ⟨pack54, by decide +kernel⟩

theorem wide54 : Wide 29897 30006 :=
  accept_ok checkedPack54.val checkedPack54.property

def pack55 : List Stage := [
    (1366875,11,38754937796474250370445454836443148223136964668556116255840447308059),
    (1366875,14,3605594116112248194026908494910347959967248619662305173984678619824365932703802216760346),
    (1366875,14,1864962966534543976376492105551724402648851625173177557048844733399209326008261622449952),
    (1366875,14,2610947999005823536397578778151362845595695434440537632835873251213934237460632329594585),
    (1366875,15,7300740296114851398811204987856211588421698350170365813805366456568580662633523330668040110923),
    (1366875,15,3650372572508484803590293885518794944033689284650298004614039139198192487961442666757192760721),
    (455625,12,42404361569630746656887340341621548734452176151101629645260297409031645130),
    (151875,13,948568879840795507191017426370517652067119243258967895854256388269870600037420361),
    (30375,11,8424990564706827692527283526811370835372143351763287038568343356802),
    (10125,9,2298743402642778177536223241852760638167443317949547656),
    (3375,9,2298743699510260148741334946931853244126109143423332225),
    (675,6,3894227595661963985238946597340417),
    (225,6,20769190219504568129131400438553792),
    (45,4,147574095179107022848)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack55 : {s : List Stage // accept 30006 30109 s} :=
  ⟨pack55, by decide +kernel⟩

theorem wide55 : Wide 30006 30109 :=
  accept_ok checkedPack55.val checkedPack55.property

def pack56 : List Stage := [
    (1366875,12,162549990619503135102348495295855029541467700502625865733610352824062666388),
    (1366875,14,3605594116112248224653413282394993586901320733442805172237821733642765867936486732422234),
    (1366875,14,1864962966534543976376495396561586903036874695395554870034983903679014361225179902599008),
    (1366875,15,10951109636022121682006525357089235490139011489188939701435974842296196015343278040602749265618),
    (1366875,15,7300740296114851398811204987861585190283797543667303328768875692715796404808664859955089464203),
    (1366875,16,15310765503109385220262014281550965110021404732711798327191651443488220335124924170139390017984615889),
    (455625,12,42404361569630746656887340341666150235566140212947368894223718735987687498),
    (151875,13,948568879840795507191017426370748569368676779570761210309966154972575773040141705),
    (30375,11,8424990564706827692527351474409434502305040647204218228283002412482),
    (10125,9,2298743402642778177536225598891124342692409943219068104),
    (3375,9,2298743699510260148741343800679628120926827792631154689),
    (675,6,3894227595661964152998060902620673),
    (225,6,20769190219504568300268216074974528),
    (45,4,147574095289434001728)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack56 : {s : List Stage // accept 30109 30206 s} :=
  ⟨pack56, by decide +kernel⟩

theorem wide56 : Wide 30109 30206 :=
  accept_ok checkedPack56.val checkedPack56.property

def pack57 : List Stage := [
    (1366875,13,681784075855344481069018659898850443015042941992891147340869977042173561298320788),
    (1366875,14,3605594116112248253015282215595841615293799937842142185398036081630973737989508624642970),
    (1366875,15,18251844212919961867509470816209206552619139593007614386017031204804552429139010851737777829472),
    (1366875,16,45932282950806129059326757488964444401546301326815642823079394595442356536694360416550759948651167186),
    (1366875,15,7300740296114851398811204987866624548971391038244782283933051748823806420545464497466272215691),
    (1366875,16,15310765503109385220262014281592806972805566052025735238373593482039390723824310942338869244125342993),
    (455625,12,42404361569630746656887340341708312592092477620888839318737586189758191434),
    (151875,13,948568879840795507191017426370966333153059193251740807241510521301122509117947081),
    (30375,11,8424990564706827692527415240616942677149698105522739951176439919810),
    (10125,9,2298743402642778177536227817280170590684902091300631560),
    (3375,9,2298743699510260148741351723496460398549444229397831425),
    (675,6,3894227595661964311749974342546881),
    (225,6,20769190219504568461271930939198592),
    (45,4,147574095389291997504)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack57 : {s : List Stage // accept 30206 30298 s} :=
  ⟨pack57, by decide +kernel⟩

theorem wide57 : Wide 30206 30298 :=
  accept_ok checkedPack57.val checkedPack57.property

def pack58 : List Stage := [
    (1366875,13,681784075855344484334317489171154275806485950641706348448791522791043758171198292),
    (1366875,14,3605594116112248279328194893561093611681539835116999952613592607680147529014402883619162),
    (1366875,15,18251844212919961867509581783352593889304722888597104646076057091606922842413102847734423850080),
    (1366875,16,45932282950806129059326814028084428645256153309806521737497125970013152722312588694602821300523996114),
    (1366875,15,7300740296114851398811204987871329664490608813143262960069439099863912769254704987904870811787),
    (1366875,16,15310765503109385220262014281630443076890546439038587792952393788166445380703977300525867062313976529),
    (455625,12,42404361569630746656887340341748035804031188374926031474068934031052729674),
    (151875,13,948568879840795507191017426371170943420614933528710437757942523044874343856050825),
    (30375,11,8424990564706827692527475173882956010157751674715260434740821199554),
    (10125,9,2298743402642778177536229936633985361641319628797741512),
    (3375,9,2298743699510260148741358834224593848391590743677695233),
    (675,6,3894227595661964460368787278711873),
    (225,6,20769190219504568613268444938068608),
    (45,4,147574095479486316544)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack58 : {s : List Stage // accept 30298 30385 s} :=
  ⟨pack58, by decide +kernel⟩

theorem wide58 : Wide 30298 30385 :=
  accept_ok checkedPack58.val checkedPack58.property

def pack59 : List Stage := [
    (1366875,8,525227346918474660801601353581048081824769481621),
    (1366875,9,2777648670210803031483076961587657123898002779827681499),
    (1366875,10,14060709323981373879844284967518640173776455408700198385154465),
    (1366875,11,35384943659609931866140416639567587588593619182720264946994972039571),
    (1366875,12,98943481122502335416862386960469218167809138779405528065580607006016633433),
    (1366875,12,49471751513741352406742363248695304013707023355521342628133075687426549330),
    (455625,9,574686261708181129083624395820940585664243601367703256),
    (151875,10,12855505503444148752856645504561527129563252320364142140424522),
    (30375,9,478905267567985657281498095017959777779772758433832592),
    (10125,7,130668434089942489750697501680460973792393),
    (3375,7,130668450964905113593284512876606730820482),
    (675,6,3894227595661965846351811509592129),
    (225,5,4951760821224348550264711361),
    (45,4,147574096206409586240)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack59 : {s : List Stage // accept 30385 31209 s} :=
  ⟨pack59, by decide +kernel⟩

theorem wide59 : Wide 30385 31209 :=
  accept_ok checkedPack59.val checkedPack59.property

def pack60 : List Stage := [
    (1366875,13,652141293943179156560652405106047797796513542838156690252594973915619029869536794),
    (1366875,14,1864962966534543976376020128452800644378064154015147410827352827891438162607463937484320),
    (1366875,13,1007854443665081287469097270383870052226364628996997904898373801002457406106111705),
    (1366875,13,207499565261091409365009121139138432290123150528850057144697094606163266576720459),
    (455625,13,385356256733893145309247655045106407772950191080488632205070747448558902888242705),
    (455625,12,42404361569630746656887340334965123144434391400971254021692497336858185226),
    (151875,11,53919903377664535113290820297374588167851724857812426698581189727056),
    (10125,9,1053591232408434367303646187278198502051217148763317122),
    (10125,9,2298743402642778177535852315314110080157261293609951944),
    (675,7,54445182601577764139029313129211945948033),
    (225,5,4951760821224345281793463937),
    (45,4,147574095338288055808),
    (15,3,140737493163264)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack60 : {s : List Stage // accept 10403 10479 s} :=
  ⟨pack60, by decide +kernel⟩

theorem wide60 : Wide 10403 10479 :=
  accept_ok checkedPack60.val checkedPack60.property

def pack61 : List Stage := [
    (1366875,13,652141293943179156560653005844432813900773721856564430546347958781915322301167578),
    (1366875,14,1864962966534543976376024216503982137047495554183916022533671871050280734177927140882400),
    (1366875,13,1007854443665081287469097270384131661050807290699392016148534034000103470359257305),
    (1366875,13,207499565261091409365009121139280197983440720236264625522272028471707632912708555),
    (455625,13,385356256733893145309247655045297864524376155160904453440901625930736807875063697),
    (455625,12,42404361569630746656887340335032025397476102398671703781157938495486566410),
    (151875,12,226156466416551870283816140736609949784090491140387220412109326118512376521),
    (10125,9,1053591232408434367303648267017828123793702454582457602),
    (10125,9,2298743402642778177535854791194651442923204329232544904),
    (675,7,54445182601577765244063163570420789683521),
    (225,5,4951760821224345304342047041),
    (45,4,147574095364594735040),
    (15,3,140737493168128)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack61 : {s : List Stage // accept 10479 10549 s} :=
  ⟨pack61, by decide +kernel⟩

theorem wide61 : Wide 10479 10549 :=
  accept_ok checkedPack61.val checkedPack61.property

def pack62 : List Stage := [
    (1366875,13,652141293943179156560653557542950291783038421726617013055243522337148772956129242),
    (1366875,14,1864962966534543976376027867467935901493216466817900058421021250537597346490453131413472),
    (1366875,15,17730362878647494684104078896921448041957472705871109206733163852884540855574686004595862948946),
    (1366875,13,207499565261091409365009121139408810158886268942334605051855904478967953783145483),
    (455625,13,385356256733893145309247655045470321751380774628302871089415303787909013404532689),
    (455625,12,42404361569630746656887340335090913317969019052337260521244287459494867018),
    (151875,12,226156466416551870283816140736655248179504224781868177575074545633189317321),
    (10125,9,1053591232408434367303650148687018403302082387529844034),
    (10125,9,2298743402642778177535857009583622133022697157896586376),
    (675,7,54445182601577766193258912195630382855553),
    (225,5,4951760821224345325011581505),
    (45,4,147574095388485494848),
    (15,3,140737493172608)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack62 : {s : List Stage // accept 10549 10613 s} :=
  ⟨pack62, by decide +kernel⟩

theorem wide62 : Wide 10549 10613 :=
  accept_ok checkedPack62.val checkedPack62.property

def pack63 : List Stage := [
    (1366875,10,8838162595758784699212022511260570520684900955352195811397204),
    (1366875,11,25274961249022046021607915351917458619628994715173165837458592117082),
    (1366875,11,57289892291980852944612109893806021208305100743577507928050240207328),
    (1366875,12,49471751513741352406742363247836376849413530602656620753679676981572685650),
    (455625,11,21904967112157757202865448962601043605444832138286593705938793420888),
    (455625,11,10109987633140265144559702953167489039116930658141137400912237174417),
    (151875,9,3064991652630882021713365491986782097875816457817415434),
    (10125,8,251195724584683029008783489606490355603474107401),
    (10125,8,548063135777182144531217712372445281608018834818),
    (675,6,12980743074793283746710283084247752),
    (225,5,4951760821224345396415428097),
    (45,3,35184406154305),
    (15,3,140737493188224)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack63 : {s : List Stage // accept 10613 10837 s} :=
  ⟨pack63, by decide +kernel⟩

theorem wide63 : Wide 10613 10837 :=
  accept_ok checkedPack63.val checkedPack63.property

def pack64 : List Stage := [
    (1366875,10,8838162595758784699212048597365830877839092689104338516871700),
    (1366875,11,25274961249022046021608075290107244652797030964005251611899816734106),
    (1366875,12,148415210731276575665851615401745035062243996276611915306023078215524447712),
    (1366875,12,49471751513741352406742363247944396110221171592959727979322394046687251154),
    (455625,11,21904967112157757202865448962634025081745412237674435573758273688472),
    (455625,11,10109987633140265144559702953210522806295112796096917738471023074065),
    (151875,9,3064991652630882021713365491988807993422352685195730250),
    (10125,8,251195724584683029008785057432447521068151375753),
    (10125,8,548063135777182144531219506872061178814103449986),
    (675,6,12980743074793284397480502253743880),
    (225,5,4951760821224345469698323329),
    (45,3,35184406174337),
    (15,3,140737493204288)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack64 : {s : List Stage // accept 10837 11069 s} :=
  ⟨pack64, by decide +kernel⟩

theorem wide64 : Wide 10837 11069 :=
  accept_ok checkedPack64.val checkedPack64.property

def pack65 : List Stage := [
    (1366875,10,8838162595758784699212072772705431346247959355247049011020244),
    (1366875,11,25274961249022046021608217108938483039756792326144279147761084573210),
    (1366875,12,148415210731276575665852739297001031041847400320091283806567593710885449248),
    (1366875,12,49471751513741352406742363248044401038729248290367165124783908028657877714),
    (455625,11,21904967112157757202865448962663932717790756582483219844306408491864),
    (455625,11,10109987633140265144559702953248073506544768100466663395998273541137),
    (151875,9,3064991652630882021713365491990626104821124644679079754),
    (10125,8,251195724584683029008786497754491634649871859593),
    (10125,8,548063135777182144531221145533556119719568386562),
    (675,6,12980743074793284954801024323463048),
    (225,5,4951760821224345538149379393),
    (45,3,35184406192769),
    (15,3,140737493219392)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack65 : {s : List Stage // accept 11069 11287 s} :=
  ⟨pack65, by decide +kernel⟩

theorem wide65 : Wide 11069 11287 :=
  accept_ok checkedPack65.val checkedPack65.property

def pack66 : List Stage := [
    (1366875,10,8838162595758784699212095369586430293271799612076927524468372),
    (1366875,11,25274961249022046021608345686699767496369861003924883388797029112666),
    (1366875,12,148415210731276575665853629351786681485213590419610253327552579043093832544),
    (1366875,12,49471751513741352406742363248137436982701248876206056697884154689212839826),
    (455625,12,233223834455713843662752472963841400526452540012692074056668930084843487192),
    (455625,11,10109987633140265144559702953281636521717681347088683501916944779665),
    (151875,9,3064991652630882021713365491992283655740338733245435466),
    (10125,8,251195724584683029008787838906822719466950554697),
    (10125,8,548063135777182144531222647246401665303065583362),
    (675,6,12980743074793285444567547687656648),
    (675,6,3894227595661943209003170029806465),
    (45,3,35184406209985),
    (15,3,140737493233600)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack66 : {s : List Stage // accept 11287 11493 s} :=
  ⟨pack66, by decide +kernel⟩

theorem wide66 : Wide 11287 11493 :=
  accept_ok checkedPack66.val checkedPack66.property

def pack67 : List Stage := [
    (1366875,11,37069940728041453699044176614691144290276748876492455391626871388065),
    (1366875,11,25274961249022046021608463114086375768670453393232801095934385261978),
    (1366875,13,622498512031036266421595673426526945836765265645369374596248410365963913669588812),
    (1366875,12,49471751513741352406742363248224549289817584742452874540156090342475245906),
    (455625,12,233223834455713843662752472964324351064913556028495221676864851085915533720),
    (455625,11,10109987633140265144559702953311876466089043572144090358873953336401),
    (151875,10,12855506748596318987200455736531561367562574175590114990438275),
    (10125,8,251195724584683029008789085611811761988660045385),
    (10125,8,548063135777182144531224040344798964582816878978),
    (675,6,12980743074793285882542671578992392),
    (675,6,3894227595661944652406911000041217),
    (225,5,4951760821224343354158408897),
    (15,3,140737493246976)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack67 : {s : List Stage // accept 11493 11688 s} :=
  ⟨pack67, by decide +kernel⟩

theorem wide67 : Wide 11493 11688 :=
  accept_ok checkedPack67.val checkedPack67.property

def pack68 : List Stage := [
    (1366875,11,37069940728041453699044259894055353479224150603629196984419850348321),
    (1366875,11,25274961249022046021608571481793585602692785885231404799029787966874),
    (1366875,13,622498512031036266421598419659309311989690379971833649414558039969058545197606604),
    (1366875,12,49471751513741352406742363248306783307675590551154583324371855799256570066),
    (455625,12,233223834455713843662752472964604155750920171857281636147756144649996820760),
    (455625,11,10109987633140265144559702953339707184064413239768768101050063989905),
    (151875,10,12855506748596318987200455736537463866722974843244697191409347),
    (10125,8,251195724584683029008790261481291176564300142025),
    (10125,8,548063135777182144531225338995849717968376906050),
    (675,6,12980743074793286282237195684888328),
    (675,6,3894227595661945535112495409858497),
    (225,6,20769190219504549414418596770834752),
    (15,3,140737493259712)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack68 : {s : List Stage // accept 11688 11874 s} :=
  ⟨pack68, by decide +kernel⟩

theorem wide68 : Wide 11688 11874 :=
  accept_ok checkedPack68.val checkedPack68.property

def pack69 : List Stage := [
    (1366875,11,37069940728041453699044338643579614218694081013389460779365676323809),
    (1366875,11,25274961249022046021608672183618054983370348433218440950784868445018),
    (1366875,13,622498512031036266421600859392876815336258987982039364617853357599717582885852108),
    (1366875,12,49471751513741352406742363248384487485502070112841376861486125169056122386),
    (455625,12,233223834455713843662752472964819148894532022750919120315553231116081794584),
    (455625,11,10109987633140265144559702953365294829242298672312026609189655370385),
    (151875,11,53919898155117806890701639664855258905140126380628036673622164345795),
    (10125,8,251195724584683029008791366515262089093509251849),
    (10125,8,548063135777182144531226552644288017098674499330),
    (675,6,12980743074793286648154719364279432),
    (675,6,3894227595661946218533793087305281),
    (225,6,20769190219504550219437090024429056),
    (15,3,140737493271872)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack69 : {s : List Stage // accept 11874 12051 s} :=
  ⟨pack69, by decide +kernel⟩

theorem wide69 : Wide 11874 12051 :=
  accept_ok checkedPack69.val checkedPack69.property

def pack70 : List Stage := [
    (1366875,8,502391378390642824979987968768456924189015367771),
    (1366875,11,25274961249022046021608837348548403070239261414994671626985382066330),
    (1366875,12,148415210731276575665856530433345185463491185986527144728315443314028167136),
    (1366875,11,45494912812960197726913239371486918384358548694800950211174552268569),
    (455625,11,55604895223549328723610037080079088671608163791317216988174043821707),
    (455625,11,10109987633140265144559702953407082444560414508550041924757879498833),
    (151875,10,12855505503444148752856645504228313205024753093816065379234122),
    (10125,7,59889727731867558719824126472692085523472),
    (10125,8,548063135777182144531228569095199540890468858882),
    (675,6,12980743074793287241504061538417096),
    (675,6,3894227595661947193563203949528321),
    (225,5,4951760821224344087524128257),
    (15,3,140737493292288)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack70 : {s : List Stage // accept 12051 12351 s} :=
  ⟨pack70, by decide +kernel⟩

theorem wide70 : Wide 12051 12351 :=
  accept_ok checkedPack70.val checkedPack70.property

def pack71 : List Stage := [
    (1366875,12,204954296584233310273118784296593815539292477837691036572211049206777643873),
    (1366875,11,25274961249022046021608911916681692933238443754914738572289590942810),
    (1366875,14,2610947999005823536397209362290983916974716837213963898919551815939870032256800935120153),
    (1366875,13,800354970280081056509075055125721445861125832860758586028526504102300360293217810),
    (455625,12,233223834455713843662752472965249483639954819340591024286295207993494207960),
    (455625,12,42404361569630746656887340336365889051222568396495873633954571989579205706),
    (151875,11,53919898155117806890701639665006292449332871915591961197795468903235),
    (10125,8,251195724584683029008794058264685371971070587721),
    (10125,8,548063135777182144531229489956858481195971502018),
    (675,6,12980743074793287507216481697652104),
    (675,6,3894227595661947594383612929878337),
    (225,6,20769190219504551737150311550944640),
    (15,3,140737493301760)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack71 : {s : List Stage // accept 12351 12490 s} :=
  ⟨pack71, by decide +kernel⟩

theorem wide71 : Wide 12351 12490 :=
  accept_ok checkedPack71.val checkedPack71.property

def pack72 : List Stage := [
    (1366875,13,859640625980436110211786133451971441694913659276275061312123097560369017723302029),
    (1366875,13,444641820558200830549267904869749619044296329002778608879139876373418046116341395),
    (1366875,14,2610947999005823536397213141810244811441379308269843797001270776271023195336632867496025),
    (1366875,14,3356932053265625095640239540016406266495745107887281430866902336875973552589367031902283),
    (455625,14,4102917085736996531675048856490600598644973174982569588097949668887700786448868940983505),
    (455625,12,42404361569630746656887340336408051407915059046418854813341703729914322826),
    (151875,12,226156444511603237912897450053577483350918295495184053793133462917376386064),
    (10125,9,1053591232408434367303702875039126397085120348281385282),
    (10125,9,2298743402642778177535916054383721257095889345185591496),
    (675,7,54445182601577785564408757076346972939265),
    (675,6,3894227595661947804926918594903361),
    (225,6,20769190219504551962330318152407232),
    (15,3,140737493306944)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack72 : {s : List Stage // accept 12490 12566 s} :=
  ⟨pack72, by decide +kernel⟩

theorem wide72 : Wide 12490 12566 :=
  accept_ok checkedPack72.val checkedPack72.property

def pack73 : List Stage := [
    (1366875,10,11650302928059847447066261212240356060266698268646894050493076),
    (1366875,11,25274961249022046021609070809526540089142303090736150909083317971482),
    (1366875,12,148415210731276575665857765402549651795484947406270063462329054391798870368),
    (1366875,13,800354970280081056509075055127638936138578640965961912156944942670649889584333650),
    (455625,11,55604895223549328723610037080168562343473646066243859002090966493195),
    (455625,11,10109987633140265144559702953465651567365951942045023326061684595281),
    (151875,10,12855505503444148752856645504255290397430398897848225666688394),
    (10125,9,1724057734669849550336193262016895723648122578312904841),
    (10125,8,548063135777182144531231459184101798591861632386),
    (675,6,12980743074793288067914726304918344),
    (675,6,3894227595661948397150338045180033),
    (225,5,4951760821224344394614324737),
    (15,3,140737493322368)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack73 : {s : List Stage // accept 12566 12793 s} :=
  ⟨pack73, by decide +kernel⟩

theorem wide73 : Wide 12566 12793 :=
  accept_ok checkedPack73.val checkedPack73.property

def pack74 : List Stage := [
    (1366875,12,204954296584233310273121628378959861275657455310992181354807244401488457185),
    (1366875,12,106010871066618163716619262049516140659996007562491794976228017230087748883),
    (1366875,14,2610947999005823536397229442593970943174543408502601214760829085546148650556557682833177),
    (1366875,13,800354970280081056509075055128216229334107239537339123487932288812242981830287570),
    (455625,12,233223834455713843662752472965588524705567292952281747085200315964061411416),
    (455625,12,42404361569630746656887340336595168643456393077702518198654486687106496074),
    (151875,12,226156444511603237912897450053909555426179318097288054884079049929069984400),
    (10125,9,1724057734669849550336211108161191527335150213311258121),
    (10125,8,548063135777182144531232200595798361046847867714),
    (675,7,54445182601577788190044953897528697060033),
    (675,6,3894227595661948684254849186666177),
    (225,6,20769190219504552893449653585735616),
    (15,3,140737493330240)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack74 : {s : List Stage // accept 12793 12909 s} :=
  ⟨pack74, by decide +kernel⟩

theorem wide74 : Wide 12793 12909 :=
  accept_ok checkedPack74.val checkedPack74.property

def pack75 : List Stage := [
    (1366875,14,3605594116112247098805778518335772946718724926710245841352755023557998965616425552353562),
    (1366875,14,1864962966534543976376132022786488951228308278342903950769744579377381276169500118260000),
    (1366875,14,2610947999005823536397232245094631208919003901489106536160634346291987486047991323461209),
    (1366875,14,3356932053265625095640239540025687060208826407922234813263372219478061486801093393159691),
    (455625,14,4102917085736996531675048856496221793111694856583671671916630017107587820165313376064145),
    (455625,12,42404361569630746656887340336627574421715300481114110609587924984448976330),
    (151875,12,226156444511603237912897450053962868152314157232072886092784329240167090704),
    (10125,10,7231222252756688648373400423438601995666276962424796446758658),
    (10125,9,2298743402642778177535926987872481075111285029490955848),
    (675,7,54445182601577788648114579297094591089217),
    (675,6,3894227595661948830621855329822337),
    (225,6,20769190219504553047697960687402816),
    (15,3,140737493334336)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack75 : {s : List Stage // accept 12909 12970 s} :=
  ⟨pack75, by decide +kernel⟩

theorem wide75 : Wide 12909 12970 :=
  accept_ok checkedPack75.val checkedPack75.property

def pack76 : List Stage := [
    (1366875,9,2777648670210802162416979337273942303723364924275846875),
    (1366875,9,1436715208968851471900584587741638066507480244593376545),
    (1366875,11,35384943659609931866135418832324238948040999259023861289226135703699),
    (1366875,12,98943481122502335416862386955488136520162369786003697434541819010524937305),
    (455625,10,13257240110289890461828717489306728435313991939444456578360338),
    (455625,9,574686261708181129083624395749363659893554266101269656),
    (151875,10,12855505503444148752856645504282980644110920290486834262998602),
    (30375,9,478905267567985657281216973624550123154818671242415952),
    (10125,7,130668434089942489750679765374839829568585),
    (675,5,3094850319574663422163013442),
    (675,6,3894227595661949753859900273627201),
    (225,5,4951760821224344732843044289),
    (15,3,140737493361792)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack76 : {s : List Stage // accept 12970 13376 s} :=
  ⟨pack76, by decide +kernel⟩

theorem wide76 : Wide 12970 13376 :=
  accept_ok checkedPack76.val checkedPack76.property

def pack77 : List Stage := [
    (1366875,9,2777648670210802287447505675587583790310238424023224411),
    (1366875,9,1436715208968851471900594867598047697067466743364755553),
    (1366875,11,35384943659609931866135630341007567315519057915578397159737132904723),
    (1366875,12,98943481122502335416862386956124056280571768089601443561809411507154115993),
    (455625,10,13257240110289890461828717489320494330874250193335464724563922),
    (455625,10,2410408886227670942439962137599795186578032985218575491730244),
    (151875,10,12855505503444148752856645504298251874829785025754573495394122),
    (30375,9,478905267567985657281245238276669744570510674431373328),
    (10125,7,130668434089942489750680310310513389895817),
    (675,5,3094850319574663570607846850),
    (675,6,3894227595661950534108646310998273),
    (225,5,4951760821224344925042859137),
    (15,3,140737493386880)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack77 : {s : List Stage // accept 13376 13748 s} :=
  ⟨pack77, by decide +kernel⟩

theorem wide77 : Wide 13376 13748 :=
  accept_ok checkedPack77.val checkedPack77.property

def pack78 : List Stage := [
    (1366875,11,48864912172373137176757498035419865674759183025357836664394102956244),
    (1366875,11,25274961249022046021609626934485208209363832910629274806650581895834),
    (1366875,12,148415210731276575665860534948851731423971779518939737930761310035768070432),
    (1366875,14,1740632127789223527624894377615115356136432308947292417691118617111235301823096571126162),
    (455625,12,233223834455713843662752472966269742893707295043637649395363877442716264600),
    (455625,11,10109987633140265144559702953603475928533962761138041868950765911121),
    (151875,10,12855505503444148752856645504304847620440519674861018518719498),
    (30375,10,2008674279381472514277399560110326457098750814199871330672393),
    (10125,8,548063135777182144531238467177481216445838609858),
    (675,6,12980743074793289993203901744892872),
    (675,6,3894227595661950876382268457033025),
    (225,5,4951760821224345009063169729),
    (15,3,140737493398336)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack78 : {s : List Stage // accept 13748 13919 s} :=
  ⟨pack78, by decide +kernel⟩

theorem wide78 : Wide 13748 13919 :=
  accept_ok checkedPack78.val checkedPack78.property

def pack79 : List Stage := [
    (1366875,9,2777648670210802409736502818055836046971615922623436187),
    (1366875,10,6026020347838889603998609978516313107819336944758939448087693),
    (1366875,11,35384943659609931866135905964348876814185810474035534371163869115667),
    (1366875,12,98943481122502335416862386956679484303983268177372677990786663516809814553),
    (455625,10,13257240110289890461828717489338043371983199952129819094618066),
    (455625,11,10109987633140265144559702953642522010338297765545148557615692616465),
    (151875,10,12855505503444148752856645504317306251106785989884200597939146),
    (30375,9,478905267567985657281273661385784970733337578264425424),
    (10125,7,130668434089942489750681041019713723631817),
    (675,5,3094850319574663766565765378),
    (675,6,3894227595661951528278414108488897),
    (225,5,4951760821224345168513855937),
    (15,3,140737493420992)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack79 : {s : List Stage // accept 13919 14257 s} :=
  ⟨pack79, by decide +kernel⟩

theorem wide79 : Wide 13919 14257 :=
  accept_ok checkedPack79.val checkedPack79.property

def pack80 : List Stage := [
    (1366875,9,2777648670210802476862529499579383270857459906426809563),
    (1366875,10,6026020347838889603998646781524844589599409961376100740098637),
    (1366875,11,35384943659609931866136080537413083980535884213921594340293464673171),
    (1366875,12,98943481122502335416862386956974969230949849700791714261341550942238914841),
    (455625,10,13257240110289890461828717489348957053381268437821756841748754),
    (455625,11,10109987633140265144559702953680405017349215330800768622408873404625),
    (151875,10,12855505503444148752856645504328992407131869821940109459438282),
    (30375,9,478905267567985657281289388179415822321227080565377680),
    (10125,7,130668434089942489750681513897779018949129),
    (675,5,3094850319574663891656711234),
    (675,6,3894227595661952147523461119331137),
    (225,5,4951760821224345319374607105),
    (15,3,140737493443456)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack80 : {s : List Stage // accept 14257 14592 s} :=
  ⟨pack80, by decide +kernel⟩

theorem wide80 : Wide 14257 14592 :=
  accept_ok checkedPack80.val checkedPack80.property

def pack81 : List Stage := [
    (1366875,12,204954296584233351497257995743706558120217594642475512048469316599347560033),
    (1366875,12,247358614343935055163710657561863190982760740790617989573274600948651400538),
    (1366875,13,622498512031036266421629124747827519725226263884514309564340900519860975143108108),
    (1366875,14,1740632127789223527624894377628607449228310560750281996325951361363085256252311758320402),
    (1366875,13,207499657137105077912893846686096460850050094674470938130551806647009714946062744),
    (455625,11,10109987633140265144559702953697352678395531202206489059181330304977),
    (151875,11,53919898155117806890701639665410627051246972172708196939699829227011),
    (30375,10,2008674279381472514277569119792448939740910376632521335910537),
    (10125,8,548063135777182144531243364272607068214799507522),
    (3375,8,548063206555905377564722856336864403622611263048),
    (675,6,3894227595661952421117182773949057),
    (225,5,4951760821224345385946611393),
    (45,4,147574093764182788928)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack81 : {s : List Stage // accept 14592 14744 s} :=
  ⟨pack81, by decide +kernel⟩

theorem wide81 : Wide 14592 14744 :=
  accept_ok checkedPack81.val checkedPack81.property

def pack82 : List Stage := [
    (1366875,12,204954296584233352447405421075799076156203876760241486981527036285921677345),
    (1366875,14,4351578763227453677060489626648563449535194361664893844864853629178082156329979154947475),
    (1366875,14,2610947999005823536397307372680864804338441294537373166161852265719158954182202633377881),
    (1366875,15,7300740296114851398811204987669292500906040748607534493393109055988856890582376634354915763659),
    (1366875,15,3650372572508484803589834811546946641424876569043278965259806174066914463725140538964455613137),
    (455625,12,42404361569630746656887340337537723804951451767187659447414313395891886026),
    (151875,12,226156444511603237912897450055231920139216884040065765984030491515588336464),
    (30375,10,2008674279381472514277581747461181882526381082493030937543305),
    (10125,8,548063135777182144531243779840949884556072071746),
    (3375,9,2298743699510260148741243418542579458501514198833322881),
    (675,6,3894227595661952547217993009857729),
    (225,6,20769190219504556878010027344810496),
    (45,4,147574093912359165376)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack82 : {s : List Stage // accept 14744 14815 s} :=
  ⟨pack82, by decide +kernel⟩

theorem wide82 : Wide 14744 14815 :=
  accept_ok checkedPack82.val checkedPack82.property

def pack83 : List Stage := [
    (1366875,14,3605594116112247853145197928135255683352354860133727347331279050699889330590490496497178),
    (1366875,15,18251844212919961867509552450627949959632414768490516419636788695372837470214110498418257196576),
    (1366875,14,2610947999005823536397309378140034438235148892498186711325712975056150219025825481516505),
    (1366875,15,7300740296114851398811204987672377822539496388242199500587719804394768138296786216896338752331),
    (1366875,15,3650372572508484803589869859477613937777658217977926304541949317719779554964676220309660921937),
    (455625,12,42404361569630746656887340337562812149364402617606232060945090099574367562),
    (151875,12,226156444511603237912897450055263280567884614649103721345766157712834324752),
    (30375,11,8424990564706827692524557956914616034000320036755626401207566627906),
    (10125,9,2298743402642778177535975237834030365307966134038721480),
    (3375,9,2298743699510260148741251737499992911443121983961590017),
    (675,6,3894227595661952642919500929176257),
    (225,6,20769190219504556975963335883120512),
    (45,4,147574094003895659456)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack83 : {s : List Stage // accept 14815 14869 s} :=
  ⟨pack83, by decide +kernel⟩

theorem wide83 : Wide 14815 14869 :=
  accept_ok checkedPack83.val checkedPack83.property

def pack84 : List Stage := [
    (1366875,14,3605594116112247864576217628998266228284491033480493217955408902974647792145631145788058),
    (1366875,15,18251844212919961867509579734095648332032105275154157711181387669866262738110821413995789845152),
    (1366875,14,2610947999005823536397311229333121173350665210724571576187389375054936848536079147364953),
    (1366875,15,7300740296114851398811204987675206034042960706981023325362100443743715215826533035424609107979),
    (1366875,15,3650372572508484803589898868380227792344215979049439334492222316590553833543286691553866579153),
    (455625,12,42404361569630746656887340337585809798416530624650720216248021300280193482),
    (151875,13,948568879840795507191017426356712303397199925554234938472764515167739646432937161),
    (30375,11,8424990564706827692524594544082682742447236756679353816922608009410),
    (10125,9,2298743402642778177535976446063777882788310714114015304),
    (3375,9,2298743699510260148741258194595554222601786732682573249),
    (675,6,3894227595661952730739708158418881),
    (225,6,20769190219504557064909444092947520),
    (45,4,147574094079057590464)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack84 : {s : List Stage // accept 14869 14919 s} :=
  ⟨pack84, by decide +kernel⟩

theorem wide84 : Wide 14869 14919 :=
  accept_ok checkedPack84.val checkedPack84.property

def pack85 : List Stage := [
    (1366875,14,3605594116112247870399567291809388898058158056351892619448940644733100925437062497077530),
    (1366875,17,321089839047385484847189146913560365068313219445128423881090939105533990363031526811480377346756501404815641),
    (1366875,16,45932282950806129059321944426832243281073395203752296385443670495065215788497251079860240493317098578),
    (1366875,16,30621524226955705681439432324632106398620963584213321216394803951709190772845456119658848415812324760),
    (1366875,16,15310772282362627845636386436225827359291542922579318834546783094083573147559716494687369307093897354),
    (455625,14,745985417827628169983559515776635014795451232081799461180578102675800369794509093900624),
    (151875,13,948568879840795507191017426356775147979103978531936366242391422050827897863572297),
    (30375,11,8424990564706827692524613011891454113720372090038346804045206685506),
    (10125,10,9641628648678215081151858810087673610068649497034127871742273),
    (3375,9,2298743699510260148741261244879976304637209726078057537),
    (675,7,16333574381395311175247172853579301949184),
    (225,6,20769190219504557112197247964967616),
    (45,4,147574094115296378752)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack85 : {s : List Stage // accept 14919 14945 s} :=
  ⟨pack85, by decide +kernel⟩

theorem wide85 : Wide 14919 14945 :=
  accept_ok checkedPack85.val checkedPack85.property

def pack86 : List Stage := [
    (1366875,16,63430282491298329722843133231183119108682795942306372878322761980699856831382763698347007455609656787),
    (1366875,17,321089839047385484847189253153272645670066714749687651632199148412828466252299966261716342132810623547773977),
    (1366875,17,192653958109697950338030301048587358046984480474700946624019124593255998078131780431818382934586940950746891),
    (1366875,18,538699551164196608173603864736203549054030012906053411005937696275426729915117114913895465657274184086048725702225),
    (1366875,16,15310772282362627845636413122683893772471255197401112167924566759857928593403332533781795362931905418),
    (455625,15,3128889621936092143874723611260414725334030319651101251599720315164444387447498014306979452937),
    (151875,14,3978586246991767958993313155438050029934539533770886988660691500757061045105607834507010),
    (30375,12,35336971625512106218066790991777321159035563327351896410351467449329555208),
    (10125,10,9641628648678215081151860056239196957057471047322931779507265),
    (3375,9,2298743699510260148741262591758814605009311432927248193),
    (675,7,16333574381395311264972150664804571189760),
    (225,6,20769190219504557132463450046232000),
    (45,4,147574094131670942400)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack86 : {s : List Stage // accept 14945 14957 s} :=
  ⟨pack86, by decide +kernel⟩

theorem wide86 : Wide 14945 14957 :=
  accept_ok checkedPack86.val checkedPack86.property

def pack87 : List Stage := [
    (1366875,17,266045887574382549653283097228698517298076029823684860571321173166407881504390467065009654765892504430484236),
    (1366875,19,5648672185493194554260609514765803238745364980715162671029566320441466536020816096188776028281084636899730083048521112082),
    (1366875,18,808049267115338551894601907466685484900518471414505225489833861418865824086995194867137088847923102419352600615512),
    (1366875,19,2259469682246194490448979384278620933865556051530376534469032075104674380042595317541650304698341762265799717949837056778),
    (1366875,17,64218033427002699423464245123115658247997502379966936916991434053395617935747543877642537294134974507555459),
    (455625,15,3128889621936092143874723611260620413452735336483090980895785420931667254135729129076103747977),
    (151875,14,3978586246991767958993313155438111329766404683225682230595857211231688959453599357638786),
    (30375,12,35336971625512106218066809991302439401936034793105345973606409011697981576),
    (10125,10,9641628648678215081151860637776583762270899610981928277022145),
    (3375,10,9641629893830682182906075478274032439393918567857565943634560),
    (675,7,16333574381395311307473455766032429781888),
    (225,6,20769190219504557143722450993706816),
    (45,4,147574094139455571008)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack87 : {s : List Stage // accept 14957 14963 s} :=
  ⟨pack87, by decide +kernel⟩

theorem wide87 : Wide 14957 14963 :=
  accept_ok checkedPack87.val checkedPack87.property

def pack88 : List Stage := [
    (1366875,18,1115877330436783025741212740199342710013157611687144553724590704263159317312667656821246205459094780634053835922457),
    (1366875,20,23692248342302847891713493489997050492282897307537315310224752460116959168327099587117611836341019906027627047522087672891743371),
    (1366875,20,14215353040147035506095366972979723605695804493700728332237651504219989782807030134676789504012308421408589586714360373499042961),
    (1366875,19,2259469682246194490448979384278668676905737080355283263163189408969400136227276842278531286865814142545444576780509682634),
    (1366875,18,269349954475011130202633888577269453646226010853620717627501070055912345086608928934870743225794255448405881822224),
    (455625,16,13123514256845039023422328741605296601875980096211615358307817902845318660011462487800716808147606658),
    (151875,15,16687400210102560317477489341106820657952610880732615418558636295983169717984085682211718601864),
    (30375,13,148214001436771929158862530193661536585499852175110230345465226055831479286406145),
    (10125,10,9641628648678215081151860970083642129640643004496067611760257),
    (3375,10,9641629893830682182906076807502107452486472838828529229404992),
    (675,7,16333574381395311331085291558081181684800),
    (225,6,20769190219504557149351951333226496),
    (45,4,147574094143482103040)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack88 : {s : List Stage // accept 14963 14966 s} :=
  ⟨pack88, by decide +kernel⟩

theorem wide88 : Wide 14963 14966 :=
  accept_ok checkedPack88.val checkedPack88.property

def pack89 : List Stage := [
    (1366875,20,19630721599790155740336628693849215475852433856194972378787603582677610700672773360760366118562543924935271537214959369533168978),
    (1366875,21,99372491991114204123605475534747097303401807201363495321625326283406337769332829625529455711475539188341272314408162519655442847538520),
    (1366875,20,14215353040147035506095367112963836741411397355660640340845367770195318837034367481129240219842506316265432871325064842007452881),
    (1366875,20,9476902726123942536068116027397623895831227532984812071172852990140825479481959420790465028795766887377170404143840901020425539),
    (1366875,19,1129735591454357083453428296269182759831074804970896918438875543503570333451799480774792559781475528758252655741942799625),
    (455625,16,13123514256845039023422328741605404441688359719738903659205934021841970041647003171812289781477317826),
    (151875,15,16687400210102560317477489341106846368973578990365453186599110252816227568505807330770607316168),
    (30375,13,148214001436771929158862542453628786516233830074526665447793216159975008742841409),
    (10125,11,40439921607665632227735575422715010399480534262660519047457883987264),
    (3375,10,9641629893830682182906077305962625678875276111449345041013632),
    (675,7,16333574381395311340530025649720647390336),
    (225,6,20769190219504557150477851776940096),
    (45,4,147574094144824280384)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack89 : {s : List Stage // accept 14966 14967 s} :=
  ⟨pack89, by decide +kernel⟩

theorem wide89 : Wide 14966 14967 :=
  accept_ok checkedPack89.val checkedPack89.property

def pack90 : List Stage := [
    (1366875,20,19630721599790155741510900265204258236828093912169658014396769606458152600161188840027072403758997564415975368531277754317839762),
    (1366875,21,99372491991114204123605477883289820061314796009000689850836940052646253401191087301994489495315975848834225753488902321524980321263000),
    (1366875,20,14215353040147035506095367392931962888442317113240657462766692519521700801169137474629841992481655734014287203448998875276156177),
    (1366875,20,9476902726123942536068116027397690645442014406887138130527287989483660089985306672904717166965102053419412438118882918129376643),
    (1366875,19,1129735591454357083453428463143169941154072130124344965743819720451524130243247157132101861315384525818139003431823514953),
    (455625,16,13123514256845039023422328741605512281500739337136209796640494707405233314681307121348906266072620290),
    (151875,15,16687400210102560317477489341106897790997125263140737707930531198346009370257237567182058986760),
    (30375,13,148214001436771929158862554713596036447316257117670141536707701862128668847807617),
    (10125,11,40439921607665632227735575771164237203291064451749107238698006519168),
    (3375,10,9641629893830682182906077721346394168706837327582219585100736),
    (675,7,16333574381395311345252393258490467882176),
    (225,6,20769190219504557152729651859060864),
    (45,4,147574094146166457728)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack90 : {s : List Stage // accept 14967 14968 s} :=
  ⟨pack90, by decide +kernel⟩

theorem wide90 : Wide 14967 14968 :=
  accept_ok checkedPack90.val checkedPack90.property

def pack91 : List Stage := [
    (1366875,8,685079017722819048614460936266634313871066372188),
    (1366875,8,822094828889679964357756031809186166066266172962),
    (1366875,8,502391378390642824980094226764565263940569368667),
    (1366875,11,25274961249022046021614345982626833490578488413083733789697408474586),
    (1366875,12,148415210731276575665869097887535475637388043229903864067405734495723967712),
    (1366875,10,2812143493073412651412034123126734775066503533315027532151449),
    (455625,11,55604895223549328723610037080078839854434900265737640890399432882571),
    (455625,11,10109987633140265144559702954821298279824711624027049386022577864209),
    (151875,9,3064991652630882021713365492092038957714373452677944010),
    (10125,7,59889727731867558719851789841825641718864),
    (10125,8,548063135777182144531331729220114467760047379906),
    (675,6,12980743074793305174845650941758600),
    (675,6,3894227595661950062364005170342337),
    (45,3,35184407939009),
    (15,3,140737495309312)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack91 : {s : List Stage // accept 44904 46321 s} :=
  ⟨pack91, by decide +kernel⟩

theorem wide91 : Wide 44904 46321 :=
  accept_ok checkedPack91.val checkedPack91.property

def pack92 : List Stage := [
    (1366875,8,685079017722819091060956030166721252075175210012),
    (1366875,8,822094828889680043922646000331439716905484306146),
    (1366875,8,502391378390642824980102958422120756842074926171),
    (1366875,11,25274961249022046021615204561496339651565091799887411367766051844442),
    (1366875,12,148415210731276575665874520060309011515648775927960842841133340226908661472),
    (1366875,10,2812143493073412651412034123160030418428926767283908666709785),
    (455625,11,55604895223549328723610037080693940149554021716383595907488743754827),
    (455625,11,10109987633140265144559702955020017914018918874440224953150338814609),
    (151875,10,12855505503444148752856645504209912567653450523945627244293770),
    (10125,7,59889727731867558719853771426040447253904),
    (10125,8,548063135777182144531340933114283344731109664706),
    (675,6,12980743074793308017743318641090184),
    (675,6,3894227595661956845911348429472385),
    (225,5,4951760821224345895170255617),
    (15,3,140737495399296)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack92 : {s : List Stage // accept 46321 47632 s} :=
  ⟨pack92, by decide +kernel⟩

theorem wide92 : Wide 46321 47632 :=
  accept_ok checkedPack92.val checkedPack92.property

def pack93 : List Stage := [
    (1366875,8,685079017722819116889341415785854023594834510300),
    (1366875,10,9239897202604825557312021297125339075308296512910002177862286),
    (1366875,11,37069940728041453699053352676796364861898220417069526073553877622497),
    (1366875,11,25274961249022046021615717827194212450473108042688514441303961749338),
    (1366875,12,148415210731276575665877501524499382590169503023830089922393193905801526176),
    (1366875,12,49471751513741352406742363258459199944357703225012565441571370027879125714),
    (455625,12,233223834455713843662752472968729098776243282036797447952438329633993029144),
    (455625,11,10109987633140265144559702955139399232585934013475707026422073501969),
    (151875,10,12855505503444148752856645504344224116252333381773364736870730),
    (10125,8,251195724584683029008922700287792153442764344457),
    (10125,8,548063135777182144531346585788142157143171005570),
    (675,6,12980743074793309711097030861779848),
    (675,6,3894227595661959911737048165063617),
    (225,5,4951760821224346742084186113),
    (15,3,140737495455808)]

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 4096 in
def checkedPack93 : {s : List Stage // accept 47632 48459 s} :=
  ⟨pack93, by decide +kernel⟩

theorem wide93 : Wide 47632 48459 :=
  accept_ok checkedPack93.val checkedPack93.property

end JointRoots

/-! ## Scaling the connected windows by powers of three -/

namespace JointRoots
open OMA.S_oeis_a373634
theorem principal : Band 16153 48459 :=
  (glue (glue (glue (glue (glue (glue (window wide0)
      (window wide1))
      (glue (window wide2)
      (glue (window wide3)
      (window wide4))))
      (glue (glue (window wide5)
      (glue (window wide6)
      (window wide7)))
      (glue (window wide8)
      (glue (window wide9)
      (window wide10)))))
      (glue (glue (glue (window wide11)
      (glue (window wide12)
      (window wide13)))
      (glue (window wide14)
      (glue (window wide15)
      (window wide16))))
      (glue (glue (window wide17)
      (glue (window wide18)
      (window wide19)))
      (glue (window wide20)
      (glue (window wide21)
      (window wide22))))))
      (glue (glue (glue (glue (window wide23)
      (glue (window wide24)
      (window wide25)))
      (glue (window wide26)
      (glue (window wide27)
      (window wide28))))
      (glue (glue (window wide29)
      (glue (window wide30)
      (window wide31)))
      (glue (window wide32)
      (glue (window wide33)
      (window wide34)))))
      (glue (glue (glue (window wide35)
      (glue (window wide36)
      (window wide37)))
      (glue (window wide38)
      (glue (window wide39)
      (window wide40))))
      (glue (glue (window wide41)
      (glue (window wide42)
      (window wide43)))
      (glue (window wide44)
      (glue (window wide45)
      (window wide46)))))))
      (glue (glue (glue (glue (glue (window wide47)
      (window wide48))
      (glue (window wide49)
      (glue (window wide50)
      (window wide51))))
      (glue (glue (window wide52)
      (glue (window wide53)
      (window wide54)))
      (glue (window wide55)
      (glue (window wide56)
      (window wide57)))))
      (glue (glue (glue (window wide58)
      (glue (window wide59)
      (triple (window wide60))))
      (glue (triple (window wide61))
      (glue (triple (window wide62))
      (triple (window wide63)))))
      (glue (glue (triple (window wide64))
      (glue (triple (window wide65))
      (triple (window wide66))))
      (glue (triple (window wide67))
      (glue (triple (window wide68))
      (triple (window wide69)))))))
      (glue (glue (glue (glue (triple (window wide70))
      (glue (triple (window wide71))
      (triple (window wide72))))
      (glue (triple (window wide73))
      (glue (triple (window wide74))
      (triple (window wide75)))))
      (glue (glue (triple (window wide76))
      (glue (triple (window wide77))
      (triple (window wide78))))
      (glue (triple (window wide79))
      (glue (triple (window wide80))
      (triple (window wide81))))))
      (glue (glue (glue (triple (window wide82))
      (glue (triple (window wide83))
      (triple (window wide84))))
      (glue (triple (window wide85))
      (glue (triple (window wide86))
      (triple (window wide87)))))
      (glue (glue (triple (window wide88))
      (glue (triple (window wide89))
      (triple (window wide90))))
      (glue (window wide91)
      (glue (window wide92)
      (window wide93))))))))

theorem remainder (n : ℕ) (h : 1956790573 ≤ n) : IsRepresentable n :=
  onward (l:=16153) (by decide) principal n h

end JointRoots

/-! ## Practical divisors from short lists of prime powers

A word encodes up to six prime powers, one per 16 bits. Each group
contains a prime in the upper 11 bits and an exponent in the lower 5.
An invalid step resets to the valid pair (1,1). -/

namespace JointRoots
open OMA.S_oeis_a373634 ArithmeticFunction

def chain : ℕ → ℕ → ℕ × ℕ
  | 0,_ => (1,1)
  | a+1,w =>
    let r := chain a (Nat.shiftRight w 16)
    let p := Nat.mod (Nat.shiftRight w 5) 2048
    let e := Nat.mod w 32
    if p.Prime ∧ r.1.Coprime p ∧ p ≤ r.2 + 1 then
      (r.1 * p^e, r.2 * ((p^(e+1)-1)/(p-1)))
    else (1,1)

lemma chain_good (a w : ℕ) : Good (chain a w).1 (chain a w).2 := by
  induction a generalizing w with
  | zero => exact good_one
  | succ a ih =>
    rw [chain]
    split
    next h => exact grow (ih _) h.1 h.2.1 _ (Or.inl h.2.2)
    exact good_one

end JointRoots

/-! ## Residues of initial segments of the polygonal sequence -/

namespace JointRoots
open OMA.S_oeis_a373634

def point (d k : ℕ) :=
  Nat.shiftLeft 1 (Nat.mod (Nat.div (Nat.mul k (Nat.sub (Nat.mul 15 k) 13)) 2) d)

def cells (d : ℕ) : ℕ → ℕ → ℕ
  | 0,k => point d k
  | u+1,k => Nat.lor (cells d u (Nat.mul 2 k)) (cells d u (Nat.add (Nat.mul 2 k) 1))

def table (d : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,k,_ => point d k
  | u+1,k,n =>
    let m := Nat.shiftLeft 1 u
    if Nat.ble m n then Nat.lor (cells d u (Nat.mul 2 k))
      (table d u (Nat.add (Nat.mul 2 k) 1) (Nat.sub n m))
    else table d u (Nat.mul 2 k) n

def Origin (d t i : ℕ) : Prop := ∃ k ≤ t, polygonal k ≡ i [MOD d]

lemma single_ok {x i : ℕ} (h : (Nat.shiftLeft 1 x).testBit i) : i = x := by
  change (1 <<< x : ℕ).testBit i = true at h
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow] at h
  simpa [eq_comm] using h

lemma point_ok {d k t : ℕ} (hk : k ≤ t) : marks (Origin d t) (point d k) := by
  intro i h
  have hi : i = polygonal k % d := single_ok h
  exact ⟨k,hk,hi.symm ▸ (Nat.mod_modEq _ _).symm⟩

lemma cells_ok (d t u k : ℕ) (h : 2^u*(k+1) ≤ t+1) :
    marks (Origin d t) (cells d u k) := by
  induction u generalizing k with
  | zero =>
    rw [pow_zero,one_mul] at h
    exact point_ok (by omega)
  | succ u ih =>
    rw [cells]
    apply union
    · apply ih
      change 2^u*(2*k+1) ≤ t+1
      rw [pow_succ] at h
      linarith only [h,Nat.zero_le (2^u)]
    · apply ih
      change 2^u*(2*k+1+1) ≤ t+1
      rw [pow_succ] at h
      linarith only [h]

lemma table_ok (d t u k n : ℕ) (h : 2^u*k+n ≤ t) :
    marks (Origin d t) (table d u k n) := by
  induction u generalizing k n with
  | zero =>
    rw [pow_zero,one_mul] at h
    exact point_ok (by omega)
  | succ u ih =>
    rw [table,pow_succ] at *
    change marks _ (if Nat.ble (1 <<< u) n then _ else _)
    rw [Nat.shiftLeft_eq,one_mul]
    split
    next hv =>
      have hv' : 2^u ≤ n := Nat.ble_eq.mp hv
      apply union
      · apply cells_ok
        change 2^u*(2*k+1) ≤ t+1
        linarith only [h,hv']
      · apply ih
        change 2^u*(2*k+1)+(n-(1 <<< u)) ≤ t
        rw [Nat.shiftLeft_eq,one_mul]
        linarith only [h,Nat.sub_add_cancel hv']
    apply ih
    change 2^u*(2*k)+n ≤ t
    linarith only [h]

end JointRoots

/-! ## Packing certified tables in one natural number -/

namespace JointRoots

def put (d x y : ℕ) :=
  Nat.lor (Nat.land (ones d) x) (Nat.shiftLeft y d)

lemma pop (d x y : ℕ) : Nat.shiftRight (put d x y) d = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (((ones d &&& x) ||| y <<< d) >>> d).testBit i = _
  have hn : (ones d).testBit (d+i) = false := by
    simpa [Bool.not_eq_true] using not_congr (all_ones d (d+i))
  rw [Nat.testBit_shiftRight,Nat.testBit_or,Nat.testBit_and,hn,Nat.testBit_shiftLeft]
  simp

lemma keep (d x y : ℕ) (P : ℕ → Prop) (hx : marks P x) :
    marks P (Nat.land (ones d) (put d x y)) := by
  intro i h
  change (ones d &&& ((ones d &&& x) ||| y <<< d)).testBit i = true at h
  rw [Nat.testBit_and,Bool.and_eq_true,all_ones,Nat.testBit_or,Nat.testBit_and,
    Nat.testBit_shiftLeft] at h
  have hd : ¬ d ≤ i := by omega
  apply hx
  simpa [hd,(all_ones _ _).mpr h.1] using h.2

def packet (t : ℕ) : List ℕ → ℕ
  | [] => 0
  | c::cs =>
    let d := (chain 6 c).1
    put d (table d 15 0 t) (packet t cs)

abbrev Group (t : ℕ) := (cs : List ℕ) × {v : ℕ // v = packet t cs}

end JointRoots

/-! ## From periodic residues to represented integers -/

namespace JointRoots
open OMA.S_oeis_a373634 ArithmeticFunction

def Fits (l n i : ℕ) : Prop := i < n → IsRepresentable (l+i)

def repeatLine (l n d s z : ℕ) : ℕ :=
  if Nat.ble (Nat.add l n) (Nat.add (Nat.mul d (Nat.add s 1)) 1) then
    Nat.shiftRight (widen d z 30 (Nat.add (Nat.div n d) 2)) (Nat.mod l d)
  else 0

lemma repeatLine_ok {l t d s z : ℕ} (n : ℕ)
    (hl : polygonal t < l) (hd : Good d s) (hz : marks (Origin d t) z) :
    marks (Fits l n) (repeatLine l n d s z) := by
  unfold repeatLine
  split
  next h =>
    have hsize : l+n ≤ d*(s+1)+1 := Nat.ble_eq.mp h
    intro i hi hlt
    change (widen d z 30 (n/d+2) >>> (l%d)).testBit i = true at hi
    rw [Nat.testBit_shiftRight] at hi
    have hp : ∀ x y, x ≡ y [MOD d] → Origin d t x → Origin d t y := by
      rintro x y he ⟨k,hk,hw⟩
      exact ⟨k,hk,hw.trans he⟩
    obtain ⟨k,hk,hw⟩ := widen_ok hz d hp _ _ _ hi
    have hpos := (increasing.monotone hk).trans_lt hl
    exact represent hd.1 (hpos.trans_le (Nat.le_add_right _ _))
      (hw.trans ((Nat.mod_modEq _ _).add_right _)) (by rw [hd.2]; omega)
  exact empty _

def wheel (l n : ℕ) : List ℕ → ℕ → ℕ
  | [],_ => 0
  | c::cs,v =>
    let r := chain 6 c
    Nat.lor (repeatLine l n r.1 r.2 (Nat.land (ones r.1) v))
      (wheel l n cs (Nat.shiftRight v r.1))

lemma wheel_ok {l t : ℕ} (n : ℕ) (hl : polygonal t < l) (cs : List ℕ) :
    marks (Fits l n) (wheel l n cs (packet t cs)) := by
  induction cs with
  | nil => exact empty _
  | cons c cs ih =>
    simp only [wheel,packet,pop]
    apply union _ ih
    exact repeatLine_ok n hl (chain_good _ _) (keep _ _ _ _
      (table_ok _ t 15 0 t (by simp)))

def sweep (l n : ℕ) {t : ℕ} : List (Group t) → ℕ
  | [] => 0
  | g::gs => Nat.lor (wheel l n g.1 g.2.val) (sweep l n gs)

lemma sweep_ok {l t : ℕ} (n : ℕ) (hl : polygonal t < l) (gs : List (Group t)) :
    marks (Fits l n) (sweep l n gs) := by
  induction gs with
  | nil => exact empty _
  | cons g gs ih =>
    rw [sweep,g.2.property]
    exact union (wheel_ok _ hl _) ih

end JointRoots

/-! ## Individual witnesses and coverage of half-open intervals -/

namespace JointRoots
open OMA.S_oeis_a373634

abbrev Extras := List (ℕ × ℕ)

def extra : Extras → ℕ
  | [] => 0
  | (k,c)::rest =>
    Nat.lor (Nat.shiftLeft 1 ((chain 6 c).1 + polygonal k)) (extra rest)

lemma extra_ok (e : Extras) : marks IsRepresentable (extra e) := by
  induction e with
  | nil => exact empty _
  | cons a rest ih =>
    obtain ⟨k,c⟩ := a
    rw [extra]
    apply union _ ih
    intro i hi
    exact ⟨_,k,(chain_good _ _).1,(single_ok hi).symm⟩

lemma align {z : ℕ} (l n : ℕ) (hz : marks IsRepresentable z) :
    marks (Fits l n) (Nat.shiftRight z l) := by
  intro i hi _
  change (z >>> l).testBit i = true at hi
  rw [Nat.testBit_shiftRight] at hi
  exact hz _ hi

def Cover (l h : ℕ) : Prop := ∀ n : ℕ, l ≤ n → n < h → IsRepresentable n

lemma connect {l m h : ℕ} (a : Cover l m) (b : Cover m h) : Cover l h := by
  intro n hl hh
  exact (lt_or_ge n m).elim (a n hl) (fun e => b n e hh)

def filled (l h : ℕ) {t : ℕ} (gs : List (Group t)) (e : Extras) : Bool :=
  let n := Nat.sub h l
  Nat.ble (Nat.add (polygonal t) 1) l &&
    full (ones n) (Nat.lor (sweep l n gs) (Nat.shiftRight (extra e) l))

lemma check {l h t : ℕ} (gs : List (Group t)) (e : Extras)
    (hit : filled l h gs e) : Cover l h := by
  intro n hl hh
  unfold filled at hit
  dsimp only at hit
  rw [Bool.and_eq_true,Nat.ble_eq] at hit
  have hs : polygonal t < l := hit.1
  have lt : n-l < h-l := by omega
  have hn := full_ok (union (sweep_ok (h-l) hs gs) (align _ _ (extra_ok e)))
    hit.2 _ lt lt
  rwa [Nat.add_sub_of_le hl] at hn

end JointRoots

/-! ## Tables for the 18 blocks below P(16153)

The value of each packet is computed by reduction and stored with
an equality proof. All later interval checks reuse the proved values. -/

namespace JointRoots

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g0_0 : Group 35 := by
  refine ⟨[279179296929,283474198753,4325538,4522081,4325475,4391329,4456673,287769165985,279179296993,283474198881,279179231394,4456546,283478393057,283474198945,4259940,287769166049,283474264225,4522145,4456801,4391074,279179297121,4456865,283478393185,4391011,18296290108571873,283474199073,4587617,4522209,292064133281,279179297185],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g0_1 : Group 35 := by
  refine ⟨[283474199137,71,283478393249,283474264289,279179362465,287769166177,4456993,4325602,72],?_,?_⟩
  swap
  conv => rhs; whnf

def pool0 : List (Group 35) := [g0_0,g0_1]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g1_0 : Group 50 := by
  refine ⟨[287769165985,279179296993,279179231394,4456546,4259940,283474198881,283478393057,4522145,283474198945,283474264225,287769166049,4456801,4391074,279179297121,4587617,4456865,283474199073,18296290108571873,4391011,283478393185,4522209,283474199137,292064133281,279179297185,283474264289,279179362465,283478393249,283474199265,4456993,287769166177],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g1_1 : Group 50 := by
  refine ⟨[4522082,283474198690,4325602,287773360353,4457057,4325476,287769166241,279179297313,18296290108572001,4587681,279179231458,292064133345,283478393377,283474199457,279179297377,4522337,287769231521,283482587489,283482587553,283478393441,4457185,279179362529,72,4653153],?_,?_⟩
  swap
  conv => rhs; whnf

def pool1 : List (Group 50) := [g1_0,g1_1]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g2_0 : Group 70 := by
  refine ⟨[283474264225,4587617,4391074,279179297121,287769166049,4391011,18296290108571873,4456865,283474199073,4522209,292064133281,283474199137,279179297185,283478393185,279179362465,283474264289,283478393249,283474198690,4325602,4522082,4456993,283474199265,4325476,287773360353,287769166177,4457057,4587681,279179297313,287769166241,72],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g2_1 : Group 70 := by
  refine ⟨[18296290108572001,283478393377,292064133345,279179231458,283474199457,279179297377,287769231521,4522337,283478393441,279179362529,18296290108572065,283474264417,4456610,4653153,283482587553,279179297505,4522401,18577765085282529,287769166369,279179296930,4456547,4391138,4587745,287769166433,4259941,287773360481,283474264481,4457377,296359100577,283478393569],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g2_2 : Group 70 := by
  refine ⟨[4325539,73,287773360545,283482587489,287769231585,283474329761,18296290108572193,4457185,283482587681,292064133473,279179297697,18296290112766305,4522529,283482587745,4457441],?_,?_⟩
  swap
  conv => rhs; whnf

def pool2 : List (Group 70) := [g2_0,g2_1,g2_2]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g3_0 : Group 100 := by
  refine ⟨[292064133281,279179362465,283474264289,4522082,283474198690,4456993,283478393249,4325476,287773360353,4587681,287769166177,279179297313,287769166241,279179231458,18296290108572001,292064133345,287769231521,283474199265,279179297377,283478393377,283474199457,4522337,4653153,279179362529,4457057,283478393441,4456610,18296290108572065,283474264417,18577765085282529],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g3_1 : Group 100 := by
  refine ⟨[279179296930,4522401,4456547,279179297505,287769166369,4391138,4587745,4259941,283482587553,4325539,283474264481,296359100577,4457377,287773360481,73,283478393569,287769166433,283474329761,287769231585,287773360545,18296290108572193,292064133473,279179297697,4522529,292068327649,4587618,283482587681,283482587745,18296290108572257,279179297761],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g3_2 : Group 100 := by
  refine ⟨[18296290112766305,283478393761,287769165986,283482587489,279179362657,283474264609,18296290112766369,18296294403539169,292064133537,4653217,283474198754,4391012,18577765085282657,283478393825,296359100641,279179297953,287769166561,287773360673,283474264673,287769166753,18296290108572385,283478458593,279179362721,4587873,292064198817,279179231395,4457185,283482587873,283474329825,4522593],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g3_3 : Group 100 := by
  refine ⟨[279179231586,4457441,283478394017,287773360737,4718689,287777554849,18296290112766497,287769166817,287777554785,4522721],?_,?_⟩
  swap
  conv => rhs; whnf

def pool3 : List (Group 100) := [g3_0,g3_1,g3_2,g3_3]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g4_0 : Group 141 := by
  refine ⟨[287769231521,4653153,292064133345,4456610,279179362529,279179296930,18296290108572065,4456547,4522401,279179297505,287769166369,4259941,283474264417,283478393441,4587745,18577765085282529,4391138,73,4325539,296359100577,287773360481,4457377,283474264481,283474329761,283478393569,18296290108572193,287769231585,279179297697,287769166433,292064133473],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g4_1 : Group 141 := by
  refine ⟨[287773360545,4522529,4587618,279179297761,18296290108572257,287769165986,292068327649,279179362657,18296290112766305,283482587681,4653217,283478393761,18296294403539169,283474264609,283482587745,283478393825,283474198754,4391012,287769166561,296359100641,18577765085282657,4457441,279179297953,287773360673,18296290112766369,283474264673,4587873,283478458593,18296290108572385,279179231395],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g4_2 : Group 141 := by
  refine ⟨[292064198817,287769166753,292064133537,279179362721,283482587873,4718689,283474329825,279179428001,18577765085282721,4522146,283478394145,283478394017,279179231586,287769231713,287769166817,292064133665,4587937,4456674,283474264801,287773360737,283478394209,18296290112766497,283474264226,4522083,18859240061993185,18296290112766561,4653281,292068327777,18296290108572577,287769167009],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g4_3 : Group 141 := by
  refine ⟨[283482588065,279179362849,4325477,279179296994,287769231777,18296290108572641,287777554785,300654067873,4522913,4391075,18296294403539297,18296290121154977,74,287769167137,287773360865,4522977,283478393058,283482588129,287777554977,18577765085282849,287769167201,279179362913,292064198881,287769297057,18296290108637409,18296290112766689,296359100769,4522593,283474264993,292064133729],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g4_4 : Group 141 := by
  refine ⟨[18577765089476961,4588065,292068327841,287777554849,4391266,279179231650,4522721,287777555041,283482588321],?_,?_⟩
  swap
  conv => rhs; whnf

def pool4 : List (Group 141) := [g4_0,g4_1,g4_2,g4_3,g4_4]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g5_0 : Group 199 := by
  refine ⟨[296359100577,283474329761,18296290108572193,283474264481,279179297697,4587618,287769231585,287769165986,18296290108572257,287773360545,279179297761,279179362657,292064133473,292068327649,4653217,287769166561,18296294403539169,4391012,296359100641,283478393761,283474264609,279179231395,283478393825,283474198754,279179297953,18577765085282657,292064198817,283478458593,4587873,18296290108572385],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g5_1 : Group 199 := by
  refine ⟨[287769166753,4718689,279179362721,283474264673,287773360673,279179428001,283482587745,283474329825,4522529,292064133537,4522146,283478394017,18577765085282721,283482587873,287769166817,283474264226,18296290112766369,283478394145,4587937,4522083,283474264801,287769231713,287773360737,279179231586,4456674,4653281,18859240061993185,283478394209,4325477,18296290108572577],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g5_2 : Group 199 := by
  refine ⟨[292064133665,287769167009,18296290112766561,279179362849,287777554785,300654067873,18296290108572641,292068327777,74,4522913,283482588065,18296290112766497,279179296994,4391075,18296294403539297,287773360865,287769231777,4522721,4522977,283478393058,18296290108637409,18577765085282849,279179362913,283482588129,292064198881,18296290121154977,4522593,287769167201,296359100769,287769297057],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g5_3 : Group 199 := by
  refine ⟨[283474264993,292064133729,283478458721,18296290112766689,287769167137,18577765089476961,296363294945,287777554977,279179428065,4653154,18296290108572833,283474265057,18577765085282913,279179231650,292068327841,18296294403539361,287773361057,283474329953,292064133282,287769167329,4523169,292064133857,296359100833,287777555041,4718753,18577769380249825,287769166050,18296290121155105,279179363041,18296290108572961],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g5_4 : Group 199 := by
  refine ⟨[287769231905,4456548,279179362466,283478458785,287773361121,287785943457,18296290108573025,283482588513,4523297,300654067937,18859240061993313,283474265249,292072522081,4259942,4653409,18577765085283041,283474330017,4523361,4325603,287777555169,292064134049,287773425889,18296290112766881,287769167713],?_,?_⟩
  swap
  conv => rhs; whnf

def pool5 : List (Group 199) := [g5_0,g5_1,g5_2,g5_3,g5_4]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g6_0 : Group 282 := by
  refine ⟨[279179231395,4718689,292064198817,279179428001,18296290108572385,296359100641,18577765085282657,4522146,283478458593,283474264673,287769166753,287769166817,283474329825,4522083,283474264226,4587937,287773360737,18577765085282721,287769231713,4653281,4325477,18859240061993185,18296290108572577,283474264801,300654067873,283478394145,279179362849,74,18296290108572641,4391075],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g6_1 : Group 282 := by
  refine ⟨[4522913,292068327777,283478394209,18296294403539297,292064133665,287769167009,279179296994,287769231777,18296290108637409,287773360865,4522977,292064133729,287769297057,292064198881,279179362913,296359100769,18577765085282849,287769167201,18296290112766497,283474264993,279179428065,283478458721,283478393058,4653154,279179231650,18296290121154977,18296290112766561,283482588129,292068327841,283482588065],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g6_2 : Group 282 := by
  refine ⟨[18296290108572833,296363294945,18577765085282913,283474265057,292064133282,18296290112766689,18296294403539361,18577765089476961,4456674,283474329953,292064133857,4718753,287769167329,4523169,287769167137,287777554977,18577769380249825,279179362466,296359100833,287773361057,4456548,279179363041,18296290108572961,287773361121,283478458785,287769231905,287777555041,18296290121155105,18296290108573025,4523297],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g6_3 : Group 282 := by
  refine ⟨[4259942,287777554849,283474265249,18859240061993313,4653409,4325603,283474198691,292064134049,283474330017,287769166050,18577765085283041,296359166113,4523361,287785943457,300654067937,18577765089477025,287773425889,4784225,287769231969,283482588513,18296290108573153,287769167713,18296290112766881,292072522081,4391330,18296290112766945,4588257,292068327969,18296290125349409,283474265377],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g6_4 : Group 282 := by
  refine ⟨[283474395297,287769167521],?_,?_⟩
  swap
  conv => rhs; whnf

def pool6 : List (Group 282) := [g6_0,g6_1,g6_2,g6_3,g6_4]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g7_0 : Group 399 := by
  refine ⟨[283474264226,300654067873,4325477,18859240061993185,18296294403539297,287769297057,18296290108637409,279179362913,4653154,287769231777,292064198881,279179428065,292064133282,296359100769,18577765085282849,287769167201,18296290108572833,292068327841,279179362466,18296294403539361,287769167137,287769167329,283478458721,292064133857,283474264993,4718753,296363294945,4523169,4456548,283474265057],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g7_1 : Group 399 := by
  refine ⟨[18577765085282913,283474329953,18296290108572961,279179363041,18577769380249825,4259942,287773361057,18296290108573025,287769231905,283474198691,4523297,296359100833,283478458785,296359166113,287773361121,4653409,18577765089476961,18859240061993313,4523361,292064134049,283474265249,283474330017,287773425889,287769167521,283474395297,18296290108573153,18577765085283041,287769167713,4325603,292068327969],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g7_2 : Group 399 := by
  refine ⟨[287769231969,287777555041,4588257,4391330,18296290121155105,18296294403539489,283474265377,4587682,4588129,300654067937,4523489,4784225,18296290112766881,287769297121,287769166050,18577765089477025,292064134113,279179363233,292072522081,287769167777,18296290112766945,283474265441,292068328033,18296290108571874,18296290108637537,18296290108573345,4653473,18296290125349409,4587619,18859240061993377],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g7_3 : Group 399 := by
  refine ⟨[292064199009,287773361313,287777555169,283478458913,283482588641,279179363297,4588065,18296294403539553,4718817,18296294407733601,19140715038703841,283474265569,287769231522,283474198882,279179428193,18577765089477153,283482588833,18577765085283233,287769232097,18296290125349473,18296290108573537,292064134305,18577765089477217,296363295073,287773361441,18296298698506465,18578039967383905,287773361505,283474330145,304949035169],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g7_4 : Group 399 := by
  refine ⟨[296359100961,18296290121155297,18296290121155169,287785943457,18577765085283297,4588449,4391013,283482588513,18296290108573601,283478458977,287785943585,292068328161,283474264290,4523873,4456611,287773361633,18577769380249953,18296290108637601,283474265761,18296294407733665,292064199073,296359101025,18296290112767137,4523937,292064134433],?_,?_⟩
  swap
  conv => rhs; whnf

def pool7 : List (Group 399) := [g7_0,g7_1,g7_2,g7_3,g7_4]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g8_0 : Group 564 := by
  refine ⟨[279179362466,4456548,4259942,296359166113,283474198691,18577769380249825,18859240061993313,18296290108573153,283474395297,4587682,287773425889,300654067937,18296294403539489,287769231969,283474330017,292064134049,18577765085283041,4784225,287769167777,292064134113,287769297121,279179363233,4587619,287769167713,18296290108637537,18296290108573345,283474265377,4653473,287773361313,287769231522],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g8_1 : Group 564 := by
  refine ⟨[18859240061993377,18296290108571874,292068328033,279179363297,4718817,292064199009,18296294403539553,283474265441,279179428193,19140715038703841,283474198882,18296298698506465,296359100961,304949035169,283478458913,18296290108573537,287769232097,287773361441,4391013,283474265569,292064134305,18577765085283233,4588449,4456611,18296290108573601,296363295073,296359101025,18296290108637601,283474330145,287773361505],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g8_2 : Group 564 := by
  refine ⟨[4523873,18296294407733601,283478458977,18577765085283297],?_,?_⟩
  swap
  conv => rhs; whnf

def pool8 : List (Group 564) := [g8_0,g8_1,g8_2]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g9_0 : Group 797 := by
  refine ⟨[287769231522,304949035169,4391013,4456611,18296298698506465,19140715038703841,279179296931,18296290108637601,292064264353,279179493537,18296290108573793,18296294403539681,279179428257,292064199073,4718690,18577765085283297,296359166177,18577769380249953,18577765085348065,300654068065,18296290108573921,296359100578,18859240061993505,4325540,283474330209,18296290108573985,279179363617,296359101153,296363295137,283474395361],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g9_1 : Group 797 := by
  refine ⟨[300658262241,283474198946,292064134433,287769232289,4784289,287773426017,287773361825,279179363681,283474265953,4588705,283474329762,4522084,4653665,283474266017,18577765085283489,287769232353,292064134497,279179297122,18577769380250017,283478459105,287773360354,18859240061993569,300654068129,287769297249,18296290108637729,279179231459,279179363809,4325478,18859244356960481,292068328353],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g9_2 : Group 797 := by
  refine ⟨[18296294403539873,283474330337,18577765085283617,4653601,283474266209,292064199201,4588833,287773362017,287773362081,304949035233,292068328417,300654133409,292064134817,283474266337,4718945,279179428385,287773426081,18577765085283681,292064134625,19140715038703969,4588897,283474266401,18859240066187617,18296294403539937,283478393186,287769165987,18296290108637793,292068393185,292064133346,292064135009],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g9_3 : Group 797 := by
  refine ⟨[296363295265,287769232545],?_,?_⟩
  swap
  conv => rhs; whnf

def pool9 : List (Group 797) := [g9_0,g9_1,g9_2,g9_3]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g10_0 : Group 1128 := by
  refine ⟨[4522084,283474329762,300654133409,4325478,287769165987,18859244356960481,4849761,18296294403539937,18296290108637793,18296298698506593,19140715038703969,4653218,287769362593,18296294403604705,292068393185,304949035233,287769232545,287769297313,292064199265,279179428449,18859240061993697,292064135009,292064135073,279179231396,292064264417,4653155,18577765085283809,279179493601,283474266593,296359101345],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g10_1 : Group 1128 := by
  refine ⟨[279179364193,4719009,287769232673,18577769380250145,287773362465,292064198818,292068328609,283474266721,279179364257,296363295329,18296294403540129,279179297186,4784353,300654068257,19140715038704033,296359166305,283478459361,287769166178,283474330529,287769232737,18296298698506657,18577765085348193,4589217,18296290108637921,19422190015414497,279179428002,283478524129,292064135265,18577765085284001,287773362657],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g10_2 : Group 1128 := by
  refine ⟨[283474266913,309244002465,283474330593,292064199393,296359101409,296359101601,18577769380250209,4456549,18577765085282530,283474395489,292068328737,287773426209],?_,?_⟩
  swap
  conv => rhs; whnf

def pool10 : List (Group 1128) := [g10_0,g10_1,g10_2]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g11_0 : Group 1595 := by
  refine ⟨[292064198818,279179428002,309244002465,4456549,4259943,4522147,19422190015414497,296359231649,18296294403540321,18577773675217121,283474264227,287769297441,296359166369,300654133473,4784226,18859240061993953,18577765085348257,18859244356960609,4719137,18296294403540449,292064135777,283474460833,287769233057,279179364833,18296290108638113,18859240062058721,300654067874,296359101729,283474330785,19140715038704161],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g11_1 : Group 1595 := by
  refine ⟨[287769297505,283474395553,18577765085284449,18296298698506785,18577769380250337,300658262433,287769231586,4391076,279179364961,292064135969,4589793,292064199585,304953229537,287769362657,18296290108638177,292068393313,4849825,279179428769,18577765085284577,283478459745,287769233249,4589857,4654241,292068329121,304949035361,4587620,18296294403604833,296359101793,18296294403540641,287769233313],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g11_2 : Group 1595 := by
  refine ⟨[18577765085284641,283474330913,279179365153,304949035425,18296290108702945,292064199649,18859240061994145,19140715038704225,292068327650,18859244356960673,18296294403539170,296359101921,287769297058,292064136225,287773426401,292064264545,283474199138,279179428833,283474330977,309244002529,18296298698506849,296363295649,283478459873],?_,?_⟩
  swap
  conv => rhs; whnf

def pool11 : List (Group 1595) := [g11_0,g11_1,g11_2]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g12_0 : Group 2255 := by
  refine ⟨[4587620,287769297058,18296290108702945,304949100705,4391014,4915297,18859244356960673,18296302993473761,19140719333671137,292064133283,279179362467,18296294403540897,18296290108638369,18577765085348385,309244002529,18296294403604897,19422190015414625,4718754,292064329889,296363360481,18577769380250529,18859240061994337,292064136737,279179365793,283474395681,279179429025,292064199841,296359166561,279179559073,18577765085285153],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g12_1 : Group 2255 := by
  refine ⟨[292064264609,18296294403541089,279179493793,18296298698506977,19140715038704353,18296290108638497,18577769380250593,279179365921,18577765085348449,18577773675217249,296359231713,4718691,4590625,18859240061994465,18577769380315361,283474331297,287769233889,287773426593,4784545,300654068705,18296294403541217,300654068641,18296290108638561,18577765085285409,304949035553,283478460257,292068329761,4590753,18859244356960801,296359166114],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g12_2 : Group 2255 := by
  refine ⟨[283474395745,283474198692,287769234017,296359102305,296363295905,18296294403541281,292064199969,300658262625,4849889,300654133601,279179429153,4590817,283474329826,18577765085285537,283478460321,19422190015414689,283474460897,296359102561,283474199266,287773426657,292064133474,283478524321,18577765085285601,287769297825,19703664992125153,292064200033,18859240062058849,283474331489,279179429217,18859240061994657],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g12_3 : Group 2255 := by
  refine ⟨[18577765085285729,292068329953,4653282,18296290108638689,287769234209,296359102369,279179297378,287773491425,18577765085285793,283474331553,296359166689,18577769380250785,296359102689,18296294403541473,18577773675217313,283478460513,279179362658,18859240061993186,18577765085348577,279179296995,283474264482,287769297889,292068393505,18859244356960865,292068330081,4591137,18577765085285921,296363296033,304953229665,4719521],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g12_4 : Group 2255 := by
  refine ⟨[287769362785,292064200161,19140715038704545,18296294403541601,283478460641,4654945,18859248651927777,279179429345,296363296097,287769234465,283474331745,296359102753,283474395873,283478460705,18859240061994849,18577769380250913,292064264737,300654133665,300658262753,292068330273],?_,?_⟩
  swap
  conv => rhs; whnf

def pool12 : List (Group 2255) := [g12_0,g12_1,g12_2,g12_3,g12_4]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g13_0 : Group 3190 := by
  refine ⟨[296359166114,283474198692,313538969761,4522085,4587683,283474395298,19703664992125153,18296294403605025,4325479,18577773675217313,18859244356960865,300654198945,287769362785,18296298698507169,19140715038704545,18296290108703073,18859248651927777,287769231523,18296290108638881,279179493921,18859240061994849,292064264737,18296294403541793,300654133665,296359102945,4849762,18577769380250913,18859240061994913,18296298698507233,19140715038704609],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g13_1 : Group 3190 := by
  refine ⟨[18859240062058913,18296294403605089,18296290108637410,304949100769,19140719333671265,18296302993473889,296359103073,300654069025,292064200353,18577769380250977,283474331873,18577765085286369,279179429537,304949035170,19140715038769377,287769234785,287769428129,18296298698572001,283474331937,18296294403542049,287769234849,18577765085286497,287769298081,19422190015414817,18296290108639073,287769362849,18859240061995105,292064264801,279179428066,304953229729],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g13_2 : Group 3190 := by
  refine ⟨[18859244356960993,279179493985,287773426977,287769234977],?_,?_⟩
  swap
  conv => rhs; whnf

def pool13 : List (Group 3190) := [g13_0,g13_1,g13_2]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g14_0 : Group 4511 := by
  refine ⟨[287769428129,279179296932,4653156,292064264354,279179493538,4980833,309244068001,18296302993473953,4456550,19140719333671329,4259944,19422194310381793,296359100579,18577769380315489,18577765085413601,4325541,313538969825,18296298698507553,19140715038704929,18859240062059041,18577773675217505,19703664992125281],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g14_1 : Group 4511 := by
  refine ⟨[283474461025,4784290,18577777970184417,18296294403543009,296359297185,18296298698507617,300658327777,18859244356961185,19140715038704993,287773491553,296359104033,279179430177,18577769380251489,18296294403543137,18296290108639713,292064200993,287769362977,300654133857,296359167137,18859240061995809,18296294403539298,296359231905],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g14_2 : Group 4511 := by
  refine ⟨[19422190015415009,287769236129,283474332833,18577769380251553,304949035937,287769236193,18577765085349025,304949036001,18859244356961249,18859240062059105,18296290108703265,18577769380315553,283474332897,18859248651927905,300654199009,18296294403543329,4656161,18296290108639841,18577765085282722,19140715038705121],?_,?_⟩
  swap
  conv => rhs; whnf

def pool14 : List (Group 4511) := [g14_0,g14_1,g14_2]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g15_0 : Group 6379 := by
  refine ⟨[300654133410,283474526369,287769165988,317833937057,4587621,4653219,287769362594,18296298698572129,19985139968835809,18296294403670241,18296302993474145,279179559265,304949166241,18859248651927969,19140719333671521],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g15_1 : Group 6379 := by
  refine ⟨[4391015,292064330081,18859240062059233,18296307288441057,19140723628638433,19422190015415201,18296294403544481,18296298698508129,19140715038705505,296359232033,18577769380252129,18296290108640609,304949100961,18296294403544673,300654070241],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g15_2 : Group 6379 := by
  refine ⟨[287769363169,18296290108640673,18296294403544737,18296298698508193,18296294403605665,18859244356961569,18577769380315681,19140715038705569,19422190015415265,309244068065,18296294403539362,19140715038769569,279179431137,18577769380252257,292064201953],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g15_3 : Group 6379 := by
  refine ⟨[18296298698572193,19422194310381921,18296290108703457,18296290108572386,283474396641,18296290108640801,296359167649,18577773675217825,18859240061997025,287769299169,18859244356961633,18577765085413729,19422190015480033,18296294403545057,292064202081],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g15_4 : Group 6379 := by
  refine ⟨[279179431265,313538969953,283478589665,296359105761,296359105953,18296294403545121,18577765085349537,287769299233,283474461217,304949036385,18859240061997153,292064202145,19703664992125473,279179431329],?_,?_⟩
  swap
  conv => rhs; whnf

def pool15 : List (Group 6379) := [g15_0,g15_1,g15_2,g15_3,g15_4]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g16_0 : Group 9022 := by
  refine ⟨[279179624609,292064395425,4718692,296359231650,283474264228,18577773675282657,313539035297,4522086,19422194310381985,283474526433,19703669287092449],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g16_1 : Group 9022 := by
  refine ⟨[300654067875,18296294403605985,18859244357026145,18296298698508769,18296290108703649,18859240062124257,18296298698572321,19422190015415585,19140715038769697,18577773675218081,18296298698508897],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g16_2 : Group 9022 := by
  refine ⟨[18859248651928161,18296290108641953,18577777970184609,19985139968835937,287769428321,19140715038706273,18577769380315873,18296290108642017,18296290108703713,317833937121,18577769380253217],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g16_3 : Group 9022 := by
  refine ⟨[304953295073,18296302993474465,19422190015415649,19140719333671841,18859252946895073,292068458849,18859240061998497,296359107745,287769300001,18296290108642209,296359107681],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g16_4 : Group 9022 := by
  refine ⟨[18296294403606177,300654134433,296359168289,18859244356962145,18577765085350113,309244003233,304949101153,296359107873,292064330273,18296298698509089,300654199201],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g16_5 : Group 9022 := by
  refine ⟨[19140715038706465,283474397281,283474461409,18859240061998689,19703664992125665,279179432609,18577765085350177,292064203425,18577773675218209,309244003297,18859244356962209],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g16_6 : Group 9022 := by
  refine ⟨[287769300129,18859240061998753,304949036961,18859240062059681,292064203489,19140719333671905,18859244357026209,19140715038769761,304949166305,18296294403604706,287769300193],?_,?_⟩
  swap
  conv => rhs; whnf

def pool16 : List (Group 9022) := [g16_0,g16_1,g16_2,g16_3,g16_4,g16_5,g16_6]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g17_0 : Group 12759 := by
  refine ⟨[300654264481,287769297059,4849763,18296290108768481,18859252946895073,304949100706,287769493665],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g17_1 : Group 12759 := by
  refine ⟨[18296307288441185,304949166305,18296302993539297,19140723628638561,18859244357026209,19140719333736673,18296298698509473],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g17_2 : Group 12759 := by
  refine ⟨[18296294403606433,18296290108703905,19422194310382113,309244068193,19985139968836001,18296294403670433,18296298698509537],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g17_3 : Group 12759 := by
  refine ⟨[20266614945546465,18859248651928289,18577765085413921,292064395489,19422190015480161,18296290108643297,18296298698509665],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g17_4 : Group 12759 := by
  refine ⟨[18577773675218401,296363426017,18296290108643361,19422190015415969,18577769380316065,18859244356962529,18859240062059873],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g17_5 : Group 12759 := by
  refine ⟨[18296298698509729,279179495329,18296290108643489,304949101281,19140715038707041,18296290108643553,18577777970184737],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g17_6 : Group 12759 := by
  refine ⟨[19140715038707105,287769363745,292064266145,18859244356962593,19140719333672097,313543164257,296359232481],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g17_7 : Group 12759 := by
  refine ⟨[19422194310382177,19140723628638625,18296290108572642,18577765085350689,296359297377,313538970209,19140715038769889],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g17_8 : Group 12759 := by
  refine ⟨[18577769380254369,18859240062000097,300654134753,304949037281,19140715038707233,18577769380254433,18577769380316129],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g17_9 : Group 12759 := by
  refine ⟨[19703664992125857,18577765085413985,18859240062000225,283474461601,287769300961,287769363809,18577773675282785],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g17_10 : Group 12759 := by
  refine ⟨[19422190015414498,292064204769,304949037345,18859240062000289,283474337825,300654072545,18859240062060001],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g17_11 : Group 12759 := by
  refine ⟨[292064204833,296359169057,18859240062000417,300654199329,18577769380254625,18577773675218593,19422190015416161],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g17_12 : Group 12759 := by
  refine ⟨[287773492129,292068395233,287769301089,18859244356962785,309244003489,283474338017,292064204961],?_,?_⟩
  swap
  conv => rhs; whnf

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def g17_13 : Group 12759 := by
  refine ⟨[283474397985,18859240062000609,292064205025,292064266337],?_,?_⟩
  swap
  conv => rhs; whnf

def pool17 : List (Group 12759) := [g17_0,g17_1,g17_2,g17_3,g17_4,g17_5,g17_6,g17_7,g17_8,g17_9,g17_10,g17_11,g17_12,g17_13]

end JointRoots

/-! ## Kernel verification of the bounded interval -/

namespace JointRoots
def extras0 : Extras := [
    (30,287777556129),
    (28,279179364577),
    (34,283474265249),
    (32,287773362017),
    (32,18296290121155745),
    (27,292068329313),
    (36,18296290108572257),
    (33,283474265953),
    (29,292064135777),
    (26,292064136609),
    (33,18577765085283489),
    (36,287769231713),
    (17,18577765085286753),
    (37,4653153),
    (36,4588065),
    (36,287785943457),
    (34,292064134625),
    (33,287773362465),
    (34,18577765085283681),
    (39,4325537),
    (38,4522593),
    (29,279179297314),
    (39,4653153),
    (38,283478393058),
    (35,287769232545),
    (39,73),
    (32,287769233505),
    (39,4718753),
    (37,18859244356960481),
    (39,283474198691),
    (11,292068332193),
    (39,296359100961),
    (36,287769297441),
    (40,283474265441),
    (40,4587682),
    (38,287769232673),
    (37,287769233057),
    (4,292068332961),
    (39,283478459297),
    (40,18577765085283681),
    (44,279179296929),
    (42,4259942),
    (38,309244002465),
    (22,18577765123032353),
    (42,304949035169),
    (20,292068332257),
    (43,4522210),
    (45,4587681),
    (45,287777554785),
    (44,283474265441),
    (40,18577769380250337),
    (44,18296294403539553),
    (47,4325473),
    (47,70),
    (45,287773361825),
    (48,71),
    (43,296359101601),
    (44,287773362465),
    (47,18859240061993313),
    (47,283474198882),
    (40,292064133283),
    (46,287769232353),
    (48,18296290108572577),
    (45,287769232673),
    (44,4653985),
    (47,279179428193),
    (48,18296290108572833),
    (46,4522084),
    (47,4588513),
    (44,18577765085284449),
    (48,283478458785),
    (50,279179231394),
    (46,296363295329)]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def checkedSlice0_0 : {e : Extras // filled 9315 18630 pool0 e} :=
  ⟨extras0, by decide +kernel⟩

lemma slice0_0 : Cover 9315 18630 :=
  check pool0 checkedSlice0_0.val checkedSlice0_0.property

def extras1 : Extras := [
    (29,292068332769),
    (43,4591137),
    (52,292072522145),
    (52,18859240061993377),
    (50,287769232865),
    (52,287777555937),
    (42,287769235809),
    (56,4522081),
    (57,279179363041),
    (52,18296294420316897),
    (55,287769165987),
    (28,283478465121),
    (56,283478459553),
    (58,287773362785),
    (60,292064199265),
    (58,292068329313),
    (62,292064264353),
    (58,287769297825),
    (61,300654068321),
    (64,287769167329),
    (59,287769234017),
    (55,296359167137),
    (67,4325538),
    (65,283474266593),
    (60,296363296225),
    (65,4653218),
    (68,300654067873),
    (58,292064264354),
    (60,287773427169),
    (69,283474264226),
    (70,4457377),
    (67,300654068321)]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def checkedSlice1_0 : {e : Extras // filled 18630 37260 pool1 e} :=
  ⟨extras1, by decide +kernel⟩

lemma slice1_0 : Cover 18630 37260 :=
  check pool1 checkedSlice1_0.val checkedSlice1_0.property

def extras2 : Extras := [
    (58,292068332641),
    (70,283474266209),
    (72,279179362721),
    (57,292064202273),
    (59,292080913441),
    (76,75),
    (80,4456547),
    (76,292068329761),
    (78,18296290108638561),
    (80,279179364833),
    (80,283474331297),
    (85,72),
    (81,283478460065),
    (79,296359166881),
    (76,287773427937),
    (80,1217512412629084209697),
    (80,18577765085349537),
    (89,296359102753),
    (84,283474396513),
    (95,283474266337),
    (93,18577765085285793),
    (86,300654134241)]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def checkedSlice2_0 : {e : Extras // filled 37260 74520 pool2 e} :=
  ⟨extras2, by decide +kernel⟩

lemma slice2_0 : Cover 37260 74520 :=
  check pool2 checkedSlice2_0.val checkedSlice2_0.property

def extras3 : Extras := [
    (113,18577765097867361),
    (115,4655905),
    (114,18577765110450657)]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def checkedSlice3_0 : {e : Extras // filled 74520 149040 pool3 e} :=
  ⟨extras3, by decide +kernel⟩

lemma slice3_0 : Cover 74520 149040 :=
  check pool3 checkedSlice3_0.val checkedSlice3_0.property

def extras4 : Extras := [
    (150,296359102945)]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def checkedSlice4_0 : {e : Extras // filled 149040 298080 pool4 e} :=
  ⟨extras4, by decide +kernel⟩

lemma slice4_0 : Cover 149040 298080 :=
  check pool4 checkedSlice4_0.val checkedSlice4_0.property

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def checkedSlice5_0 : {e : Extras // filled 298080 596160 pool5 e} :=
  ⟨[], by decide +kernel⟩

lemma slice5_0 : Cover 298080 596160 :=
  check pool5 checkedSlice5_0.val checkedSlice5_0.property

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def checkedSlice6_0 : {e : Extras // filled 596160 1192320 pool6 e} :=
  ⟨[], by decide +kernel⟩

lemma slice6_0 : Cover 596160 1192320 :=
  check pool6 checkedSlice6_0.val checkedSlice6_0.property

def extras7 : Extras := [
    (431,18577773675285537)]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def checkedSlice7_0 : {e : Extras // filled 1192320 2384640 pool7 e} :=
  ⟨extras7, by decide +kernel⟩

lemma slice7_0 : Cover 1192320 2384640 :=
  check pool7 checkedSlice7_0.val checkedSlice7_0.property

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def checkedSlice8_0 : {e : Extras // filled 2384640 4769280 pool8 e} :=
  ⟨[], by decide +kernel⟩

lemma slice8_0 : Cover 2384640 4769280 :=
  check pool8 checkedSlice8_0.val checkedSlice8_0.property

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def checkedSlice9_0 : {e : Extras // filled 4769280 9538560 pool9 e} :=
  ⟨[], by decide +kernel⟩

lemma slice9_0 : Cover 4769280 9538560 :=
  check pool9 checkedSlice9_0.val checkedSlice9_0.property

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part10_0_0 : {e : Extras // filled 9538560 17927168 pool10 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part10_0_1 : {e : Extras // filled 17927168 19077120 pool10 e} :=
  ⟨[], by decide +kernel⟩

lemma slice10_0 : Cover 9538560 19077120 :=
  connect (check pool10 part10_0_0.val part10_0_0.property)
    (check pool10 part10_0_1.val part10_0_1.property)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part11_0_0 : {e : Extras // filled 19077120 27465728 pool11 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part11_0_1 : {e : Extras // filled 27465728 35854336 pool11 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part11_0_2 : {e : Extras // filled 35854336 38154240 pool11 e} :=
  ⟨[], by decide +kernel⟩

lemma slice11_0 : Cover 19077120 38154240 :=
  connect (check pool11 part11_0_0.val part11_0_0.property)
    (connect (check pool11 part11_0_1.val part11_0_1.property)
      (check pool11 part11_0_2.val part11_0_2.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part12_0_0 : {e : Extras // filled 38154240 46542848 pool12 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part12_0_1 : {e : Extras // filled 46542848 54931456 pool12 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part12_0_2 : {e : Extras // filled 54931456 63320064 pool12 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part12_0_3 : {e : Extras // filled 63320064 71708672 pool12 e} :=
  ⟨[], by decide +kernel⟩

lemma slice12_0 : Cover 38154240 71708672 :=
  connect (connect (check pool12 part12_0_0.val part12_0_0.property)
      (check pool12 part12_0_1.val part12_0_1.property))
    (connect (check pool12 part12_0_2.val part12_0_2.property)
      (check pool12 part12_0_3.val part12_0_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def checkedSlice12_1 : {e : Extras // filled 71708672 76308480 pool12 e} :=
  ⟨[], by decide +kernel⟩

lemma slice12_1 : Cover 71708672 76308480 :=
  check pool12 checkedSlice12_1.val checkedSlice12_1.property

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part13_0_0 : {e : Extras // filled 76308480 84697088 pool13 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part13_0_1 : {e : Extras // filled 84697088 93085696 pool13 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part13_0_2 : {e : Extras // filled 93085696 101474304 pool13 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part13_0_3 : {e : Extras // filled 101474304 109862912 pool13 e} :=
  ⟨[], by decide +kernel⟩

lemma slice13_0 : Cover 76308480 109862912 :=
  connect (connect (check pool13 part13_0_0.val part13_0_0.property)
      (check pool13 part13_0_1.val part13_0_1.property))
    (connect (check pool13 part13_0_2.val part13_0_2.property)
      (check pool13 part13_0_3.val part13_0_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part13_1_0 : {e : Extras // filled 109862912 118251520 pool13 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part13_1_1 : {e : Extras // filled 118251520 126640128 pool13 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part13_1_2 : {e : Extras // filled 126640128 135028736 pool13 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part13_1_3 : {e : Extras // filled 135028736 143417344 pool13 e} :=
  ⟨[], by decide +kernel⟩

lemma slice13_1 : Cover 109862912 143417344 :=
  connect (connect (check pool13 part13_1_0.val part13_1_0.property)
      (check pool13 part13_1_1.val part13_1_1.property))
    (connect (check pool13 part13_1_2.val part13_1_2.property)
      (check pool13 part13_1_3.val part13_1_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part13_2_0 : {e : Extras // filled 143417344 151805952 pool13 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part13_2_1 : {e : Extras // filled 151805952 152616960 pool13 e} :=
  ⟨[], by decide +kernel⟩

lemma slice13_2 : Cover 143417344 152616960 :=
  connect (check pool13 part13_2_0.val part13_2_0.property)
    (check pool13 part13_2_1.val part13_2_1.property)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part14_0_0 : {e : Extras // filled 152616960 161005568 pool14 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part14_0_1 : {e : Extras // filled 161005568 169394176 pool14 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part14_0_2 : {e : Extras // filled 169394176 177782784 pool14 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part14_0_3 : {e : Extras // filled 177782784 186171392 pool14 e} :=
  ⟨[], by decide +kernel⟩

lemma slice14_0 : Cover 152616960 186171392 :=
  connect (connect (check pool14 part14_0_0.val part14_0_0.property)
      (check pool14 part14_0_1.val part14_0_1.property))
    (connect (check pool14 part14_0_2.val part14_0_2.property)
      (check pool14 part14_0_3.val part14_0_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part14_1_0 : {e : Extras // filled 186171392 194560000 pool14 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part14_1_1 : {e : Extras // filled 194560000 202948608 pool14 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part14_1_2 : {e : Extras // filled 202948608 211337216 pool14 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part14_1_3 : {e : Extras // filled 211337216 219725824 pool14 e} :=
  ⟨[], by decide +kernel⟩

lemma slice14_1 : Cover 186171392 219725824 :=
  connect (connect (check pool14 part14_1_0.val part14_1_0.property)
      (check pool14 part14_1_1.val part14_1_1.property))
    (connect (check pool14 part14_1_2.val part14_1_2.property)
      (check pool14 part14_1_3.val part14_1_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part14_2_0 : {e : Extras // filled 219725824 228114432 pool14 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part14_2_1 : {e : Extras // filled 228114432 236503040 pool14 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part14_2_2 : {e : Extras // filled 236503040 244891648 pool14 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part14_2_3 : {e : Extras // filled 244891648 253280256 pool14 e} :=
  ⟨[], by decide +kernel⟩

lemma slice14_2 : Cover 219725824 253280256 :=
  connect (connect (check pool14 part14_2_0.val part14_2_0.property)
      (check pool14 part14_2_1.val part14_2_1.property))
    (connect (check pool14 part14_2_2.val part14_2_2.property)
      (check pool14 part14_2_3.val part14_2_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part14_3_0 : {e : Extras // filled 253280256 261668864 pool14 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part14_3_1 : {e : Extras // filled 261668864 270057472 pool14 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part14_3_2 : {e : Extras // filled 270057472 278446080 pool14 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part14_3_3 : {e : Extras // filled 278446080 286834688 pool14 e} :=
  ⟨[], by decide +kernel⟩

lemma slice14_3 : Cover 253280256 286834688 :=
  connect (connect (check pool14 part14_3_0.val part14_3_0.property)
      (check pool14 part14_3_1.val part14_3_1.property))
    (connect (check pool14 part14_3_2.val part14_3_2.property)
      (check pool14 part14_3_3.val part14_3_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part14_4_0 : {e : Extras // filled 286834688 295223296 pool14 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part14_4_1 : {e : Extras // filled 295223296 303611904 pool14 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part14_4_2 : {e : Extras // filled 303611904 305233920 pool14 e} :=
  ⟨[], by decide +kernel⟩

lemma slice14_4 : Cover 286834688 305233920 :=
  connect (check pool14 part14_4_0.val part14_4_0.property)
    (connect (check pool14 part14_4_1.val part14_4_1.property)
      (check pool14 part14_4_2.val part14_4_2.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part15_0_0 : {e : Extras // filled 305233920 313622528 pool15 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part15_0_1 : {e : Extras // filled 313622528 322011136 pool15 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part15_0_2 : {e : Extras // filled 322011136 330399744 pool15 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part15_0_3 : {e : Extras // filled 330399744 338788352 pool15 e} :=
  ⟨[], by decide +kernel⟩

lemma slice15_0 : Cover 305233920 338788352 :=
  connect (connect (check pool15 part15_0_0.val part15_0_0.property)
      (check pool15 part15_0_1.val part15_0_1.property))
    (connect (check pool15 part15_0_2.val part15_0_2.property)
      (check pool15 part15_0_3.val part15_0_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part15_1_0 : {e : Extras // filled 338788352 347176960 pool15 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part15_1_1 : {e : Extras // filled 347176960 355565568 pool15 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part15_1_2 : {e : Extras // filled 355565568 363954176 pool15 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part15_1_3 : {e : Extras // filled 363954176 372342784 pool15 e} :=
  ⟨[], by decide +kernel⟩

lemma slice15_1 : Cover 338788352 372342784 :=
  connect (connect (check pool15 part15_1_0.val part15_1_0.property)
      (check pool15 part15_1_1.val part15_1_1.property))
    (connect (check pool15 part15_1_2.val part15_1_2.property)
      (check pool15 part15_1_3.val part15_1_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part15_2_0 : {e : Extras // filled 372342784 380731392 pool15 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part15_2_1 : {e : Extras // filled 380731392 389120000 pool15 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part15_2_2 : {e : Extras // filled 389120000 397508608 pool15 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part15_2_3 : {e : Extras // filled 397508608 405897216 pool15 e} :=
  ⟨[], by decide +kernel⟩

lemma slice15_2 : Cover 372342784 405897216 :=
  connect (connect (check pool15 part15_2_0.val part15_2_0.property)
      (check pool15 part15_2_1.val part15_2_1.property))
    (connect (check pool15 part15_2_2.val part15_2_2.property)
      (check pool15 part15_2_3.val part15_2_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part15_3_0 : {e : Extras // filled 405897216 414285824 pool15 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part15_3_1 : {e : Extras // filled 414285824 422674432 pool15 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part15_3_2 : {e : Extras // filled 422674432 431063040 pool15 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part15_3_3 : {e : Extras // filled 431063040 439451648 pool15 e} :=
  ⟨[], by decide +kernel⟩

lemma slice15_3 : Cover 405897216 439451648 :=
  connect (connect (check pool15 part15_3_0.val part15_3_0.property)
      (check pool15 part15_3_1.val part15_3_1.property))
    (connect (check pool15 part15_3_2.val part15_3_2.property)
      (check pool15 part15_3_3.val part15_3_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part15_4_0 : {e : Extras // filled 439451648 447840256 pool15 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part15_4_1 : {e : Extras // filled 447840256 456228864 pool15 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part15_4_2 : {e : Extras // filled 456228864 464617472 pool15 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part15_4_3 : {e : Extras // filled 464617472 473006080 pool15 e} :=
  ⟨[], by decide +kernel⟩

lemma slice15_4 : Cover 439451648 473006080 :=
  connect (connect (check pool15 part15_4_0.val part15_4_0.property)
      (check pool15 part15_4_1.val part15_4_1.property))
    (connect (check pool15 part15_4_2.val part15_4_2.property)
      (check pool15 part15_4_3.val part15_4_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part15_5_0 : {e : Extras // filled 473006080 481394688 pool15 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part15_5_1 : {e : Extras // filled 481394688 489783296 pool15 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part15_5_2 : {e : Extras // filled 489783296 498171904 pool15 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part15_5_3 : {e : Extras // filled 498171904 506560512 pool15 e} :=
  ⟨[], by decide +kernel⟩

lemma slice15_5 : Cover 473006080 506560512 :=
  connect (connect (check pool15 part15_5_0.val part15_5_0.property)
      (check pool15 part15_5_1.val part15_5_1.property))
    (connect (check pool15 part15_5_2.val part15_5_2.property)
      (check pool15 part15_5_3.val part15_5_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part15_6_0 : {e : Extras // filled 506560512 514949120 pool15 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part15_6_1 : {e : Extras // filled 514949120 523337728 pool15 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part15_6_2 : {e : Extras // filled 523337728 531726336 pool15 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part15_6_3 : {e : Extras // filled 531726336 540114944 pool15 e} :=
  ⟨[], by decide +kernel⟩

lemma slice15_6 : Cover 506560512 540114944 :=
  connect (connect (check pool15 part15_6_0.val part15_6_0.property)
      (check pool15 part15_6_1.val part15_6_1.property))
    (connect (check pool15 part15_6_2.val part15_6_2.property)
      (check pool15 part15_6_3.val part15_6_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part15_7_0 : {e : Extras // filled 540114944 548503552 pool15 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part15_7_1 : {e : Extras // filled 548503552 556892160 pool15 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part15_7_2 : {e : Extras // filled 556892160 565280768 pool15 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part15_7_3 : {e : Extras // filled 565280768 573669376 pool15 e} :=
  ⟨[], by decide +kernel⟩

lemma slice15_7 : Cover 540114944 573669376 :=
  connect (connect (check pool15 part15_7_0.val part15_7_0.property)
      (check pool15 part15_7_1.val part15_7_1.property))
    (connect (check pool15 part15_7_2.val part15_7_2.property)
      (check pool15 part15_7_3.val part15_7_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part15_8_0 : {e : Extras // filled 573669376 582057984 pool15 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part15_8_1 : {e : Extras // filled 582057984 590446592 pool15 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part15_8_2 : {e : Extras // filled 590446592 598835200 pool15 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part15_8_3 : {e : Extras // filled 598835200 607223808 pool15 e} :=
  ⟨[], by decide +kernel⟩

lemma slice15_8 : Cover 573669376 607223808 :=
  connect (connect (check pool15 part15_8_0.val part15_8_0.property)
      (check pool15 part15_8_1.val part15_8_1.property))
    (connect (check pool15 part15_8_2.val part15_8_2.property)
      (check pool15 part15_8_3.val part15_8_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def checkedSlice15_9 : {e : Extras // filled 607223808 610467840 pool15 e} :=
  ⟨[], by decide +kernel⟩

lemma slice15_9 : Cover 607223808 610467840 :=
  check pool15 checkedSlice15_9.val checkedSlice15_9.property

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_0_0 : {e : Extras // filled 610467840 618856448 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_0_1 : {e : Extras // filled 618856448 627245056 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_0_2 : {e : Extras // filled 627245056 635633664 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_0_3 : {e : Extras // filled 635633664 644022272 pool16 e} :=
  ⟨[], by decide +kernel⟩

lemma slice16_0 : Cover 610467840 644022272 :=
  connect (connect (check pool16 part16_0_0.val part16_0_0.property)
      (check pool16 part16_0_1.val part16_0_1.property))
    (connect (check pool16 part16_0_2.val part16_0_2.property)
      (check pool16 part16_0_3.val part16_0_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_1_0 : {e : Extras // filled 644022272 652410880 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_1_1 : {e : Extras // filled 652410880 660799488 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_1_2 : {e : Extras // filled 660799488 669188096 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_1_3 : {e : Extras // filled 669188096 677576704 pool16 e} :=
  ⟨[], by decide +kernel⟩

lemma slice16_1 : Cover 644022272 677576704 :=
  connect (connect (check pool16 part16_1_0.val part16_1_0.property)
      (check pool16 part16_1_1.val part16_1_1.property))
    (connect (check pool16 part16_1_2.val part16_1_2.property)
      (check pool16 part16_1_3.val part16_1_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_2_0 : {e : Extras // filled 677576704 685965312 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_2_1 : {e : Extras // filled 685965312 694353920 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_2_2 : {e : Extras // filled 694353920 702742528 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_2_3 : {e : Extras // filled 702742528 711131136 pool16 e} :=
  ⟨[], by decide +kernel⟩

lemma slice16_2 : Cover 677576704 711131136 :=
  connect (connect (check pool16 part16_2_0.val part16_2_0.property)
      (check pool16 part16_2_1.val part16_2_1.property))
    (connect (check pool16 part16_2_2.val part16_2_2.property)
      (check pool16 part16_2_3.val part16_2_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_3_0 : {e : Extras // filled 711131136 719519744 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_3_1 : {e : Extras // filled 719519744 727908352 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_3_2 : {e : Extras // filled 727908352 736296960 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_3_3 : {e : Extras // filled 736296960 744685568 pool16 e} :=
  ⟨[], by decide +kernel⟩

lemma slice16_3 : Cover 711131136 744685568 :=
  connect (connect (check pool16 part16_3_0.val part16_3_0.property)
      (check pool16 part16_3_1.val part16_3_1.property))
    (connect (check pool16 part16_3_2.val part16_3_2.property)
      (check pool16 part16_3_3.val part16_3_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_4_0 : {e : Extras // filled 744685568 753074176 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_4_1 : {e : Extras // filled 753074176 761462784 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_4_2 : {e : Extras // filled 761462784 769851392 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_4_3 : {e : Extras // filled 769851392 778240000 pool16 e} :=
  ⟨[], by decide +kernel⟩

lemma slice16_4 : Cover 744685568 778240000 :=
  connect (connect (check pool16 part16_4_0.val part16_4_0.property)
      (check pool16 part16_4_1.val part16_4_1.property))
    (connect (check pool16 part16_4_2.val part16_4_2.property)
      (check pool16 part16_4_3.val part16_4_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_5_0 : {e : Extras // filled 778240000 786628608 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_5_1 : {e : Extras // filled 786628608 795017216 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_5_2 : {e : Extras // filled 795017216 803405824 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_5_3 : {e : Extras // filled 803405824 811794432 pool16 e} :=
  ⟨[], by decide +kernel⟩

lemma slice16_5 : Cover 778240000 811794432 :=
  connect (connect (check pool16 part16_5_0.val part16_5_0.property)
      (check pool16 part16_5_1.val part16_5_1.property))
    (connect (check pool16 part16_5_2.val part16_5_2.property)
      (check pool16 part16_5_3.val part16_5_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_6_0 : {e : Extras // filled 811794432 820183040 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_6_1 : {e : Extras // filled 820183040 828571648 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_6_2 : {e : Extras // filled 828571648 836960256 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_6_3 : {e : Extras // filled 836960256 845348864 pool16 e} :=
  ⟨[], by decide +kernel⟩

lemma slice16_6 : Cover 811794432 845348864 :=
  connect (connect (check pool16 part16_6_0.val part16_6_0.property)
      (check pool16 part16_6_1.val part16_6_1.property))
    (connect (check pool16 part16_6_2.val part16_6_2.property)
      (check pool16 part16_6_3.val part16_6_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_7_0 : {e : Extras // filled 845348864 853737472 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_7_1 : {e : Extras // filled 853737472 862126080 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_7_2 : {e : Extras // filled 862126080 870514688 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_7_3 : {e : Extras // filled 870514688 878903296 pool16 e} :=
  ⟨[], by decide +kernel⟩

lemma slice16_7 : Cover 845348864 878903296 :=
  connect (connect (check pool16 part16_7_0.val part16_7_0.property)
      (check pool16 part16_7_1.val part16_7_1.property))
    (connect (check pool16 part16_7_2.val part16_7_2.property)
      (check pool16 part16_7_3.val part16_7_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_8_0 : {e : Extras // filled 878903296 887291904 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_8_1 : {e : Extras // filled 887291904 895680512 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_8_2 : {e : Extras // filled 895680512 904069120 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_8_3 : {e : Extras // filled 904069120 912457728 pool16 e} :=
  ⟨[], by decide +kernel⟩

lemma slice16_8 : Cover 878903296 912457728 :=
  connect (connect (check pool16 part16_8_0.val part16_8_0.property)
      (check pool16 part16_8_1.val part16_8_1.property))
    (connect (check pool16 part16_8_2.val part16_8_2.property)
      (check pool16 part16_8_3.val part16_8_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_9_0 : {e : Extras // filled 912457728 920846336 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_9_1 : {e : Extras // filled 920846336 929234944 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_9_2 : {e : Extras // filled 929234944 937623552 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_9_3 : {e : Extras // filled 937623552 946012160 pool16 e} :=
  ⟨[], by decide +kernel⟩

lemma slice16_9 : Cover 912457728 946012160 :=
  connect (connect (check pool16 part16_9_0.val part16_9_0.property)
      (check pool16 part16_9_1.val part16_9_1.property))
    (connect (check pool16 part16_9_2.val part16_9_2.property)
      (check pool16 part16_9_3.val part16_9_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_10_0 : {e : Extras // filled 946012160 954400768 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_10_1 : {e : Extras // filled 954400768 962789376 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_10_2 : {e : Extras // filled 962789376 971177984 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_10_3 : {e : Extras // filled 971177984 979566592 pool16 e} :=
  ⟨[], by decide +kernel⟩

lemma slice16_10 : Cover 946012160 979566592 :=
  connect (connect (check pool16 part16_10_0.val part16_10_0.property)
      (check pool16 part16_10_1.val part16_10_1.property))
    (connect (check pool16 part16_10_2.val part16_10_2.property)
      (check pool16 part16_10_3.val part16_10_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_11_0 : {e : Extras // filled 979566592 987955200 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_11_1 : {e : Extras // filled 987955200 996343808 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_11_2 : {e : Extras // filled 996343808 1004732416 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_11_3 : {e : Extras // filled 1004732416 1013121024 pool16 e} :=
  ⟨[], by decide +kernel⟩

lemma slice16_11 : Cover 979566592 1013121024 :=
  connect (connect (check pool16 part16_11_0.val part16_11_0.property)
      (check pool16 part16_11_1.val part16_11_1.property))
    (connect (check pool16 part16_11_2.val part16_11_2.property)
      (check pool16 part16_11_3.val part16_11_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_12_0 : {e : Extras // filled 1013121024 1021509632 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_12_1 : {e : Extras // filled 1021509632 1029898240 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_12_2 : {e : Extras // filled 1029898240 1038286848 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_12_3 : {e : Extras // filled 1038286848 1046675456 pool16 e} :=
  ⟨[], by decide +kernel⟩

lemma slice16_12 : Cover 1013121024 1046675456 :=
  connect (connect (check pool16 part16_12_0.val part16_12_0.property)
      (check pool16 part16_12_1.val part16_12_1.property))
    (connect (check pool16 part16_12_2.val part16_12_2.property)
      (check pool16 part16_12_3.val part16_12_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_13_0 : {e : Extras // filled 1046675456 1055064064 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_13_1 : {e : Extras // filled 1055064064 1063452672 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_13_2 : {e : Extras // filled 1063452672 1071841280 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_13_3 : {e : Extras // filled 1071841280 1080229888 pool16 e} :=
  ⟨[], by decide +kernel⟩

lemma slice16_13 : Cover 1046675456 1080229888 :=
  connect (connect (check pool16 part16_13_0.val part16_13_0.property)
      (check pool16 part16_13_1.val part16_13_1.property))
    (connect (check pool16 part16_13_2.val part16_13_2.property)
      (check pool16 part16_13_3.val part16_13_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_14_0 : {e : Extras // filled 1080229888 1088618496 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_14_1 : {e : Extras // filled 1088618496 1097007104 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_14_2 : {e : Extras // filled 1097007104 1105395712 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_14_3 : {e : Extras // filled 1105395712 1113784320 pool16 e} :=
  ⟨[], by decide +kernel⟩

lemma slice16_14 : Cover 1080229888 1113784320 :=
  connect (connect (check pool16 part16_14_0.val part16_14_0.property)
      (check pool16 part16_14_1.val part16_14_1.property))
    (connect (check pool16 part16_14_2.val part16_14_2.property)
      (check pool16 part16_14_3.val part16_14_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_15_0 : {e : Extras // filled 1113784320 1122172928 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_15_1 : {e : Extras // filled 1122172928 1130561536 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_15_2 : {e : Extras // filled 1130561536 1138950144 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_15_3 : {e : Extras // filled 1138950144 1147338752 pool16 e} :=
  ⟨[], by decide +kernel⟩

lemma slice16_15 : Cover 1113784320 1147338752 :=
  connect (connect (check pool16 part16_15_0.val part16_15_0.property)
      (check pool16 part16_15_1.val part16_15_1.property))
    (connect (check pool16 part16_15_2.val part16_15_2.property)
      (check pool16 part16_15_3.val part16_15_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_16_0 : {e : Extras // filled 1147338752 1155727360 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_16_1 : {e : Extras // filled 1155727360 1164115968 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_16_2 : {e : Extras // filled 1164115968 1172504576 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_16_3 : {e : Extras // filled 1172504576 1180893184 pool16 e} :=
  ⟨[], by decide +kernel⟩

lemma slice16_16 : Cover 1147338752 1180893184 :=
  connect (connect (check pool16 part16_16_0.val part16_16_0.property)
      (check pool16 part16_16_1.val part16_16_1.property))
    (connect (check pool16 part16_16_2.val part16_16_2.property)
      (check pool16 part16_16_3.val part16_16_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_17_0 : {e : Extras // filled 1180893184 1189281792 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_17_1 : {e : Extras // filled 1189281792 1197670400 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_17_2 : {e : Extras // filled 1197670400 1206059008 pool16 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part16_17_3 : {e : Extras // filled 1206059008 1214447616 pool16 e} :=
  ⟨[], by decide +kernel⟩

lemma slice16_17 : Cover 1180893184 1214447616 :=
  connect (connect (check pool16 part16_17_0.val part16_17_0.property)
      (check pool16 part16_17_1.val part16_17_1.property))
    (connect (check pool16 part16_17_2.val part16_17_2.property)
      (check pool16 part16_17_3.val part16_17_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def checkedSlice16_18 : {e : Extras // filled 1214447616 1220935680 pool16 e} :=
  ⟨[], by decide +kernel⟩

lemma slice16_18 : Cover 1214447616 1220935680 :=
  check pool16 checkedSlice16_18.val checkedSlice16_18.property

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_0_0 : {e : Extras // filled 1220935680 1229324288 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_0_1 : {e : Extras // filled 1229324288 1237712896 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_0_2 : {e : Extras // filled 1237712896 1246101504 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_0_3 : {e : Extras // filled 1246101504 1254490112 pool17 e} :=
  ⟨[], by decide +kernel⟩

lemma slice17_0 : Cover 1220935680 1254490112 :=
  connect (connect (check pool17 part17_0_0.val part17_0_0.property)
      (check pool17 part17_0_1.val part17_0_1.property))
    (connect (check pool17 part17_0_2.val part17_0_2.property)
      (check pool17 part17_0_3.val part17_0_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_1_0 : {e : Extras // filled 1254490112 1262878720 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_1_1 : {e : Extras // filled 1262878720 1271267328 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_1_2 : {e : Extras // filled 1271267328 1279655936 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_1_3 : {e : Extras // filled 1279655936 1288044544 pool17 e} :=
  ⟨[], by decide +kernel⟩

lemma slice17_1 : Cover 1254490112 1288044544 :=
  connect (connect (check pool17 part17_1_0.val part17_1_0.property)
      (check pool17 part17_1_1.val part17_1_1.property))
    (connect (check pool17 part17_1_2.val part17_1_2.property)
      (check pool17 part17_1_3.val part17_1_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_2_0 : {e : Extras // filled 1288044544 1296433152 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_2_1 : {e : Extras // filled 1296433152 1304821760 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_2_2 : {e : Extras // filled 1304821760 1313210368 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_2_3 : {e : Extras // filled 1313210368 1321598976 pool17 e} :=
  ⟨[], by decide +kernel⟩

lemma slice17_2 : Cover 1288044544 1321598976 :=
  connect (connect (check pool17 part17_2_0.val part17_2_0.property)
      (check pool17 part17_2_1.val part17_2_1.property))
    (connect (check pool17 part17_2_2.val part17_2_2.property)
      (check pool17 part17_2_3.val part17_2_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_3_0 : {e : Extras // filled 1321598976 1329987584 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_3_1 : {e : Extras // filled 1329987584 1338376192 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_3_2 : {e : Extras // filled 1338376192 1346764800 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_3_3 : {e : Extras // filled 1346764800 1355153408 pool17 e} :=
  ⟨[], by decide +kernel⟩

lemma slice17_3 : Cover 1321598976 1355153408 :=
  connect (connect (check pool17 part17_3_0.val part17_3_0.property)
      (check pool17 part17_3_1.val part17_3_1.property))
    (connect (check pool17 part17_3_2.val part17_3_2.property)
      (check pool17 part17_3_3.val part17_3_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_4_0 : {e : Extras // filled 1355153408 1363542016 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_4_1 : {e : Extras // filled 1363542016 1371930624 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_4_2 : {e : Extras // filled 1371930624 1380319232 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_4_3 : {e : Extras // filled 1380319232 1388707840 pool17 e} :=
  ⟨[], by decide +kernel⟩

lemma slice17_4 : Cover 1355153408 1388707840 :=
  connect (connect (check pool17 part17_4_0.val part17_4_0.property)
      (check pool17 part17_4_1.val part17_4_1.property))
    (connect (check pool17 part17_4_2.val part17_4_2.property)
      (check pool17 part17_4_3.val part17_4_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_5_0 : {e : Extras // filled 1388707840 1397096448 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_5_1 : {e : Extras // filled 1397096448 1405485056 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_5_2 : {e : Extras // filled 1405485056 1413873664 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_5_3 : {e : Extras // filled 1413873664 1422262272 pool17 e} :=
  ⟨[], by decide +kernel⟩

lemma slice17_5 : Cover 1388707840 1422262272 :=
  connect (connect (check pool17 part17_5_0.val part17_5_0.property)
      (check pool17 part17_5_1.val part17_5_1.property))
    (connect (check pool17 part17_5_2.val part17_5_2.property)
      (check pool17 part17_5_3.val part17_5_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_6_0 : {e : Extras // filled 1422262272 1430650880 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_6_1 : {e : Extras // filled 1430650880 1439039488 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_6_2 : {e : Extras // filled 1439039488 1447428096 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_6_3 : {e : Extras // filled 1447428096 1455816704 pool17 e} :=
  ⟨[], by decide +kernel⟩

lemma slice17_6 : Cover 1422262272 1455816704 :=
  connect (connect (check pool17 part17_6_0.val part17_6_0.property)
      (check pool17 part17_6_1.val part17_6_1.property))
    (connect (check pool17 part17_6_2.val part17_6_2.property)
      (check pool17 part17_6_3.val part17_6_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_7_0 : {e : Extras // filled 1455816704 1464205312 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_7_1 : {e : Extras // filled 1464205312 1472593920 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_7_2 : {e : Extras // filled 1472593920 1480982528 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_7_3 : {e : Extras // filled 1480982528 1489371136 pool17 e} :=
  ⟨[], by decide +kernel⟩

lemma slice17_7 : Cover 1455816704 1489371136 :=
  connect (connect (check pool17 part17_7_0.val part17_7_0.property)
      (check pool17 part17_7_1.val part17_7_1.property))
    (connect (check pool17 part17_7_2.val part17_7_2.property)
      (check pool17 part17_7_3.val part17_7_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_8_0 : {e : Extras // filled 1489371136 1497759744 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_8_1 : {e : Extras // filled 1497759744 1506148352 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_8_2 : {e : Extras // filled 1506148352 1514536960 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_8_3 : {e : Extras // filled 1514536960 1522925568 pool17 e} :=
  ⟨[], by decide +kernel⟩

lemma slice17_8 : Cover 1489371136 1522925568 :=
  connect (connect (check pool17 part17_8_0.val part17_8_0.property)
      (check pool17 part17_8_1.val part17_8_1.property))
    (connect (check pool17 part17_8_2.val part17_8_2.property)
      (check pool17 part17_8_3.val part17_8_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_9_0 : {e : Extras // filled 1522925568 1531314176 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_9_1 : {e : Extras // filled 1531314176 1539702784 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_9_2 : {e : Extras // filled 1539702784 1548091392 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_9_3 : {e : Extras // filled 1548091392 1556480000 pool17 e} :=
  ⟨[], by decide +kernel⟩

lemma slice17_9 : Cover 1522925568 1556480000 :=
  connect (connect (check pool17 part17_9_0.val part17_9_0.property)
      (check pool17 part17_9_1.val part17_9_1.property))
    (connect (check pool17 part17_9_2.val part17_9_2.property)
      (check pool17 part17_9_3.val part17_9_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_10_0 : {e : Extras // filled 1556480000 1564868608 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_10_1 : {e : Extras // filled 1564868608 1573257216 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_10_2 : {e : Extras // filled 1573257216 1581645824 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_10_3 : {e : Extras // filled 1581645824 1590034432 pool17 e} :=
  ⟨[], by decide +kernel⟩

lemma slice17_10 : Cover 1556480000 1590034432 :=
  connect (connect (check pool17 part17_10_0.val part17_10_0.property)
      (check pool17 part17_10_1.val part17_10_1.property))
    (connect (check pool17 part17_10_2.val part17_10_2.property)
      (check pool17 part17_10_3.val part17_10_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_11_0 : {e : Extras // filled 1590034432 1598423040 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_11_1 : {e : Extras // filled 1598423040 1606811648 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_11_2 : {e : Extras // filled 1606811648 1615200256 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_11_3 : {e : Extras // filled 1615200256 1623588864 pool17 e} :=
  ⟨[], by decide +kernel⟩

lemma slice17_11 : Cover 1590034432 1623588864 :=
  connect (connect (check pool17 part17_11_0.val part17_11_0.property)
      (check pool17 part17_11_1.val part17_11_1.property))
    (connect (check pool17 part17_11_2.val part17_11_2.property)
      (check pool17 part17_11_3.val part17_11_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_12_0 : {e : Extras // filled 1623588864 1631977472 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_12_1 : {e : Extras // filled 1631977472 1640366080 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_12_2 : {e : Extras // filled 1640366080 1648754688 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_12_3 : {e : Extras // filled 1648754688 1657143296 pool17 e} :=
  ⟨[], by decide +kernel⟩

lemma slice17_12 : Cover 1623588864 1657143296 :=
  connect (connect (check pool17 part17_12_0.val part17_12_0.property)
      (check pool17 part17_12_1.val part17_12_1.property))
    (connect (check pool17 part17_12_2.val part17_12_2.property)
      (check pool17 part17_12_3.val part17_12_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_13_0 : {e : Extras // filled 1657143296 1665531904 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_13_1 : {e : Extras // filled 1665531904 1673920512 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_13_2 : {e : Extras // filled 1673920512 1682309120 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_13_3 : {e : Extras // filled 1682309120 1690697728 pool17 e} :=
  ⟨[], by decide +kernel⟩

lemma slice17_13 : Cover 1657143296 1690697728 :=
  connect (connect (check pool17 part17_13_0.val part17_13_0.property)
      (check pool17 part17_13_1.val part17_13_1.property))
    (connect (check pool17 part17_13_2.val part17_13_2.property)
      (check pool17 part17_13_3.val part17_13_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_14_0 : {e : Extras // filled 1690697728 1699086336 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_14_1 : {e : Extras // filled 1699086336 1707474944 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_14_2 : {e : Extras // filled 1707474944 1715863552 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_14_3 : {e : Extras // filled 1715863552 1724252160 pool17 e} :=
  ⟨[], by decide +kernel⟩

lemma slice17_14 : Cover 1690697728 1724252160 :=
  connect (connect (check pool17 part17_14_0.val part17_14_0.property)
      (check pool17 part17_14_1.val part17_14_1.property))
    (connect (check pool17 part17_14_2.val part17_14_2.property)
      (check pool17 part17_14_3.val part17_14_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_15_0 : {e : Extras // filled 1724252160 1732640768 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_15_1 : {e : Extras // filled 1732640768 1741029376 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_15_2 : {e : Extras // filled 1741029376 1749417984 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_15_3 : {e : Extras // filled 1749417984 1757806592 pool17 e} :=
  ⟨[], by decide +kernel⟩

lemma slice17_15 : Cover 1724252160 1757806592 :=
  connect (connect (check pool17 part17_15_0.val part17_15_0.property)
      (check pool17 part17_15_1.val part17_15_1.property))
    (connect (check pool17 part17_15_2.val part17_15_2.property)
      (check pool17 part17_15_3.val part17_15_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_16_0 : {e : Extras // filled 1757806592 1766195200 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_16_1 : {e : Extras // filled 1766195200 1774583808 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_16_2 : {e : Extras // filled 1774583808 1782972416 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_16_3 : {e : Extras // filled 1782972416 1791361024 pool17 e} :=
  ⟨[], by decide +kernel⟩

lemma slice17_16 : Cover 1757806592 1791361024 :=
  connect (connect (check pool17 part17_16_0.val part17_16_0.property)
      (check pool17 part17_16_1.val part17_16_1.property))
    (connect (check pool17 part17_16_2.val part17_16_2.property)
      (check pool17 part17_16_3.val part17_16_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_17_0 : {e : Extras // filled 1791361024 1799749632 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_17_1 : {e : Extras // filled 1799749632 1808138240 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_17_2 : {e : Extras // filled 1808138240 1816526848 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_17_3 : {e : Extras // filled 1816526848 1824915456 pool17 e} :=
  ⟨[], by decide +kernel⟩

lemma slice17_17 : Cover 1791361024 1824915456 :=
  connect (connect (check pool17 part17_17_0.val part17_17_0.property)
      (check pool17 part17_17_1.val part17_17_1.property))
    (connect (check pool17 part17_17_2.val part17_17_2.property)
      (check pool17 part17_17_3.val part17_17_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_18_0 : {e : Extras // filled 1824915456 1833304064 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_18_1 : {e : Extras // filled 1833304064 1841692672 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_18_2 : {e : Extras // filled 1841692672 1850081280 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_18_3 : {e : Extras // filled 1850081280 1858469888 pool17 e} :=
  ⟨[], by decide +kernel⟩

lemma slice17_18 : Cover 1824915456 1858469888 :=
  connect (connect (check pool17 part17_18_0.val part17_18_0.property)
      (check pool17 part17_18_1.val part17_18_1.property))
    (connect (check pool17 part17_18_2.val part17_18_2.property)
      (check pool17 part17_18_3.val part17_18_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_19_0 : {e : Extras // filled 1858469888 1866858496 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_19_1 : {e : Extras // filled 1866858496 1875247104 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_19_2 : {e : Extras // filled 1875247104 1883635712 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_19_3 : {e : Extras // filled 1883635712 1892024320 pool17 e} :=
  ⟨[], by decide +kernel⟩

lemma slice17_19 : Cover 1858469888 1892024320 :=
  connect (connect (check pool17 part17_19_0.val part17_19_0.property)
      (check pool17 part17_19_1.val part17_19_1.property))
    (connect (check pool17 part17_19_2.val part17_19_2.property)
      (check pool17 part17_19_3.val part17_19_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_20_0 : {e : Extras // filled 1892024320 1900412928 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_20_1 : {e : Extras // filled 1900412928 1908801536 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_20_2 : {e : Extras // filled 1908801536 1917190144 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_20_3 : {e : Extras // filled 1917190144 1925578752 pool17 e} :=
  ⟨[], by decide +kernel⟩

lemma slice17_20 : Cover 1892024320 1925578752 :=
  connect (connect (check pool17 part17_20_0.val part17_20_0.property)
      (check pool17 part17_20_1.val part17_20_1.property))
    (connect (check pool17 part17_20_2.val part17_20_2.property)
      (check pool17 part17_20_3.val part17_20_3.property))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_21_0 : {e : Extras // filled 1925578752 1933967360 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_21_1 : {e : Extras // filled 1933967360 1942355968 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_21_2 : {e : Extras // filled 1942355968 1950744576 pool17 e} :=
  ⟨[], by decide +kernel⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
def part17_21_3 : {e : Extras // filled 1950744576 1956790573 pool17 e} :=
  ⟨[], by decide +kernel⟩

lemma slice17_21 : Cover 1925578752 1956790573 :=
  connect (connect (check pool17 part17_21_0.val part17_21_0.property)
      (check pool17 part17_21_1.val part17_21_1.property))
    (connect (check pool17 part17_21_2.val part17_21_2.property)
      (check pool17 part17_21_3.val part17_21_3.property))

theorem bounded : Cover 9315 1956790573 :=
  (connect (connect (connect (connect (connect (connect slice0_0
      slice1_0)
      (connect slice2_0
      slice3_0))
      (connect (connect slice4_0
      slice5_0)
      (connect slice6_0
      (connect slice7_0
      slice8_0))))
      (connect (connect (connect slice9_0
      slice10_0)
      (connect slice11_0
      slice12_0))
      (connect (connect slice12_1
      slice13_0)
      (connect slice13_1
      (connect slice13_2
      slice14_0)))))
      (connect (connect (connect (connect slice14_1
      slice14_2)
      (connect slice14_3
      slice14_4))
      (connect (connect slice15_0
      slice15_1)
      (connect slice15_2
      (connect slice15_3
      slice15_4))))
      (connect (connect (connect slice15_5
      slice15_6)
      (connect slice15_7
      slice15_8))
      (connect (connect slice15_9
      slice16_0)
      (connect slice16_1
      (connect slice16_2
      slice16_3))))))
      (connect (connect (connect (connect (connect slice16_4
      slice16_5)
      (connect slice16_6
      slice16_7))
      (connect (connect slice16_8
      slice16_9)
      (connect slice16_10
      (connect slice16_11
      slice16_12))))
      (connect (connect (connect slice16_13
      slice16_14)
      (connect slice16_15
      slice16_16))
      (connect (connect slice16_17
      slice16_18)
      (connect slice17_0
      (connect slice17_1
      slice17_2)))))
      (connect (connect (connect (connect slice17_3
      slice17_4)
      (connect slice17_5
      slice17_6))
      (connect (connect slice17_7
      slice17_8)
      (connect slice17_9
      (connect slice17_10
      slice17_11))))
      (connect (connect (connect slice17_12
      slice17_13)
      (connect slice17_14
      (connect slice17_15
      slice17_16)))
      (connect (connect slice17_17
      slice17_18)
      (connect slice17_19
      (connect slice17_20
      slice17_21)))))))

end JointRoots

/-! ## The conjecture -/

open OMA.S_oeis_a373634 JointRoots PracticalPolygonal

theorem OMA.solution : type_of% @OMA.S_oeis_a373634.main := by
  refine ⟨⟨by decide,endpoint_9314⟩,?_⟩
  intro n hn
  by_contra! hr
  apply hn.2
  rcases lt_or_ge n 1956790573 with e|e
  · exact bounded n hr e
  · exact remainder n e
