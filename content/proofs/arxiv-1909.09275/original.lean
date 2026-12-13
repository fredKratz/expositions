import OMAStatements.S_arxiv_1909_09275

/-!
# Minimizing index of the doubled regular prime polygon

The lower bound in Conjecture 3.2 of Adelstein and Fong, arXiv:1909.09275.
Write α = π/p and ℓ = L/k. The argument goes from a closed minimizing
curve to an even billiard cycle. At a seam crossing, c is normal speed
and d is distance to either endpoint of the side. Comparing with the
adjacent supporting line gives ℓ tan α ≤ 2dc. After unfolding, all
projected vertices therefore have clearance δ = L ℓ tan α / 2 from the
levels of the legs.

Record counts half the legs below a transverse level, with half weight
at ties. Each side acts on levels by a flip. The common colour condition
keeps track of the fact that the legs come from one cycle. The twist is
the elementary horizontal cylinder shear for the double odd polygon,
implemented entirely by identities on intervals. See also Diana Davis,
arXiv:1708.09552, for the geometric background to this shear.

A descent with two natural counters reaches a horizontal cylinder.
Reversing its steps yields the nonnegative sine-quotient matrices Raw.
The physical closing condition survives division by ζ-1 as zero
augmentation modulo p. This forces divisibility of the integer companion
recursion. Its growth estimate then gives k ≥ 2p.

The upper bound at the end is the existing construction credited there.
-/


/-!
An arithmetic estimate for the reconstruction matrices of a regular odd polygon.
The coefficients are sine quotients and the integer updates use their indices.
-/
namespace PrimePolygon

noncomputable section

open Real

def a (p l : ℕ) : ℝ :=
  Real.sin (l * (Real.pi / p)) / Real.sin (Real.pi / p)

/-- Reconstruction from a unit horizontal vector. -/
inductive Raw (p : ℕ) : ℝ → ℝ → ℕ → ℕ → Prop where
  | start : Raw p 1 0 1 0
  | swap {A B : ℝ} {U V : ℕ} : Raw p A B U V → Raw p B A V U
  | step {A B : ℝ} {U V : ℕ} (r : ℕ) (hr : r < (p-1)/2) :
      Raw p A B U V →
      Raw p (a p (r+1) * A + a p (r+2) * B) (a p r * A + a p (r+1) * B)
        ((r+1)*U + (r+2)*V) (r*U + (r+1)*V)

private lemma angleThird {p : ℕ} (hp : 3 ≤ p) :
    π / (p : ℝ) ≤ π / 3 := by
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hp)

private lemma sinPos {p : ℕ} (hp : 3 ≤ p) : 0 < sin (π / p) :=
  sin_pos_of_pos_of_lt_pi (by
    have : 0 < p := by omega
    positivity)
    ((angleThird hp).trans_lt (by linarith [Real.pi_pos]))

private lemma cosHalf {p : ℕ} (hp : 3 ≤ p) : 1/2 ≤ cos (π / p) := by
  rw [← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    (by linarith [Real.pi_pos]) (angleThird hp)

/-- On the lower half of the index range the squared sine quotient dominates the index. -/
private lemma columnEstimate {p l : ℕ} (hp : 3 ≤ p) (hl : l ≤ (p-1)/2) :
    0 ≤ a p l ∧ (l : ℝ) ≤ a p l ^ 2 := by
  have hpos := sinPos hp
  have pp : 0 < p := by omega
  have ha : (l : ℝ) * (π / p) ≤ π/2 := by
    have h : 2 * (l : ℝ) ≤ p := by exact_mod_cast (show 2 * l ≤ p by omega)
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right h Real.pi_pos.le]
  have hnon : 0 ≤ a p l :=
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (ha.trans (by linarith [Real.pi_pos]))) hpos.le
  refine ⟨hnon, ?_⟩
  by_cases h : l = 0
  · subst l
    simp [sq_nonneg]
  by_cases h : l = 1
  · subst l
    simp [a, div_self hpos.ne']
  by_cases h : l = 2
  · subst l
    have p4 : 4 ≤ (p : ℝ) := by exact_mod_cast (show 4 ≤ p by omega)
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi
      (show 0 ≤ π / (p : ℝ) by positivity) (show π/4 ≤ π by linarith [Real.pi_pos])
      (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) p4)
    rw [Real.cos_pi_div_four] at hc
    have hval : a p 2 = 2 * Real.cos (π/p) := by
      unfold a
      rw [Nat.cast_ofNat, Real.sin_two_mul, div_eq_iff hpos.ne']
      ring
    rw [hval]
    push_cast
    have hbound : Real.sqrt 2 ≤ 2 * Real.cos (π/p) := by linarith
    exact (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)).symm.le.trans
      (pow_le_pow_left₀ (by positivity) hbound 2)
  have h3 : 3 ≤ (l : ℝ) := by exact_mod_cast (show 3 ≤ l by omega)
  have hlow : 3/5 * (l : ℝ) ≤ a p l := by
    rw [a, le_div_iff₀ hpos]
    calc
      _ ≤ 3/5 * (l : ℝ) * (π / p) :=
        mul_le_mul_of_nonneg_left (Real.sin_le (by positivity)) (by positivity)
      _ = 3/5 * ((l : ℝ) * (π / p)) := by ring
      _ ≤ 2/π * ((l : ℝ) * (π / p)) := mul_le_mul_of_nonneg_right
        ((le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_d2])) (by positivity)
      _ ≤ _ := Real.mul_le_sin (by positivity) ha
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hlow 2)
  nlinarith

private lemma lastEqual {p m : ℕ} (hp : 3 ≤ p) (he : p = 2*m+1) :
    a p (m+1) = a p m := by
  have hp₀ : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have h : ((m+1 : ℕ) : ℝ) * (π/p) = π - (m : ℝ) * (π/p) := by
    have hm : (p : ℝ) = 2*m+1 := by exact_mod_cast he
    push_cast
    field_simp
    rw [hm]
    ring
  unfold a
  rw [h, Real.sin_pi_sub]

private def energy (p : ℕ) (A B : ℝ) :=
  A^2 + B^2 + 2 * cos (π / p) * A * B

private lemma energyMono {p : ℕ} {A B C D : ℝ} (hp : 3 ≤ p)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : A ≤ C) (hD : B ≤ D) :
    energy p A B ≤ energy p C D := by
  have hc : 0 ≤ cos (π / p) := le_trans (by norm_num) (cosHalf hp)
  have hC₀ := hA.trans hC
  unfold energy
  gcongr

private lemma rowBound {x y A B : ℝ} {r s U V : ℕ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₁ : (r : ℝ) ≤ x^2) (h₂ : (s : ℝ) ≤ y^2 ∨ V = 0)
    (hU : (U : ℝ) ≤ A^2) (hV : (V : ℝ) ≤ B^2) :
    ((r * U + s * V : ℕ) : ℝ) ≤ (x * A + y * B)^2 := by
  have h₃ : (s : ℝ) * V ≤ y^2 * B^2 := by
    rcases h₂ with h | rfl
    · exact mul_le_mul h hV (by positivity) (sq_nonneg y)
    · simp only [Nat.cast_zero, mul_zero]
      positivity
  push_cast
  exact le_trans
    (add_le_add (mul_le_mul h₁ hU (by positivity) (sq_nonneg x)) h₃)
    (by nlinarith [show 0 ≤ x * A * (y * B) by positivity])

/-- The final sector sends its second basis vector to equal coefficients.
Their energy contribution is at least three times the square of one. -/
private lemma lastLarge {p m : ℕ} {B : ℝ} (hp : 3 ≤ p)
    (he : p = 2*m+1) (hB : 1 ≤ B^2) :
    (p : ℝ) ≤ energy p (a p m * B) (a p m * B) := by
  have hm := (columnEstimate hp (show m ≤ (p-1)/2 by omega)).2
  have hh : (m : ℝ) ≤ (a p m * B)^2 := by
    rw [mul_pow]
    exact hm.trans (le_mul_of_one_le_right (sq_nonneg _) hB)
  have hp3 : (p : ℝ) ≤ 3 * m := by exact_mod_cast (show p ≤ 3*m by omega)
  have ht : 1 ≤ 2 * cos (π / p) := by linarith [cosHalf hp]
  dsimp only [energy]
  nlinarith only [hp3, hh, le_mul_of_one_le_left (sq_nonneg (a p m * B)) ht]

private lemma Raw.estimates {p : ℕ} {A B : ℝ} {U V : ℕ}
    (h : Raw p A B U V) (hp : 3 ≤ p) (ho : Odd p) :
    0 ≤ A ∧ 0 ≤ B ∧ 0 < U + V ∧
    ((p : ℝ) ≤ energy p A B ∨ ((U : ℝ) ≤ A^2 ∧ (V : ℝ) ≤ B^2)) := by
  induction h with
  | start => simp
  | @swap A B U V h ih =>
    obtain ⟨hA, hB, hpos, hh⟩ := ih
    refine ⟨hB, hA, by omega, ?_⟩
    rcases hh with hE | ⟨hU, hV⟩
    · left
      rwa [show energy p B A = energy p A B by unfold energy; ring]
    · exact Or.inr ⟨hV, hU⟩
  | @step A B U V r hr h ih =>
    obtain ⟨hA, hB, hpos, hh⟩ := ih
    obtain ⟨hr₀, hr₂⟩ := columnEstimate hp hr.le
    obtain ⟨hs₀, hs₂⟩ := columnEstimate hp (show r+1 ≤ (p-1)/2 by omega)
    have hs : 1 ≤ a p (r+1) := by
      have h1 : 1 ≤ ((r+1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ r+1 by omega)
      nlinarith
    have next : (0 ≤ a p (r+2) ∧ ((r+2 : ℕ) : ℝ) ≤ a p (r+2)^2) ∨
        (p = 2*(r+1)+1 ∧ a p (r+2) = a p (r+1)) := by
      by_cases h2 : r+2 ≤ (p-1)/2
      · exact Or.inl (columnEstimate hp h2)
      · obtain ⟨k, hk⟩ := ho
        have he : p = 2*(r+1)+1 := by omega
        exact Or.inr ⟨he, lastEqual hp he⟩
    have ht₀ : 0 ≤ a p (r+2) := by
      rcases next with h2 | ⟨_, he⟩
      · exact h2.1
      · rwa [he]
    have hC : A ≤ a p (r+1) * A + a p (r+2) * B :=
      (le_mul_of_one_le_left hA hs).trans (le_add_of_nonneg_right (by positivity))
    have hD : B ≤ a p r * A + a p (r+1) * B :=
      (le_mul_of_one_le_left hB hs).trans (le_add_of_nonneg_left (by positivity))
    refine ⟨hA.trans hC, hB.trans hD, ?_, ?_⟩
    · have h1 := Nat.le_mul_of_pos_left U (show 0 < r+1 by omega)
      have h2 := Nat.le_mul_of_pos_left V (show 0 < r+2 by omega)
      omega
    rcases hh with hE | ⟨hU, hV⟩
    · exact Or.inl (hE.trans (energyMono hp hA hB hC hD))
    have hLower := rowBound hr₀ hs₀ hA hB hr₂ (Or.inl hs₂) hU hV
    rcases next with h2 | ⟨he, ht⟩
    · exact Or.inr ⟨rowBound hs₀ ht₀ hA hB hs₂ (Or.inl h2.2) hU hV, hLower⟩
    by_cases hzero : V = 0
    · exact Or.inr ⟨rowBound hs₀ ht₀ hA hB hs₂ (Or.inr hzero) hU hV, hLower⟩
    have hb : 1 ≤ B^2 := le_trans (by exact_mod_cast (show 1 ≤ V by omega)) hV
    left
    rw [ht]
    exact (lastLarge hp he hb).trans (energyMono hp (by positivity) (by positivity)
      (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_left (by positivity)))

/-- The closing divisibility condition forces the required quadratic lower bound. -/
theorem Raw.lower_bound {p : ℕ} {A B : ℝ} {U V : ℕ}
    (h : Raw p A B U V) (hp : 3 ≤ p) (ho : Odd p)
    (q : ℕ) (hq : 0 < q) (hd : p ∣ q * (U + V)) :
    (p : ℝ) ≤ q * (A^2 + B^2 + 2 * Real.cos (Real.pi / p) * A * B) := by
  obtain ⟨hA, hB, hpos, hh⟩ := h.estimates hp ho
  have hc : 0 ≤ cos (π / p) := le_trans (by norm_num) (cosHalf hp)
  rcases hh with hE | ⟨hU, hV⟩
  · change (p : ℝ) ≤ q * energy p A B
    exact hE.trans (le_mul_of_one_le_left (by unfold energy; positivity)
      (by exact_mod_cast (show 1 ≤ q by omega)))
  have hmul : (p : ℝ) ≤ (q : ℝ) * (U + V : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hq hpos) hd
  exact hmul.trans (mul_le_mul_of_nonneg_left
    ((add_le_add hU hV).trans (le_add_of_nonneg_right (by positivity))) (by positivity))

end

end PrimePolygon

namespace PrimePolygon
open Polynomial Complex
noncomputable section

/-- Augmentation modulo p in the ring of p-th cyclotomic integers. -/
def Aug (p : ℕ) (z x : ℂ) (b : ZMod p) : Prop :=
  ∃ f : ℤ[X], aeval z f = x ∧ ((f.eval 1 : ℤ) : ZMod p) = b

variable {p : ℕ} {z x y : ℂ} {s t : ZMod p}

theorem Aug.add (hx : Aug p z x s) (hy : Aug p z y t) : Aug p z (x+y) (s+t) := by
  obtain ⟨f,rfl,rfl⟩ := hx
  obtain ⟨g,rfl,rfl⟩ := hy
  exact ⟨f+g, by simp, by simp⟩

theorem Aug.sub (hx : Aug p z x s) (hy : Aug p z y t) : Aug p z (x-y) (s-t) := by
  obtain ⟨f,rfl,rfl⟩ := hx
  obtain ⟨g,rfl,rfl⟩ := hy
  exact ⟨f-g, by simp, by simp⟩

theorem Aug.neg (hx : Aug p z x s) : Aug p z (-x) (-s) := by
  obtain ⟨f,rfl,rfl⟩ := hx
  exact ⟨-f, by simp, by simp⟩

theorem Aug.mul (hx : Aug p z x s) (hy : Aug p z y t) : Aug p z (x*y) (s*t) := by
  obtain ⟨f,rfl,rfl⟩ := hx
  obtain ⟨g,rfl,rfl⟩ := hy
  exact ⟨f*g, by simp, by simp⟩

theorem Aug.pow (hx : Aug p z x s) (n : ℕ) : Aug p z (x^n) (s^n) := by
  obtain ⟨f,rfl,rfl⟩ := hx
  exact ⟨f^n, by simp, by simp⟩

theorem Aug.nat (p : ℕ) (z : ℂ) (n : ℕ) : Aug p z ↑n ↑n := by
  exact ⟨n, by simp, by simp⟩

theorem Aug.root (p : ℕ) (z : ℂ) : Aug p z z 1 := ⟨X, by simp, by simp⟩

theorem Aug.sum {ι : Type} (I : Finset ι) {F : ι → ℂ} {G : ι → ZMod p}
    (h : ∀ i, Aug p z (F i) (G i)) : Aug p z (∑ i ∈ I, F i) (∑ i ∈ I, G i) := by
  choose f hf hg using h
  exact ⟨∑ i ∈ I, f i, by simp [hf], by simp [eval_finsetSum, hg]⟩

theorem Aug.unique (hp : Nat.Prime p) (hz : IsPrimitiveRoot z p)
    (hx : Aug p z x s) (hy : Aug p z x t) : s = t := by
  let _p : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨f,hf,hs⟩ := hx.sub hy
  have hdiv : cyclotomic p ℤ ∣ f := by
    rw [cyclotomic_eq_minpoly hz hp.pos]
    exact minpoly.isIntegrallyClosed_dvd (hz.isIntegral hp.pos) (hf.trans (sub_self _))
  obtain ⟨g,rfl⟩ := hdiv
  apply sub_eq_zero.mp
  rw [← hs, eval_mul, eval_one_cyclotomic_prime]
  simp

theorem Aug.geometric (p : ℕ) (z : ℂ) (n : ℕ) :
    Aug p z (∑ i ∈ Finset.range n, z^i) ↑n := by
  simpa using Aug.sum (Finset.range n) (fun i => (Aug.root p z).pow i)

theorem Aug.chord (p : ℕ) (hz : z ≠ 1) (j k : ℕ) :
    Aug p z ((z^j-z^k)/(z-1)) ((j:ZMod p)-k) := by
  have h := (Aug.geometric p z j).sub (Aug.geometric p z k)
  have hq : (z^j-z^k)/(z-1) =
      (∑ i ∈ Finset.range j, z^i) - ∑ i ∈ Finset.range k, z^i := by
    rw [div_eq_iff (sub_ne_zero.mpr hz), sub_mul, geom_sum_mul, geom_sum_mul]
    ring
  rwa [hq]

def e (p : ℕ) : ℂ := Complex.exp ((↑(Real.pi / p) : ℂ) * I)
def root (p : ℕ) : ℂ := e p ^ 2

theorem root_prim (hp : 0 < p) : IsPrimitiveRoot (root p) p := by
  convert Complex.isPrimitiveRoot_exp p hp.ne' using 1
  unfold root e
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

theorem aug_e (hp : 0 < p) (ho : Odd p) : Aug p (root p) (e p) (-1) := by
  have h : e p ^ p = -1 := by
    unfold e
    rw [← Complex.exp_nat_mul]
    push_cast
    rw [show (p:ℂ) * (↑Real.pi / p * I) = ↑Real.pi * I by
      have hp0 : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      field_simp, exp_pi_mul_I]
  obtain ⟨k,hk⟩ := ho
  have hu : -(root p ^ (k+1)) = e p := by
    unfold root
    rw [← pow_mul, show 2*(k+1) = p+1 by omega, pow_succ, h]
    ring
  simpa only [hu, one_pow] using ((Aug.root p (root p)).pow (k+1)).neg

theorem aug_two_cos (hp : 0 < p) (ho : Odd p) :
    Aug p (root p) ↑(2 * Real.cos (Real.pi / p)) (-2) := by
  have hu := aug_e hp ho
  have hr := (root_prim hp).pow_eq_one
  have h : root p ^ (p-1) * root p = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hp, hr]
  have hu' : e p * root p ^ (p-1) = (e p)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    unfold root at h ⊢
    convert h using 1
    ring
  have he : e p + (e p)⁻¹ = ↑(2 * Real.cos (Real.pi / p)) := by
    unfold e
    rw [← Complex.exp_neg, ofReal_mul, ofReal_ofNat, ofReal_cos, Complex.cos]
    simp only [neg_mul]
    ring
  have hb := hu.add (hu.mul ((Aug.root p (root p)).pow (p-1)))
  rw [hu', he, one_pow, mul_one, show (-1:ZMod p)+ -1 = -2 by ring] at hb
  exact hb

theorem aug_a (hp : 3 ≤ p) (ho : Odd p) (l : ℕ) :
    Aug p (root p) ↑(a p l) (-((-1:ZMod p)^l) * l) := by
  have h₀ : 0 < p := by omega
  induction l using Nat.twoStepInduction with
  | zero => simpa [a] using Aug.nat p (root p) 0
  | one =>
    have hh : 0 < Real.sin (Real.pi / p) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (div_lt_self Real.pi_pos (by exact_mod_cast show 1 < p by omega))
    simpa [a, hh.ne'] using Aug.nat p (root p) 1
  | more n hn hn1 =>
    have hrec : a p (n+2) = 2 * Real.cos (Real.pi / p) * a p (n+1) - a p n := by
      unfold a
      push_cast
      apply eq_sub_of_add_eq
      rw [← add_div, Real.sin_add_sin]
      rw [show (((n:ℝ)+2) * (Real.pi/p) + n * (Real.pi/p))/2 =
          (n+1) * (Real.pi/p) by ring,
        show (((n:ℝ)+2) * (Real.pi/p) - n * (Real.pi/p))/2 = Real.pi / p by ring]
      ring
    rw [hrec, Complex.ofReal_sub, Complex.ofReal_mul _ (a p (n+1))]
    convert ((aug_two_cos h₀ ho).mul hn1).sub hn using 1
    push_cast
    rw [pow_add, pow_succ]
    ring

theorem Raw.sign {A B : ℝ} {U V : ℕ} (h : Raw p A B U V)
    (hp : 3 ≤ p) (ho : Odd p) :
    ∃ σ : ZMod p, σ ≠ 0 ∧ Aug p (root p) ↑A (σ * U) ∧ Aug p (root p) ↑B (-σ * V) := by
  let _p : Fact (1 < p) := ⟨by omega⟩
  induction h with
  | start =>
    refine ⟨1,one_ne_zero,?_,?_⟩
    · simpa using Aug.nat p (root p) 1
    · simpa using Aug.nat p (root p) 0
  | swap _ ih =>
    obtain ⟨σ,hσ,hA,hB⟩ := ih
    exact ⟨-σ, neg_ne_zero.mpr hσ, hB, by simpa using hA⟩
  | @step A B U V r hr _ ih =>
    obtain ⟨σ,hσ,hA,hB⟩ := ih
    refine ⟨(-1)^r*σ, ?_, ?_, ?_⟩
    · intro he
      apply hσ
      have hex := congrArg (fun x : ZMod p => (-1)^r*x) he
      rwa [← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul, mul_zero] at hex
    · rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
      convert ((aug_a hp ho (r+1)).mul hA).add ((aug_a hp ho (r+2)).mul hB) using 1
      push_cast
      simp only [pow_add, pow_one]
      ring
    · rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
      convert ((aug_a hp ho r).mul hA).add ((aug_a hp ho (r+1)).mul hB) using 1
      push_cast
      rw [pow_succ]
      ring


end
end PrimePolygon

namespace PrimePolygon
noncomputable section

variable {p : ℕ}

theorem closing_divides {A B : ℝ} {U V : ℕ} (h : Raw p A B U V)
    (hp : p.Prime) (ho : Odd p) {q j : ℕ} (hj : 0 < j) (hj' : j ≤ (p-1)/2)
    (hw : Aug p (root p) (((root p ^ j - root p ^ (p-j)) * q * (A + B * e p)) / (root p - 1)) 0) :
    p ∣ q * (U + V) := by
  let _p : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by omega
  obtain ⟨σ,hσ,hA,hB⟩ := h.sign hp3 ho
  have he := hA.add (hB.mul (aug_e hp.pos ho))
  have hz := root_prim hp.pos
  have hjz : (j:ZMod p) - ↑(p-j) ≠ 0 := by
    rw [Nat.cast_sub (by omega : j ≤ p), ZMod.natCast_self]
    rw [show (j:ZMod p) - (0 - j) = ↑(2*j:ℕ) by push_cast; ring]
    exact fun hf => absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp hf))
      (by omega)
  have hr := ((Aug.chord p (hz.ne_one hp.one_lt) j (p-j)).mul
    (Aug.nat p (root p) q)).mul he
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div] at hr
  have hm := hr.unique hp hz hw
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  apply (mul_eq_zero.mp (show ((j:ZMod p) - ↑(p-j))*σ*↑(q*(U+V):ℕ) = 0 from ?_)).resolve_left
    (mul_ne_zero hjz hσ)
  push_cast
  convert hm using 1
  ring

/-- The width argument need only supply this real inequality together
with the physical closing equation and the cylinder reconstruction. -/
theorem index_bound {A B : ℝ} {U V k : ℕ} (h : Raw p A B U V)
    (hp : p.Prime) (ho : Odd p) {q j : ℕ} (hq : 0 < q)
    (hj : 0 < j) (hj' : j ≤ (p-1)/2)
    (hw : Aug p (root p) (((root p ^ j - root p ^ (p-j)) * q * (A + B * e p)) / (root p - 1)) 0)
    (hwidth : 2 * q * (A^2+B^2+2*Real.cos (Real.pi/p)*A*B) ≤ (k:ℝ)) :
    2*p ≤ k := by
  have hd := closing_divides h hp ho hj hj' hw
  have hb := h.lower_bound (by omega) ho q hq hd
  have ht : (2:ℝ)*p ≤ k := by linarith
  exact_mod_cast ht

end
end PrimePolygon

namespace PrimePolygon
noncomputable section

/-- The transverse potential is constant up to the vertex clearance. -/
def Flat (F : ℝ → ℝ) (δ a : ℝ) : Prop :=
  ∀ t, |t-a| < δ → F t = F a

/-- Reflection on the transverse interval of one side. -/
def Mirror (F : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ t, (a ≤ t ∧ t ≤ b) ∨ (b ≤ t ∧ t ≤ a) → F t + F (a+b-t) = F a + F b

def Shade (C : ℝ → Bool) (a b : ℝ) : Prop :=
  ∀ t, (a ≤ t ∧ t ≤ b) ∨ (b ≤ t ∧ t ≤ a) → C t = C (a+b-t)

/-- On every subinterval of [s,t] where the potential varies, the selected
colour occurs. This encodes connectedness without counting traversals. -/
def Tagged (F : ℝ → ℝ) (C : ℝ → Bool) (e : Bool) (s t : ℝ) : Prop :=
  ∀ x y, s ≤ x → x ≤ y → y ≤ t → (∀ z, x ≤ z → z ≤ y → C z ≠ e) → F x = F y

variable {F G : ℝ → ℝ} {C : ℝ → Bool} {e : Bool} {a b c d δ : ℝ}

theorem Tagged.restrict (h : Tagged F C e a b) (hl : a ≤ c) (hr : d ≤ b) :
    Tagged F C e c d := by
  intro x y hx hxy hy
  exact h x y (hl.trans hx) hxy (hy.trans hr)

theorem Tagged.join (h : Tagged F C e a b) (k : Tagged F C e c d)
    (h₁ : a ≤ d) (h₂ : c ≤ b) (_hab : a ≤ b) (_hcd : c ≤ d) :
    Tagged F C e (min a c) (max b d) := by
  intro x y hx hxy hy he
  rw [min_le_iff] at hx
  rw [le_max_iff] at hy
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact h x y hx hxy hy he
  · by_cases hxb : y ≤ b
    · exact h x y hx hxy hxb he
    by_cases hx' : c ≤ x
    · exact k x y hx' hxy hy he
    exact (h x b hx (by linarith) le_rfl (fun z l r => he z l (by linarith))).trans
      (k b y h₂ (by linarith) hy (fun z l r => he z (by linarith) r))
  · by_cases hxd : y ≤ d
    · exact k x y hx hxy hxd he
    by_cases hx' : a ≤ x
    · exact h x y hx' hxy hy he
    exact (k x d hx (by linarith) le_rfl (fun z l r => he z l (by linarith))).trans
      (h d y h₁ (by linarith) hy (fun z l r => he z (by linarith) r))
  · exact k x y hx hxy hy he

theorem Mirror.symm (h : Mirror F a b) : Mirror F b a := by
  intro t ht
  rw [add_comm b a, add_comm (F b)]
  exact h t ht.symm

theorem Shade.symm (h : Shade C a b) : Shade C b a := by
  intro t ht
  rw [add_comm b a]
  exact h t ht.symm

theorem Mirror.near (h : Mirror F a b) (_hab : a ≤ b) (ha : Flat F δ a) (hb : Flat F δ b)
    (x : ℝ) (hx : a-δ < x) (hx' : x < b+δ) : F x + F (a+b-x) = F a + F b := by
  rcases lt_or_ge x a with l|l
  · rw [ha x (abs_lt.mpr (by constructor <;> linarith)),
        hb (a+b-x) (abs_lt.mpr (by constructor <;> linarith))]
  rcases le_or_gt x b with r|r
  · exact h x (.inl ⟨l,r⟩)
  rw [hb x (abs_lt.mpr (by constructor <;> linarith)),
      ha (a+b-x) (abs_lt.mpr (by constructor <;> linarith)), add_comm]

theorem Mirror.restrict (h : Mirror F a b) (_hab : a ≤ b)
    (hc : a ≤ c ∧ c ≤ b) (hd : a ≤ d ∧ d ≤ b) (hs : a+b = c+d) :
    Mirror F c d := by
  intro t ht
  have hh := h t (.inl (by rcases ht with h | h <;> constructor <;> linarith))
  rw [← hs, hh, h c (.inl hc) |>.symm, hs, add_sub_cancel_left]

/-- One pair of opposite polygon bands. The old projected rows are [a,b]
and [c,d]. Their offsets before and after gluing are u,v and u',v'. -/
structure Band where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  u : ℝ
  v : ℝ
  ab : a ≤ b
  bc : b ≤ c
  cd : c ≤ d

namespace Band
variable (B : Band)

def u' := B.u - (B.b-B.a) - (B.d-B.c)
def v' (F : ℝ → ℝ) := B.v - (F B.b-F B.a) - (F B.d-F B.c)
def lo := min (B.a+B.u) (B.c+B.u')
def hi := max (B.b+B.u) (B.d+B.u')
def refl (x : ℝ) := B.a+B.c+B.u-x
def tile (F : ℝ → ℝ) (x : ℝ) := F B.a+F B.c+B.v-F (B.refl x)

theorem mono (h : Monotone F) : Monotone (B.tile F) := by
  intro x y hxy
  exact sub_le_sub_left (h (show B.refl y ≤ B.refl x from sub_le_sub_left hxy _)) _

theorem lower (h : Mirror F B.a B.c) (ha : Flat F δ B.a) (hc : Flat F δ B.c)
    {x : ℝ} (hx : B.a+B.u-δ < x) (hy : x < B.b+B.u+δ) :
    B.tile F x = F (x-B.u)+B.v := by
  have hm := h.near (B.ab.trans B.bc) ha hc (x-B.u) (by linarith)
    (by linarith [B.bc])
  unfold tile refl
  rw [show B.a+B.c+B.u-x = B.a+B.c-(x-B.u) by ring]
  linarith

theorem upper (h : Mirror F B.b B.d) (hb : Flat F δ B.b) (hd : Flat F δ B.d)
    {x : ℝ} (hx : B.c+B.u'-δ < x) (hy : x < B.d+B.u'+δ) :
    B.tile F x = F (x-B.u')+B.v' F := by
  have hm := h.near (B.bc.trans B.cd) hb hd (x-B.u') (by linarith [B.bc]) (by linarith)
  unfold tile refl v'
  rw [show B.a+B.c+B.u-x = B.b+B.d-(x-B.u') by unfold u'; ring]
  linarith

theorem mirrors (hL : Mirror F B.a B.c) (hR : Mirror F B.b B.d) :
    Mirror (B.tile F) (B.a+B.u) (B.c+B.u') ∧
    Mirror (B.tile F) (B.b+B.u) (B.d+B.u') := by
  have aux (x y : ℝ) (h : Mirror F (B.refl x) (B.refl y)) :
      Mirror (B.tile F) x y := by
    intro t ht
    have H := h (B.refl t) (by
      unfold refl
      rcases ht with ht|ht
      · right; constructor <;> linarith
      · left; constructor <;> linarith)
    unfold tile
    rw [show B.refl (x+y-t) = B.refl x+B.refl y-B.refl t by unfold refl; ring]
    linarith
  have h₁ := B.ab
  have h₂ := B.bc
  have h₃ := B.cd
  constructor
  · apply aux
    apply hR.restrict (B.bc.trans B.cd) <;> simp only [refl, u'] <;> grind
  · apply aux
    apply hL.restrict (B.ab.trans B.bc) <;> simp only [refl, u'] <;> grind

end Band
end
end PrimePolygon

namespace PrimePolygon
noncomputable section

variable {F G : ℝ → ℝ} {C D : ℝ → Bool} {e : Bool} {a b c d u v δ : ℝ}

theorem Tagged.shift (h : Tagged F D e a b)
    (hf : ∀ x, a+u ≤ x → x ≤ b+u → G x = F (x-u)+v)
    (hc : ∀ x, a ≤ x → x ≤ b → D x = C (x+u)) :
    Tagged G C e (a+u) (b+u) := by
  intro x y hx hxy hy he
  rw [hf x hx (by linarith), hf y (by linarith) hy]
  congr 1
  apply h <;> try linarith
  intro t ht ht'
  rw [hc t (by linarith) (by linarith)]
  exact he _ (by linarith) (by linarith)

theorem Tagged.change (h : Tagged F C e a b)
    (hf : ∀ x, a ≤ x → x ≤ b → G x = F x) :
    Tagged G C e a b := by
  intro x y hx hxy hy he
  rw [hf x hx (by linarith), hf y (by linarith) hy, h x y hx hxy hy he]

namespace Band
variable (B : Band)

/-- Pulling a flip-invariant colouring back over one cylinder only needs
three pieces, even when the translated rows overlap. -/
theorem colors
    (hL : Shade C (B.a+B.u) (B.c+B.u'))
    (hR : Shade C (B.b+B.u) (B.d+B.u'))
    (hbot : ∀ x, B.a ≤ x → x ≤ B.b → D x = C (x+B.u))
    (hmid : ∀ x, B.b ≤ x → x ≤ B.c → D x = C (B.refl x))
    (htop : ∀ x, B.c ≤ x → x ≤ B.d → D x = C (x+B.u')) :
    Shade D B.a B.c ∧ Shade D B.b B.d := by
  have hab := B.ab
  have hbc := B.bc
  have hcd := B.cd
  unfold refl at hmid
  unfold u' at hL hR htop
  constructor
  · intro x hx
    obtain ⟨l,r⟩ : B.a ≤ x ∧ x ≤ B.c := by grind
    rcases le_total x B.b with h|h <;> rcases le_total (B.a+B.c-x) B.b with g|g
    · rw [hbot x l h, hbot _ (by linarith) g, hR _ (Or.inr (by constructor <;> linarith))]
      congr 1
      ring
    · rw [hbot x l h, hmid _ g (by linarith)]
      congr 1
      ring
    · rw [hmid x h r, hbot _ (by linarith) g]
      congr 1
      ring
    · rw [hmid x h r, hmid _ g (by linarith), hR _ (Or.inl (by constructor <;> linarith))]
      congr 1
      ring
  · intro x hx
    obtain ⟨l,r⟩ : B.b ≤ x ∧ x ≤ B.d := by grind
    rcases le_total x B.c with h|h <;> rcases le_total (B.b+B.d-x) B.c with g|g
    · rw [hmid x l h, hmid _ (by linarith) g, hL _ (Or.inl (by constructor <;> linarith))]
      congr 1
      ring
    · rw [hmid x l h, htop _ g (by linarith)]
      congr 1
      ring
    · rw [htop x h r, hmid _ (by linarith) g]
      congr 1
      ring
    · rw [htop x h r, htop _ g (by linarith), hL _ (Or.inr (by constructor <;> linarith))]
      congr 1
      ring

theorem tagged (hL : Mirror F B.a B.c) (hR : Mirror F B.b B.d)
    (hd : 0 < δ) (h₁ : Flat F δ B.a) (h₂ : Flat F δ B.b)
    (h₃ : Flat F δ B.c) (h₄ : Flat F δ B.d)
    (hbot : ∀ x, B.a ≤ x → x ≤ B.b → D x = C (x+B.u))
    (hmid : ∀ x, B.b ≤ x → x ≤ B.c → D x = C (B.refl x))
    (htop : ∀ x, B.c ≤ x → x ≤ B.d → D x = C (x+B.u'))
    (hold : Tagged F D e B.a B.d) : Tagged (B.tile F) C e B.lo B.hi := by
  have hab := B.ab
  have hbc := B.bc
  have hcd := B.cd
  have bot : Tagged (B.tile F) C e (B.a+B.u) (B.b+B.u) :=
    (hold.restrict le_rfl (show B.b ≤ B.d from hbc.trans hcd)).shift
      (v := B.v) (fun _ l r => B.lower hL h₁ h₃ (by linarith) (by linarith)) hbot
  have top : Tagged (B.tile F) C e (B.c+B.u') (B.d+B.u') :=
    (hold.restrict (show B.a ≤ B.c from hab.trans hbc) le_rfl).shift
      (v := B.v' F) (fun _ l r => B.upper hR h₂ h₄ (by linarith) (by linarith)) htop
  have h₀ : B.a+B.u ≤ B.d+B.u' := by unfold u'; linarith
  by_cases h : B.c+B.u' ≤ B.b+B.u
  · exact bot.join top h₀ h (by linarith) (by linarith)
  have mid : Tagged (B.tile F) C e (B.b+B.u) (B.c+B.u') := by
    intro x y hx hxy hy he
    have hy' := hy
    unfold u' at hy'
    have hF : F (B.refl y) = F (B.refl x) := by
      apply hold <;> try (unfold refl; linarith)
      intro t ht ht'
      unfold refl at ht ht'
      rw [hmid t (by linarith) (by linarith)]
      apply he <;> unfold refl <;> linarith
    unfold tile
    rw [hF]
  have hm := bot.join mid (by linarith) le_rfl (by linarith) (by linarith)
  rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hm
  have ht := hm.join top h₀ le_rfl (by linarith) (by linarith)
  simpa only [lo, hi, max_eq_right (show B.c+B.u' ≤ B.d+B.u' by linarith),
    max_eq_right (show B.b+B.u ≤ B.d+B.u' by linarith)] using ht
end Band

end
end PrimePolygon

namespace PrimePolygon
noncomputable section

/-- Each successive projected row meets both adjacent bands. For the
left endpoints we exclude an internal maximum, for the right a minimum. -/
structure Shape (m : ℕ) (l r : ℕ → ℝ) : Prop where
  ord : ∀ i ≤ m, l i ≤ r i
  left : ∀ n < m, l (n+1) < l n → ∀ j ≤ n, l n ≤ l j
  right : ∀ n < m, r n < r (n+1) → ∀ j ≤ n, r j ≤ r n

variable {m : ℕ} {l r : ℕ → ℝ}

theorem glue_tiles (s : Shape m l r) {δ : ℝ} (hd : 0 < δ)
    (f : ℕ → ℝ → ℝ) (mono : ∀ i < m, Monotone (f i))
    (agree : ∀ i, i+1 < m → ∀ x, l (i+1)-δ < x → x < r (i+1)+δ → f i x = f (i+1) x) :
    ∃ F : ℝ → ℝ, Monotone F ∧ ∀ i < m, ∀ x, min (l i) (l (i+1))-δ < x →
      x < max (r i) (r (i+1))+δ → F x = f i x := by
  induction m with
  | zero => exact ⟨fun _ => 0, monotone_const, fun i hi => by omega⟩
  | succ n ih =>
    have h := s.ord n (by omega)
    have hn : n < n+1 := Nat.lt_succ_self n
    by_cases n0 : n = 0
    · subst n
      exact ⟨f 0, mono 0 hn, fun i hi x _ _ => by rw [show i = 0 by omega]⟩
    have s' : Shape n l r :=
      ⟨fun i hi => s.ord i (by omega), fun i hi => s.left i (by omega),
        fun i hi => s.right i (by omega)⟩
    obtain ⟨F,hF,hprev⟩ := ih s' (fun i hi => mono i (by omega)) (fun i hi => agree i (by omega))
    have hc : ∀ x, l n-δ < x → x < r n+δ → F x = f n x := by
      intro x hx hy
      obtain ⟨i, rfl⟩ : ∃ i, n = i+1 := ⟨n-1, by omega⟩
      rw [hprev i (by omega) x (by linarith [min_le_right (l i) (l (i+1))])
        (by linarith [le_max_right (r i) (r (i+1))])]
      exact agree i hn x hx hy
    let A := if l (n+1) < l n then f n else F
    let B := if r n < r (n+1) then f n else F
    have ha : Monotone A := by unfold A; split; exact mono _ hn; exact hF
    have hb : Monotone B := by unfold B; split; exact mono _ hn; exact hF
    have he : A (l n) = B (l n) := by
      have eq := hc (l n) (by linarith) (by linarith)
      unfold A B
      split <;> split <;> first | rfl | exact eq | exact eq.symm
    refine ⟨fun x => if x < l n then A x else B x, ?_, ?_⟩
    · intro x y hxy
      dsimp only
      split <;> split
      · exact ha hxy
      · exact (ha (show x ≤ l n by linarith)).trans (he.le.trans (hb (by linarith)))
      · linarith
      · exact hb hxy
    intro i hi x hx hy
    dsimp only
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
    · refine Eq.trans ?_ (hprev i hi x hx hy)
      split
      · unfold A
        split
        next hlt =>
          have hj := s.left n hn hlt
          exact (hc x (by linarith [le_min (hj i (by omega)) (hj (i+1) (by omega))])
            (by linarith)).symm
        · rfl
      · unfold B
        split
        next hlt =>
          have hj := s.right n hn hlt
          exact (hc x (by linarith)
            (by linarith [max_le (hj i (by omega)) (hj (i+1) (by omega))])).symm
        · rfl
    · split
      · unfold A
        split
        · rfl
        next hlt =>
          rw [min_eq_left (le_of_not_gt hlt)] at hx
          exact hc x hx (by linarith)
      · unfold B
        split
        · rfl
        next hlt =>
          rw [max_eq_left (le_of_not_gt hlt)] at hy
          exact hc x (by linarith) hy

/-- Stitch colours in the original ordered decomposition. The endpoint
choices agree by the two flip identities on the transformed sides. -/
theorem glue_colours (l r : ℕ → ℝ)
    (hL : ∀ i ≤ m, l i ≤ r i) (hR : ∀ i < m, r i ≤ l (i+1))
    (row gap : ℕ → ℝ → Bool)
    (hl : ∀ i < m, row i (r i) = gap i (r i))
    (hr : ∀ i < m, row (i+1) (l (i+1)) = gap i (l (i+1))) :
    ∃ C : ℝ → Bool, (∀ i ≤ m, ∀ x, l i ≤ x → x ≤ r i → C x = row i x) ∧
      (∀ i < m, ∀ x, r i ≤ x → x ≤ l (i+1) → C x = gap i x) := by
  induction m with
  | zero =>
    refine ⟨row 0, fun i hi x _ _ => ?_, fun i hi => by omega⟩
    rw [show i = 0 by omega]
  | succ n ih =>
    obtain ⟨C,hc,hg⟩ := ih (fun i hi => hL _ (by omega)) (fun i hi => hR _ (by omega))
      (fun i hi => hl _ (by omega)) (fun i hi => hr _ (by omega))
    have hn := Nat.lt_succ_self n
    have h := hR n hn
    have hmono : ∀ i ≤ n, r i ≤ r n := by
      have aux : ∀ j ≤ n, ∀ i ≤ j, r i ≤ r j := by
        intro j
        induction j with
        | zero => intro _ i hi; rw [show i = 0 by omega]
        | succ j ih =>
          intro hj i hi
          rcases Nat.lt_or_eq_of_le hi with hi|rfl
          · exact (ih (by omega) i (by omega)).trans
              ((hR j (by omega)).trans (hL _ (by omega)))
          · exact le_rfl
      exact aux n le_rfl
    let D := fun x => if x ≤ r n then C x else if x ≤ l (n+1) then gap n x else row (n+1) x
    have mid (x : ℝ) (hx : r n ≤ x) (hy : x ≤ l (n+1)) : D x = gap n x := by
      unfold D
      rw [if_pos hy]
      split
      · rw [show x = r n by linarith, hc n le_rfl _ (hL n hn.le) le_rfl, hl n hn]
      · rfl
    refine ⟨D, ?_, ?_⟩
    · intro i hi x hx hy
      rcases Nat.lt_or_eq_of_le hi with hi|rfl
      · exact (if_pos (hy.trans (hmono i (by omega)))).trans (hc i (by omega) x hx hy)
      rcases eq_or_lt_of_le hx with rfl|hx
      · exact (mid _ h le_rfl).trans (hr n hn).symm
      · unfold D
        rw [if_neg (by linarith), if_neg (by linarith)]
    · intro i hi x hx hy
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
      · have hxy := hy.trans ((hL (i+1) (by omega)).trans (hmono (i+1) hi))
        exact (if_pos hxy).trans (hg i hi x hx hy)
      exact mid x hx hy

end
end PrimePolygon

namespace PrimePolygon
noncomputable section

def Rails (m : ℕ) (l r : ℕ → ℝ) (P : ℝ → ℝ → Prop) : Prop :=
  P (l 0) (r 0) ∧ (∀ i, i < m → P (l i) (l (i+1))) ∧
    (∀ i, i < m → P (r i) (r (i+1)))

def mark (F : ℝ → ℝ) (C : ℝ → Bool) (e : Bool) (a b : ℝ) : Prop :=
  Tagged F C e (min a b) (max a b)

structure Layer (m : ℕ) (l r u v : ℕ → ℝ) (F : ℝ → ℝ) (δ : ℝ) : Prop where
  pos : 0 < m
  width : 0 < δ
  ord : ∀ i ≤ m, l i ≤ r i
  sep : ∀ i < m, r i ≤ l (i+1)
  su : ∀ i < m, u (i+1) = u i - (r i-l i) - (r (i+1)-l (i+1))
  sv : ∀ i < m, v (i+1) = v i - (F (r i)-F (l i)) - (F (r (i+1))-F (l (i+1)))
  mono : Monotone F
  symm : Rails m l r (Mirror F)
  fl : ∀ i ≤ m, Flat F δ (l i)
  fr : ∀ i ≤ m, Flat F δ (r i)
  shape : Shape m (l+u) (r+u)

namespace Layer

variable {m : ℕ} {l r u v : ℕ → ℝ} {δ : ℝ} {F G : ℝ → ℝ}
variable (H : Layer m l r u v F δ)

def band (i : ℕ) (hi : i < m) : Band :=
  ⟨l i,r i,l (i+1),r (i+1),u i,v i,H.ord i hi.le,H.sep i hi,H.ord _ hi⟩


-- A patch viewed in the original coordinates agrees on the whole row,
-- including the two small extensions needed for clearance.
include H in
theorem lower (i : ℕ) (hi : i < m) {x : ℝ}
    (a : l i+u i-δ < x) (b : x < r i+u i+δ) :
    F (l i)+F (l (i+1))+v i-F (l i+l (i+1)+u i-x) = F (x-u i)+v i :=
  (H.band i hi).lower (H.symm.2.1 i hi) (H.fl i hi.le) (H.fl _ hi) a b

include H in
theorem upper (i : ℕ) (hi : i < m) {x : ℝ}
    (a : l (i+1)+u (i+1)-δ < x) (b : x < r (i+1)+u (i+1)+δ) :
    F (l i)+F (l (i+1))+v i-F (l i+l (i+1)+u i-x) = F (x-u (i+1))+v (i+1) := by
  rw [H.su i hi] at a b
  rw [H.su i hi, H.sv i hi]
  exact (H.band i hi).upper (H.symm.2.2 i hi) (H.fr i hi.le) (H.fr _ hi) a b

def Glued (m : ℕ) (l r u v : ℕ → ℝ) (F G : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∀ i < m, ∀ x, min (l i+u i) (l (i+1)+u (i+1))-δ < x →
    x < max (r i+u i) (r (i+1)+u (i+1))+δ →
    G x = F (l i)+F (l (i+1))+v i-F (l i+l (i+1)+u i-x)

include H in
theorem glue : ∃ G, Monotone G ∧ Glued m l r u v F G δ := by
  apply glue_tiles H.shape H.width
    (fun i x => F (l i)+F (l (i+1))+v i-F (l i+l (i+1)+u i-x))
  · intro i hi
    exact (H.band i hi).mono H.mono
  intro i hi x hx hy
  exact (H.upper i (by omega) hx hy).trans (H.lower (i+1) hi hx hy).symm

variable (hg : Glued m l r u v F G δ)

include H hg in
theorem row (i : ℕ) (hi : i ≤ m) {x : ℝ}
    (a : l i+u i-δ < x) (b : x < r i+u i+δ) :
    G x = F (x-u i)+v i := by
  rcases lt_or_eq_of_le hi with h|h
  · exact (hg i h x
      (by linarith [min_le_left (l i+u i) (l (i+1)+u (i+1))])
      (by linarith [le_max_left (r i+u i) (r (i+1)+u (i+1))])).trans (H.lower i h a b)
  · have hpos := H.pos
    obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
    exact (hg j hi x
      (by linarith [min_le_right (l j+u j) (l (j+1)+u (j+1))])
      (by linarith [le_max_right (r j+u j) (r (j+1)+u (j+1))])).trans (H.upper j hi a b)

include H hg in
theorem ends (i : ℕ) (hi : i ≤ m) :
    (G (l i+u i) = F (l i)+v i ∧ G (r i+u i) = F (r i)+v i) ∧
    Flat G δ (l i+u i) ∧ Flat G δ (r i+u i) := by
  have h := H.ord i hi
  have hd := H.width
  have hl : G (l i+u i) = F (l i)+v i := by
    rw [H.row hg i hi (by linarith) (by linarith), add_sub_cancel_right]
  have hr : G (r i+u i) = F (r i)+v i := by
    rw [H.row hg i hi (by linarith) (by linarith), add_sub_cancel_right]
  refine ⟨⟨hl,hr⟩, ?_, ?_⟩
  · intro x hx
    rw [abs_lt] at hx
    rw [hl, H.row hg i hi (by linarith) (by linarith),
      H.fl i hi _ (abs_lt.mpr (by constructor <;> linarith))]
  · intro x hx
    rw [abs_lt] at hx
    rw [hr, H.row hg i hi (by linarith) (by linarith),
      H.fr i hi _ (abs_lt.mpr (by constructor <;> linarith))]

include H hg in
theorem bandEq (i : ℕ) (hi : i < m) :
    ∀ x, (H.band i hi).lo ≤ x → x ≤ (H.band i hi).hi → G x = (H.band i hi).tile F x := by
  intro x hx hy
  change min (l i+u i) (l (i+1)+(H.band i hi).u') ≤ x at hx
  change x ≤ max (r i+u i) (r (i+1)+(H.band i hi).u') at hy
  have hu : (H.band i hi).u' = u (i+1) := (H.su i hi).symm
  rw [hu] at hx hy
  exact hg i hi x (by linarith [H.width]) (by linarith [H.width])

end Layer
end
end PrimePolygon

namespace PrimePolygon
noncomputable section

variable {m : ℕ} {l r u v : ℕ → ℝ} {δ a b c d : ℝ} {F G : ℝ → ℝ}

theorem Mirror.change (h : Mirror F a b) (ha : c ≤ a ∧ a ≤ d) (hb : c ≤ b ∧ b ≤ d)
    (he : ∀ x, c ≤ x → x ≤ d → G x = F x) : Mirror G a b := by
  intro x hx
  rw [he a ha.1 ha.2, he b hb.1 hb.2, he x (by grind) (by grind),
    he (a+b-x) (by grind) (by grind)]
  exact h x hx

theorem Mirror.shift (h : Mirror F a b) (hab : a ≤ b) {t k : ℝ}
    (he : ∀ x, a+t ≤ x → x ≤ b+t → G x = F (x-t)+k) : Mirror G (a+t) (b+t) := by
  intro x hx
  rw [he _ (by grind) (by grind), he _ (by grind) (by grind),
    he _ (by grind) (by grind), he _ (by grind) (by grind)]
  rw [add_sub_cancel_right, add_sub_cancel_right,
    show a+t+(b+t)-x-t = a+b-(x-t) by ring]
  linarith [h (x-t) (Or.inl (by constructor <;> grind))]

namespace Layer
variable (H : Layer m l r u v F δ) (hg : Glued m l r u v F G δ)

include H hg in
theorem mirrors : Rails m (l+u) (r+u) (Mirror G) := by
  have hd := H.width
  have part (i : ℕ) (hi : i < m) :
      Mirror G (l i+u i) (l (i+1)+u (i+1)) ∧
      Mirror G (r i+u i) (r (i+1)+u (i+1)) := by
    have hl := H.ord i hi.le
    have hr := H.ord (i+1) hi
    have eq := H.bandEq hg i hi
    have h := (H.band i hi).mirrors (H.symm.2.1 i hi) (H.symm.2.2 i hi)
    have hu : (H.band i hi).u' = u (i+1) := (H.su i hi).symm
    unfold Band.lo Band.hi at eq
    rw [hu] at eq h
    dsimp only [band] at eq h
    exact ⟨h.1.change (by grind) (by grind) eq,h.2.change (by grind) (by grind) eq⟩
  refine ⟨?_, fun i hi => (part i hi).1, fun i hi => (part i hi).2⟩
  exact H.symm.1.shift (H.ord 0 (by omega)) (t := u 0) (k := v 0)
    (fun _ hx hy => H.row hg 0 (by omega) (by linarith) (by linarith))

include H hg in
theorem colors
    (hc : ∀ D, Rails m l r (Shade D) → ∃ e, Rails m l r (mark F D e))
    (C : ℝ → Bool) (hC : Rails m (l+u) (r+u) (Shade C)) :
    ∃ e, Rails m (l+u) (r+u) (mark G C e) := by
  have hr (i : ℕ) (hi : i < m) := hC.2.2 i hi
  have hl (i : ℕ) (hi : i < m) := hC.2.1 i hi
  simp only [Pi.add_apply] at hr hl
  let gap := fun i x => C (l i+l (i+1)+u i-x)
  obtain ⟨D,hrow,hgap⟩ := glue_colours l r H.ord H.sep (fun i x => C (x+u i)) gap
    (by
      intro i hi
      have h := hr i hi
      unfold gap
      rw [h _ (by grind), H.su i hi]
      congr 1
      ring)
    (by
      intro i hi
      have h := hl i hi
      unfold gap
      rw [h _ (by grind)]
      congr 1
      ring)
  have htop (i : ℕ) (hi : i < m) : ∀ x, l (i+1) ≤ x → x ≤ r (i+1) →
      D x = C (x+(H.band i hi).u') := by
    intro x hx hy
    rw [hrow _ hi _ hx hy, show (H.band i hi).u' = u (i+1) from (H.su i hi).symm]
  have part (i : ℕ) (hi : i < m) : Shade D (l i) (l (i+1)) ∧ Shade D (r i) (r (i+1)) := by
    have hu : (H.band i hi).u' = u (i+1) := (H.su i hi).symm
    exact (H.band i hi).colors (by rw [hu]; exact hl i hi) (by rw [hu]; exact hr i hi)
      (hrow i hi.le) (hgap i hi) (htop i hi)
  have h0 : Shade D (l 0) (r 0) := by
    intro t ht
    have h := H.ord 0 (by omega)
    have z := hC.1
    simp only [Pi.add_apply] at z
    rw [hrow 0 (by omega) t (by grind) (by grind),
      hrow 0 (by omega) _ (by grind) (by grind), z _ (by grind)]
    congr 1
    ring
  obtain ⟨e,he⟩ := hc D ⟨h0, fun i hi => (part i hi).1, fun i hi => (part i hi).2⟩
  refine ⟨e, ?_⟩
  have hd := H.width
  have hall (i : ℕ) (hi : i < m) :
      mark G C e (l i+u i) (l (i+1)+u (i+1)) ∧
      mark G C e (r i+u i) (r (i+1)+u (i+1)) := by
    have hab := H.ord i hi.le
    have hbc := H.sep i hi
    have hcd := H.ord (i+1) hi
    have h₁ := he.2.1 i hi
    have h₂ := he.2.2 i hi
    unfold mark at h₁ h₂
    rw [min_eq_left (hab.trans hbc), max_eq_right (hab.trans hbc)] at h₁
    rw [min_eq_left (hbc.trans hcd), max_eq_right (hbc.trans hcd)] at h₂
    have hboth := h₁.join h₂ (by linarith) hbc (hab.trans hbc) (hbc.trans hcd)
    rw [min_eq_left hab, max_eq_right hcd] at hboth
    have h := ((H.band i hi).tagged (H.symm.2.1 i hi) (H.symm.2.2 i hi)
      hd (H.fl i hi.le) (H.fr i hi.le) (H.fl (i+1) hi) (H.fr (i+1) hi)
      (hrow i hi.le) (hgap i hi) (htop i hi) hboth).change (H.bandEq hg i hi)
    unfold Band.lo Band.hi at h
    rw [show (H.band i hi).u' = u (i+1) from (H.su i hi).symm] at h
    dsimp only [band] at h
    exact ⟨h.restrict le_rfl (by grind), h.restrict (by grind) le_rfl⟩
  refine ⟨?_, fun i hi => (hall i hi).1, fun i hi => (hall i hi).2⟩
  have H₀ := H.ord 0 (by omega)
  have h := he.1
  unfold mark at h ⊢
  rw [min_eq_left H₀, max_eq_right H₀] at h
  simp only [Pi.add_apply, min_eq_left (add_le_add_left H₀ (u 0)),
    max_eq_right (add_le_add_left H₀ (u 0))]
  exact h.shift (u := u 0) (v := v 0)
    (fun x hx hy => H.row hg 0 (by omega) (by linarith) (by linarith)) (hrow 0 (by omega))

end Layer
end
end PrimePolygon

namespace PrimePolygon
open Complex
noncomputable section

def vx (p i : ℕ) : ℝ := Real.sin ((2 * (i:ℝ) + 1) * (Real.pi / p))
def vy (p i : ℕ) : ℝ := -Real.cos ((2 * (i:ℝ) + 1) * (Real.pi / p))
def vert (p i : ℕ) : ℂ := vx p i + vy p i * I
def trans (w z : ℂ) : ℝ := w.re * z.im - w.im * z.re
def lev (p : ℕ) (w : ℂ) (i : ℕ) : ℝ := trans w (vert p i)
def lft (p : ℕ) (w : ℂ) (i : ℕ) : ℝ := w.re * vy p i - w.im * vx p i
def rgt (p : ℕ) (w : ℂ) (i : ℕ) : ℝ := w.re * vy p i + w.im * vx p i
def shear (p : ℕ) (w : ℂ) : ℂ :=
  w - (↑(2 * Real.cos (Real.pi / p) / Real.sin (Real.pi / p) * w.im) : ℂ)
def circ (p j : ℕ) : ℝ := 4 * Real.cos (Real.pi / p) * Real.sin (2 * j * (Real.pi / p))
def rise (p j : ℕ) : ℝ := 2 * Real.sin (Real.pi / p) * Real.sin (2 * j * (Real.pi / p))

/-- A property of all the sides, with no preferred orientation. -/
def OnSides (p : ℕ) (w : ℂ) (P : ℝ → ℝ → Prop) : Prop :=
  ∀ i, i < p → P (lev p w i) (lev p w (i+1))

def Linked (F : ℝ → ℝ) (C : ℝ → Bool) (e : Bool) (a b : ℝ) : Prop :=
  Tagged F C e (min a b) (max a b)

def moment (p : ℕ) (w : ℂ) (F : ℝ → ℝ) : ℂ :=
  ∑ i ∈ Finset.range p, ((F (lev p w (i+1)) - F (lev p w i) : ℝ) : ℂ) *
    (vert p i + vert p (i+1))

structure Record (p : ℕ) (δ : ℝ) (w : ℂ) (F : ℝ → ℝ) : Prop where
  mono : Monotone F
  flat : ∀ i, i ≤ p → Flat F δ (lev p w i)
  integral : ∀ i, i ≤ p → ∃ z : ℤ, F (lev p w i) = z
  symm : OnSides p w (Mirror F)
  color : ∀ C, OnSides p w (Shade C) → ∃ e, OnSides p w (Linked F C e)
  value : moment p w F = w
end
end PrimePolygon

namespace PrimePolygon

open Complex
noncomputable section

variable {p m : ℕ} {w : ℂ} {F G : ℝ → ℝ} {δ : ℝ}

theorem vert_period (hp : 0 < p) : vert p p = vert p 0 := by
  have h₀ : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have h : (2 * (p : ℝ) + 1) * (Real.pi/p) = Real.pi/p + 2 * Real.pi := by
    field_simp
    ring
  simp [vert,vx,vy,h,Real.sin_add_two_pi,Real.cos_add_two_pi]

theorem vx_top (he : p = 2*m+1) : vx p m = 0 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have h : 2 * (m : ℝ) + 1 = p := by exact_mod_cast he.symm
  rw [vx,h, mul_div_cancel₀ _ hp, Real.sin_pi]

theorem lev_lft (p : ℕ) (w : ℂ) (i : ℕ) : lev p w i = lft p w i := by
  simp [lev,trans,vert,lft]

theorem vert_flip (he : p = 2*m+1) (i : ℕ) (hi : i ≤ m) :
    vx p (2*m-i) = -vx p i ∧ vy p (2*m-i) = vy p i := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hm : (p : ℝ) = 2 * m + 1 := by exact_mod_cast he
  have hh : (2 * ((2*m-i : ℕ) : ℝ) + 1) * (Real.pi/p) =
      2 * Real.pi - (2 * (i : ℝ) + 1) * (Real.pi / p) := by
    rw [Nat.cast_sub (by omega : i ≤ 2*m)]
    push_cast
    field_simp
    rw [hm]
    ring
  simp only [vx,vy,hh,Real.sin_two_pi_sub,Real.cos_two_pi_sub,and_self]

theorem lev_rgt (he : p = 2*m+1) (w : ℂ) (i : ℕ) (hi : i ≤ m) :
    lev p w (2*m-i) = rgt p w i := by
  obtain ⟨hx,hy⟩ := vert_flip he i hi
  rw [lev_lft, lft, rgt, hx, hy]
  ring

theorem onSides_iff (he : p = 2*m+1) {P : ℝ → ℝ → Prop}
    (hs : ∀ a b, P a b → P b a) :
    OnSides p w P ↔ P (lft p w 0) (rgt p w 0) ∧
      (∀ i, i < m → P (lft p w i) (lft p w (i+1))) ∧
      (∀ i, i < m → P (rgt p w i) (rgt p w (i+1))) := by
  have hp : 0 < p := by omega
  have h₀ : lev p w p = lev p w 0 := by simp only [lev,vert_period hp]
  have hlast : lev p w (2*m) = rgt p w 0 := by simpa using lev_rgt he w 0 (by omega)
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have h' := h (2*m) (by omega)
      rw [hlast, ← he, h₀, lev_lft] at h'
      exact hs _ _ h'
    · intro i hi
      simpa only [lev_lft] using h i (by omega)
    · intro i hi
      have h' := h (2*m-(i+1)) (by omega)
      rw [show 2*m-(i+1)+1 = 2*m-i by omega,lev_rgt he w (i+1) hi,
        lev_rgt he w i hi.le] at h'
      exact hs _ _ h'
  · rintro ⟨h₀',hL,hR⟩ i hi
    by_cases hl : i < m
    · simpa only [lev_lft] using hL i hl
    by_cases htop : i = 2*m
    · rw [htop, hlast, ← he, h₀,lev_lft]
      exact hs _ _ h₀'
    let k := 2*m-(i+1)
    have hk : k < m := by unfold k; omega
    have h1 : lev p w i = rgt p w (k+1) := by
      rw [← lev_rgt he w (k+1) hk, show 2*m-(k+1) = i by unfold k; omega]
    have h2 : lev p w (i+1) = rgt p w k := by
      rw [← lev_rgt he w k hk.le, show 2*m-k = i+1 by unfold k; omega]
    rw [h1,h2]
    exact hs _ _ (hR k hk)

end
end PrimePolygon

namespace PrimePolygon

open Complex
noncomputable section

variable {p m : ℕ} {w : ℂ} {F G : ℝ → ℝ} {δ : ℝ}

namespace Moments

open Finset

lemma splitSum (he : p = 2*m+1) (f : ℕ → ℂ) :
    (∑ i ∈ range p, f i) =
      (∑ i ∈ range m, (f i + f (2*m-(i+1)))) + f (2*m) := by
  rw [he, sum_range_succ, sum_add_distrib]
  congr 1
  conv_lhs => rw [two_mul, sum_range_add]
  congr 1
  rw [← sum_range_reflect (fun i => f (m+i))]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [show m+(m-1-i) = 2*m-(i+1) by omega]

def spread (p : ℕ) (w : ℂ) (F : ℝ → ℝ) (i : ℕ) :=
  F (rgt p w i) - F (lft p w i)

def xPart (p : ℕ) (w : ℂ) (F : ℝ → ℝ) (i : ℕ) :=
  (F (lft p w (i+1)) - F (lft p w i) + (F (rgt p w (i+1)) - F (rgt p w i))) *
    (vx p i + vx p (i+1))

def yPart (p : ℕ) (w : ℂ) (F : ℝ → ℝ) (i : ℕ) :=
  (spread p w F i - spread p w F (i+1)) * (vy p i + vy p (i+1))

def side (p : ℕ) (w : ℂ) (F : ℝ → ℝ) (i : ℕ) : ℂ :=
  ((F (lev p w (i+1)) - F (lev p w i) : ℝ) : ℂ) * (vert p i + vert p (i+1))

lemma paired (he : p = 2*m+1) {i : ℕ} (hi : i < m) :
    side p w F i + side p w F (2*m-(i+1)) =
      (xPart p w F i : ℂ) + (yPart p w F i : ℂ) * I := by
  obtain ⟨hx,hy⟩ := vert_flip he i hi.le
  obtain ⟨hx',hy'⟩ := vert_flip he (i+1) hi
  unfold side
  rw [show 2*m-(i+1)+1 = 2*m-i by omega, lev_rgt he w i hi.le, lev_rgt he w (i+1) hi]
  simp only [lev_lft,vert,hx,hy,hx',hy',xPart,yPart,spread]
  push_cast
  ring

lemma bottom (he : p = 2*m+1) :
    side p w F (2*m) = -2 * (spread p w F 0 : ℂ) * vy p 0 * I := by
  have hp : 0 < p := by omega
  have hv : vert p (2*m) = -(vx p 0 : ℂ) + vy p 0 * I := by
    have h := vert_flip he 0 (by omega)
    simpa [vert] using congrArg₂ (fun x y : ℝ => (x : ℂ) + y * I) h.1 h.2
  have hl : lev p w (2*m) = rgt p w 0 := by simpa using lev_rgt he w 0 (by omega)
  have hp' : lev p w p = lev p w 0 := by simp only [lev, vert_period hp]
  rw [side,hl,hv,← he,hp',vert_period hp,lev_lft,vert,spread]
  push_cast
  ring

lemma row_components (he : p = 2*m+1) (w : ℂ) (F : ℝ → ℝ) :
    (moment p w F).re = (∑ i ∈ range m, xPart p w F i) ∧
    (moment p w F).im = (∑ i ∈ range m, yPart p w F i) -
      2 * spread p w F 0 * vy p 0 := by
  have ha : moment p w F =
      (∑ i ∈ range m, ((xPart p w F i : ℂ) + (yPart p w F i : ℂ) * I)) +
        (-2 * (spread p w F 0 : ℂ) * vy p 0 * I) := by
    change (∑ i ∈ range p, side p w F i) = _
    rw [splitSum he, bottom he]
    exact congrArg (· + _) (sum_congr rfl fun i hi => paired he (mem_range.mp hi))
  rw [ha]
  simp [Complex.re_sum, Complex.im_sum, sub_eq_add_neg]

/-- Both chord endpoints occur at angles offset by one half-angle from the side normal. -/
lemma bands (p i : ℕ) :
    vx p i + vx p (i+1) =
      2 * Real.cos (Real.pi/p) * Real.sin (2 * ((i+1 : ℕ) : ℝ) * (Real.pi/p)) ∧
    vy p (i+1) - vy p i = rise p (i+1) := by
  let a := Real.pi / p
  let b := 2 * ((i+1 : ℕ) : ℝ) * a
  have hi : (2 * (i : ℝ) + 1) * a = b-a := by dsimp [b]; push_cast; ring
  have hi' : (2 * ((i+1 : ℕ) : ℝ) + 1) * a = b+a := by dsimp [b]; ring
  dsimp only [a] at hi hi'
  unfold vx vy rise
  rw [hi,hi',Real.sin_sub,Real.sin_add,Real.cos_sub,Real.cos_add]
  dsimp only [b,a]
  constructor <;> ring

lemma rise_pos (he : p = 2*m+1) {j : ℕ} (hj : 0 < j) (hj' : j ≤ m) :
    0 < rise p j := by
  have hp : 0 < p := by omega
  have hpp : 1 < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have ha : Real.pi/p < Real.pi := div_lt_self Real.pi_pos hpp
  have hb : 2 * (j : ℝ) * (Real.pi/p) < Real.pi := by
    have h2 : 2 * (j : ℝ) < p := by exact_mod_cast (show 2*j < p by omega)
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left h2 Real.pi_pos]
  exact mul_pos (mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (by positivity) ha))
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) hb)

end Moments

end
end PrimePolygon

namespace PrimePolygon

open Complex
noncomputable section

variable {p m : ℕ} {w : ℂ} {F G : ℝ → ℝ} {δ : ℝ}

open Moments Finset

private lemma chord_cot (he : p = 2*m+1) (hm : 0 < m) (i : ℕ) :
    vx p i + vx p (i+1) = Real.cos (Real.pi/p) / Real.sin (Real.pi/p) *
      (vy p (i+1) - vy p i) := by
  have hp : 0 < p := by omega
  have hp' : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have ha : 0 < Real.sin (Real.pi/p) := Real.sin_pos_of_pos_of_lt_pi
    (by positivity) (div_lt_self Real.pi_pos hp')
  rw [(bands p i).1,(bands p i).2,rise]
  field_simp

theorem moment_shear (he : p = 2*m+1) (hm : 0 < m)
    (V : ℕ → ℝ) (h : moment p w F = w) (_h0 : V 0 = 0)
    (hs : ∀ i, i < m → V (i+1) = V i - (F (rgt p w i) - F (lft p w i)) -
      (F (rgt p w (i+1)) - F (lft p w (i+1))))
    (hG : ∀ i, i ≤ m →
      G (lft p (shear p w) i) = F (lft p w i) + V i ∧
      G (rgt p (shear p w) i) = F (rgt p w i) + V i) :
    moment p (shear p w) G = shear p w := by
  let k := 2 * Real.cos (Real.pi / p) / Real.sin (Real.pi / p)
  let E : ℕ → ℝ := fun i => 2 * k * spread p w F i * vy p i
  have hD (i : ℕ) (hi : i ≤ m) : spread p (shear p w) G i = spread p w F i := by
    rw [spread, spread, (hG i hi).1, (hG i hi).2]
    ring
  have hx (i : ℕ) (hi : i < m) :
      xPart p (shear p w) G i =
      xPart p w F i - k * yPart p w F i - (E (i+1) - E i) := by
    rw [xPart,xPart,(hG (i+1) hi).1,(hG (i+1) hi).2,(hG i hi.le).1,(hG i hi.le).2,
      hs i hi, chord_cot he hm i]
    dsimp only [k,E,yPart,spread]
    ring
  have hy (i : ℕ) (hi : i < m) : yPart p (shear p w) G i = yPart p w F i := by
    rw [yPart,yPart,hD i hi.le,hD (i+1) hi]
  have hxsum : (∑ i ∈ range m, xPart p (shear p w) G i) =
      (∑ i ∈ range m, xPart p w F i) - k * (∑ i ∈ range m, yPart p w F i) - (E m - E 0) := by
    rw [← Finset.sum_range_sub E, Finset.mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i hi => hx i (mem_range.mp hi)
  have hySum : (∑ i ∈ range m, yPart p (shear p w) G i) =
      ∑ i ∈ range m, yPart p w F i :=
    sum_congr rfl fun i hi => hy i (mem_range.mp hi)
  obtain ⟨hx₀,hy₀⟩ := row_components he w F
  obtain ⟨hx₁,hy₁⟩ := row_components he (shear p w) G
  rw [h] at hx₀ hy₀
  have ht : E m = 0 := by simp [E,spread,rgt,lft,vx_top he]
  have hb : E 0 = 2 * k * spread p w F 0 * vy p 0 := by
    rfl
  apply Complex.ext
  · rw [hx₁,hxsum,ht,hb,← hx₀]
    change _ = (w - ((k * w.im : ℝ) : ℂ)).re
    rw [Complex.sub_re, Complex.ofReal_re]
    linear_combination k * hy₀
  · rw [hy₁,hySum,hD _ (Nat.zero_le _)]
    simp only [shear,Complex.sub_im,Complex.ofReal_im,sub_zero]
    exact hy₀.symm

namespace Horizontal

variable {a : ℕ → ℝ}

lemma gap_bound {i : ℕ} (h : a i < a (i+1))
    (hf : Flat F δ (a i)) (hg : Flat F δ (a (i+1))) (hj : F (a i) ≠ F (a (i+1))) :
    2 * δ ≤ a (i+1) - a i := by
  by_contra! hx
  let t := (a i + a (i+1))/2
  have h₁ := hf t (abs_lt.mpr (by unfold t; constructor <;> linarith))
  have h₂ := hg t (abs_lt.mpr (by unfold t; constructor <;> linarith))
  exact hj (h₁.symm.trans h₂)

/-- Two disjoint gaps with variation would force incompatible colors. -/
lemma unique_gap (hstep : ∀ i, i < m → a i < a (i+1))
    (hflat : ∀ i, i ≤ m → Flat F δ (a i)) (hδ : 0 < δ)
    (ht : ∀ C, (∀ i, i < m → Shade C (a i) (a (i+1))) →
      ∃ e, ∀ i, i < m → Tagged F C e (a i) (a (i+1)))
    {j : ℕ} (hj : j < m) (hne : F (a j) ≠ F (a (j+1))) :
    ∀ i, i < m → i ≠ j → F (a i) = F (a (i+1)) := by
  let C : ℝ → Bool := fun t => decide (a j < t ∧ t < a (j+1))
  have hmono (u v : ℕ) (hu : u ≤ v) (hv : v ≤ m) : a u ≤ a v := by
    induction v, hu using Nat.le_induction with
    | base => exact le_rfl
    | succ v huv ih => exact (ih (by omega)).trans (hstep v hv).le
  have out (i : ℕ) (hi : i < m) (hne' : i ≠ j)
      (t : ℝ) (hl : a i ≤ t) (hr : t ≤ a (i+1)) : C t = false := by
    simp only [C,decide_eq_false_iff_not]
    intro hx
    rcases lt_or_gt_of_ne hne' with huv | huv
    · exact hx.1.not_ge (hr.trans (hmono (i+1) j huv hj.le))
    · exact hx.2.not_ge ((hmono (j+1) i huv hi.le).trans hl)
  have shade : ∀ i, i < m → Shade C (a i) (a (i+1)) := by
    intro i hi t ht'
    have ha := hstep i hi
    have hl : a i ≤ t ∧ t ≤ a (i+1) := ht'.resolve_right (by rintro ⟨_,_⟩; linarith)
    by_cases hij : i = j
    · subst i
      have heq : (a j < t ∧ t < a (j+1)) ↔
          (a j < a j + a (j+1) - t ∧ a j + a (j+1) - t < a (j+1)) := by
        constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
      simp only [C, ← heq]
    · rw [out i hi hij t hl.1 hl.2, out i hi hij _ (by linarith) (by linarith)]
  obtain ⟨e,he⟩ := ht C shade
  have htrue : e = true := by
    cases e with
    | true => rfl
    | false =>
      have hgap := gap_bound (hstep j hj) (hflat j hj.le) (hflat _ hj) hne
      let x := a j + δ/2
      let y := a (j+1) - δ/2
      have hx := hflat j hj.le x (abs_lt.mpr (by unfold x; constructor <;> linarith))
      have hy := hflat _ hj y (abs_lt.mpr (by unfold y; constructor <;> linarith))
      have heq := he j hj x y (by unfold x; linarith)
        (by unfold x y; linarith) (by unfold y; linarith) (by
          intro z hz hz'
          have h₁ : a j < z := by unfold x at hz; linarith
          have h₂ : z < a (j+1) := by unfold y at hz'; linarith
          simp [C,h₁,h₂])
      exact (hne (hx.symm.trans (heq.trans hy))).elim
  intro i hi hij
  refine he i hi _ _ le_rfl (hstep i hi).le le_rfl ?_
  intro z hl hr
  rw [out i hi hij z hl hr, htrue]
  decide

end Horizontal

theorem horizontal (he : p = 2*m+1) (hm : 0 < m)
    (h : Record p δ w F) (hδ : 0 < δ) (him : w.im = 0) (hre : 0 < w.re) :
    ∃ j q : ℕ, 0 < j ∧ j ≤ m ∧ 0 < q ∧ w.re = q * circ p j ∧
      2 * δ ≤ w.re * rise p j := by
  have _npos : 0 < m := hm
  let a := lft p w
  have same (i : ℕ) : rgt p w i = a i := by simp [a,rgt,lft,him]
  have hd (i : ℕ) : a (i+1) - a i = w.re * rise p (i+1) := by
    simp [a,lft,him,← (bands p i).2,mul_sub]
  have hstep (i : ℕ) (hi : i < m) : a i < a (i+1) :=
    sub_pos.mp ((hd i).symm ▸ mul_pos hre (rise_pos he (by omega) hi))
  have hflat (i : ℕ) (hi : i ≤ m) : Flat F δ (a i) := by
    simpa only [lev_lft] using h.flat i (by omega)
  have hint (i : ℕ) (hi : i ≤ m) : ∃ z : ℤ, F (a i) = z := by
    simpa only [lev_lft] using h.integral i (by omega)
  have ht : ∀ C, (∀ i, i < m → Shade C (a i) (a (i+1))) →
      ∃ e, ∀ i, i < m → Tagged F C e (a i) (a (i+1)) := by
    intro C hc
    have hC : OnSides p w (Shade C) := by
      apply (onSides_iff he (fun _ _ h' => Shade.symm h')).mpr
      refine ⟨?_, hc, ?_⟩
      · rw [same]
        intro t ht
        change (a 0 ≤ t ∧ t ≤ a 0) ∨ (a 0 ≤ t ∧ t ≤ a 0) at ht
        have hz := ht.elim id id
        rw [show lft p w 0 + a 0 - t = t by change a 0 + a 0 - t = t; linarith]
      · intro i hi
        rw [same,same]
        exact hc i hi
    obtain ⟨e,he'⟩ := h.color C hC
    refine ⟨e, ?_⟩
    intro i hi
    have hlink := he' i (by omega)
    rw [Linked, lev_lft,lev_lft,min_eq_left (hstep i hi).le,max_eq_right (hstep i hi).le] at hlink
    exact hlink
  have hx := (row_components he w F).1
  rw [h.value] at hx
  have term (i : ℕ) :
      xPart p w F i = (F (a (i+1)) - F (a i)) * circ p (i+1) := by
    rw [xPart, same,same,(bands p i).1,circ]
    dsimp only [a]
    ring
  obtain ⟨j,hj,hne⟩ : ∃ j, j < m ∧ F (a j) ≠ F (a (j+1)) := by
    by_contra! hall
    have hzero : w.re = 0 := by
      rw [hx]
      exact sum_eq_zero fun i hi => by rw [term,hall i (mem_range.mp hi),sub_self,zero_mul]
    exact hre.ne' hzero
  have huniq := Horizontal.unique_gap hstep hflat hδ ht hj hne
  have hval : w.re = (F (a (j+1)) - F (a j)) * circ p (j+1) := by
    rw [hx, sum_eq_single_of_mem j (mem_range.mpr hj),term]
    intro i hi hne'
    rw [term,huniq i (mem_range.mp hi) hne',sub_self,zero_mul]
  have hjump := lt_of_le_of_ne (h.mono (hstep j hj).le) hne
  obtain ⟨z,hz⟩ := hint j hj.le
  obtain ⟨z',hz'⟩ := hint _ hj
  have hzpos : 0 < z' - z := by
    apply sub_pos.mpr
    exact_mod_cast (show (z : ℝ) < z' by simpa only [hz,hz'] using hjump)
  refine ⟨j+1,(z'-z).toNat,by omega,hj,by omega,?_,?_⟩
  · have hcast : ((z'-z).toNat : ℝ) = (z':ℝ) - z := by
      rw [← Int.cast_sub, ← Int.cast_natCast, Int.toNat_of_nonneg hzpos.le]
    rw [hval,hz',hz,hcast]
  · rw [← hd]
    exact Horizontal.gap_bound (hstep j hj) (hflat _ hj.le) (hflat _ hj) hne

end
end PrimePolygon

namespace PrimePolygon
open Complex Real
noncomputable section

variable {p m i j : ℕ} {w : ℂ}

lemma anglePos (hp : 3 ≤ p) : 0 < Real.sin (π / p) := by
  have h : (1:ℝ) < p := by exact_mod_cast show 1 < p by omega
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self Real.pi_pos h)

lemma posSine (he : p = 2*m+1) (hi : i < m) :
    0 < Real.sin (2 * ((i+1:ℕ) : ℝ) * (π / p)) := by
  have hp : 0 < p := by omega
  have hi' : 2 * ((i+1:ℕ) : ℝ) < p := by exact_mod_cast show 2*(i+1) < p by omega
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  nlinarith [mul_lt_mul_of_pos_left hi' Real.pi_pos]

lemma vx_nonneg (he : p = 2*m+1) (hi : i ≤ m) : 0 ≤ vx p i := by
  have hp : 0 < p := by omega
  have hi' : 2 * (i : ℝ) + 1 ≤ p := by exact_mod_cast show 2*i+1 ≤ p by omega
  unfold vx
  apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hi' Real.pi_pos.le]

lemma rowDiff (p i : ℕ) : vx p (i+1) - vx p i =
    2 * Real.sin (π/p) * Real.cos (2 * ((i+1:ℕ) : ℝ) * (π / p)) := by
  unfold vx
  rw [show (2*(i:ℝ)+1)*(π/p) = 2*((i+1:ℕ):ℝ)*(π/p)-π/p by push_cast; ring,
      show (2*((i+1:ℕ):ℝ)+1)*(π/p) = 2*((i+1:ℕ):ℝ)*(π/p)+π/p by ring,
      Real.sin_add, Real.sin_sub]
  ring

lemma slopes (he : p = 2*m+1) (hY : 0 ≤ w.im) (hij : i ≤ j) (hj : j < m) :
    (lft p w (i+1) - lft p w i) * rise p (j+1) ≤
      (lft p w (j+1) - lft p w j) * rise p (i+1) ∧
    (rgt p w (j+1) - rgt p w j) * rise p (i+1) ≤
      (rgt p w (i+1) - rgt p w i) * rise p (j+1) := by
  have hp : 0 < p := by omega
  let a := 2 * ((i+1:ℕ) : ℝ) * (π / p)
  let b := 2 * ((j+1:ℕ) : ℝ) * (π / p)
  have h : a ≤ b := by
    dsimp only [a,b]
    gcongr
  have hb : b < π := by
    have hj' : 2 * ((j+1:ℕ) : ℝ) < p := by exact_mod_cast show 2*(j+1) < p by omega
    unfold b
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith [mul_lt_mul_of_pos_left hj' Real.pi_pos]
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h)
    (show b-a ≤ π from (sub_le_self b (by unfold a; positivity)).trans hb.le)
  have h₀ := mul_nonneg (mul_nonneg (sq_nonneg (2*Real.sin (π/p))) hY) hs
  rw [Real.sin_sub] at h₀
  dsimp only [b,a] at h₀
  have dy (k : ℕ) := (Moments.bands p k).2
  have h₁ (k : ℕ) : vy p (k+1) = rise p (k+1)+vy p k := by linarith [dy k]
  have h₂ (k : ℕ) : vx p (k+1) = 2 * Real.sin (π/p) *
      Real.cos (2 * ((k+1:ℕ):ℝ) * (π/p)) + vx p k := by linarith [rowDiff p k]
  unfold lft rgt
  rw [h₁ i, h₁ j, h₂ i, h₂ j]
  unfold rise
  constructor <;> linarith only [h₀]

lemma shapeRows (he : p = 2*m+1) (hY : 0 ≤ w.im) :
    Shape m (lft p w) (rgt p w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    unfold lft rgt
    linarith [mul_nonneg hY (vx_nonneg he hi)]
  · intro n hn h j hj
    have hstep (i : ℕ) (hi : i ≤ n) : lft p w (i+1) ≤ lft p w i := by
      have h₀ := (slopes he hY hi hn).1
      have h₁ := Moments.rise_pos he (Nat.succ_pos i) (show i+1 ≤ m by omega)
      have h₂ := Moments.rise_pos he (Nat.succ_pos n) hn
      exact le_of_not_gt fun hh => not_lt_of_ge h₀
        (lt_trans (mul_neg_of_neg_of_pos (sub_neg.mpr h) h₁)
          (mul_pos (sub_pos.mpr hh) h₂))
    suffices ∀ i ≤ n, j ≤ i → lft p w i ≤ lft p w j from this n le_rfl hj
    intro i
    induction i with
    | zero => intro _ h; rw [show j = 0 by omega]
    | succ i ih =>
      intro hi hj
      rcases eq_or_lt_of_le hj with rfl|h
      · exact le_rfl
      · exact (hstep i (by omega)).trans (ih (by omega) (by omega))
  · intro n hn h j hj
    have hstep (i : ℕ) (hi : i ≤ n) : rgt p w i ≤ rgt p w (i+1) := by
      have h₀ := (slopes he hY hi hn).2
      have h₁ := Moments.rise_pos he (Nat.succ_pos i) (show i+1 ≤ m by omega)
      have h₂ := Moments.rise_pos he (Nat.succ_pos n) hn
      exact le_of_not_gt fun hh => not_lt_of_ge h₀
        (lt_trans (mul_neg_of_neg_of_pos (sub_neg.mpr hh) h₂)
          (mul_pos (sub_pos.mpr h) h₁))
    suffices ∀ i ≤ n, j ≤ i → rgt p w j ≤ rgt p w i from this n le_rfl hj
    intro i
    induction i with
    | zero => intro _ h; rw [show j = 0 by omega]
    | succ i ih =>
      intro hi hj
      rcases eq_or_lt_of_le hj with rfl|h
      · exact le_rfl
      · exact (ih (by omega) (by omega)).trans (hstep i (by omega))

lemma rowSep (he : p = 2*m+1) (hw : w.im * Real.cos (π/p) ≤ w.re * Real.sin (π/p))
    (hi : i < m) : rgt p w i ≤ lft p w (i+1) := by
  have h := mul_le_mul_of_nonneg_right hw (posSine he hi).le
  have h₁ := congrArg (w.im * ·) (Moments.bands p i).1
  have h₂ := congrArg (w.re * ·) (Moments.bands p i).2
  unfold rise at h₂
  unfold rgt lft
  linarith only [h, h₁, h₂]

end
end PrimePolygon

namespace PrimePolygon
noncomputable section
open Real

variable {p m : ℕ} {w : ℂ} {F : ℝ → ℝ} {δ : ℝ}

def shiftX (p : ℕ) (w : ℂ) (i : ℕ) : ℝ :=
  -(2 * Real.cos (π/p) / Real.sin (π/p) * w.im) * vy p i

theorem shift_l (p : ℕ) (w : ℂ) :
    lft p (shear p w) = lft p w + shiftX p w := by
  ext i
  simp only [lft, shear, shiftX, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Pi.add_apply]
  ring

theorem shift_r (p : ℕ) (w : ℂ) :
    rgt p (shear p w) = rgt p w + shiftX p w := by
  ext i
  simp only [rgt, shear, shiftX, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Pi.add_apply]
  ring

theorem shift_eq (hp : 3 ≤ p) (w : ℂ) (i : ℕ) :
    shiftX p w (i+1) = shiftX p w i - (rgt p w i-lft p w i) -
      (rgt p w (i+1)-lft p w (i+1)) := by
  obtain ⟨hs,hc⟩ := Moments.bands p i
  unfold rise at hc
  have h := (anglePos hp).ne'
  unfold shiftX rgt lft
  rw [show vy p (i+1) = vy p i + 2 * Real.sin (π/p) *
      Real.sin (2 * ((i+1:ℕ):ℝ) * (π/p)) by linarith,
    show vx p (i+1) = 2 * Real.cos (π/p) *
      Real.sin (2 * ((i+1:ℕ):ℝ) * (π/p)) - vx p i by linarith]
  field_simp
  ring

def shiftY (p : ℕ) (w : ℂ) (F : ℝ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => shiftY p w F n - (F (rgt p w n) - F (lft p w n)) -
              (F (rgt p w (n+1)) - F (lft p w (n+1)))

lemma every_level (he : p = 2*m+1) (w : ℂ) (P : ℝ → Prop) :
    (∀ i, i ≤ p → P (lev p w i)) ↔
      ∀ i, i ≤ m → P (lft p w i) ∧ P (rgt p w i) := by
  constructor
  · intro h i hi
    rw [← lev_lft, ← lev_rgt he w i hi]
    exact ⟨h _ (by omega),h _ (by omega)⟩
  intro h i hi
  by_cases hp : i = p
  · subst i
    rw [show lev p w p = lev p w 0 by simp only [lev,vert_period (show 0 < p by omega)]]
    rw [lev_lft]
    exact (h _ (by omega)).1
  by_cases hl : i ≤ m
  · rw [lev_lft]
    exact (h i hl).1
  have ht := lev_rgt he w (2*m-i) (by omega)
  rw [show 2*m-(2*m-i) = i by omega] at ht
  rw [ht]
  exact (h _ (by omega)).2

lemma rails_equiv (he : p = 2*m+1) (w : ℂ) (P : ℝ → ℝ → Prop)
    (hs : ∀ a b, P a b → P b a) :
    OnSides p w P ↔ Rails m (lft p w) (rgt p w) P :=
  onSides_iff he hs

lemma linked_swap {G : ℝ → ℝ} {C : ℝ → Bool} {e : Bool} (a b : ℝ)
    (h : Linked G C e a b) : Linked G C e b a := by
  simpa only [Linked, min_comm b a, max_comm b a] using h

/-- The shear is implemented on the finitely many projected bands. -/
theorem Record.twist (he : p = 2*m+1) (hm : 0 < m)
    (h : Record p δ w F) (hd : 0 < δ)
    (hy : 0 ≤ w.im) (hw : w.im * Real.cos (π/p) ≤ w.re * Real.sin (π/p)) :
    ∃ G, Record p δ (shear p w) G := by
  let u := shiftX p w
  let v := shiftY p w F
  have hf := (every_level he w (Flat F δ)).mp h.flat
  have hI := (every_level he w (fun x => ∃ z : ℤ, F x = z)).mp h.integral
  have hV : ∀ i ≤ m, ∃ z : ℤ, v i = z := by
    intro i
    induction i with
    | zero => intro _; exact ⟨0,by simp [v,shiftY]⟩
    | succ i ih =>
      intro hi
      obtain ⟨z,hz⟩ := ih (by omega)
      obtain ⟨⟨a,ha⟩,b,hb⟩ := hI i (by omega)
      obtain ⟨⟨c,hc⟩,d,hdd⟩ := hI _ hi
      refine ⟨z-(b-a)-(d-c), ?_⟩
      change v i - (F (rgt p w i)-F (lft p w i)) -
        (F (rgt p w (i+1))-F (lft p w (i+1))) = _
      rw [ha, hb, hc, hdd, hz]
      push_cast
      rfl
  have hl : Layer m (lft p w) (rgt p w) u v F δ := by
    refine ⟨hm, hd, (shapeRows he hy).ord, fun _ hi => rowSep he hw hi,
      fun i _ => shift_eq (by omega) w i, fun i _ => rfl, h.mono,
      (rails_equiv he w (Mirror F) (fun _ _ h => h.symm)).mp h.symm,
      fun i hi => (hf i hi).1, fun i hi => (hf i hi).2, ?_⟩
    dsimp only [u]
    rw [← shift_l, ← shift_r]
    exact shapeRows he (by simpa only [shear, Complex.sub_im, Complex.ofReal_im, sub_zero] using hy)
  obtain ⟨G,hG,hg⟩ := hl.glue
  refine ⟨G,hG,?_,?_,?_,?_,?_⟩
  · rw [every_level he,shift_l,shift_r]
    exact fun i hi => (hl.ends hg i hi).2
  · rw [every_level he _ (fun x => ∃ z : ℤ, G x = z),shift_l,shift_r]
    intro i hi
    obtain ⟨⟨a,ha⟩,b,hb⟩ := hI i hi
    obtain ⟨z,hz⟩ := hV i hi
    obtain ⟨h₁,h₂⟩ := (hl.ends hg i hi).1
    rw [ha,hz] at h₁
    rw [hb,hz] at h₂
    exact ⟨⟨a+z, h₁.trans (Int.cast_add a z).symm⟩,⟨b+z, h₂.trans (Int.cast_add b z).symm⟩⟩
  · rw [rails_equiv he _ _ (fun _ _ h => Mirror.symm h), shift_l, shift_r]
    exact hl.mirrors hg
  · intro C hc
    rw [rails_equiv he _ _ (fun _ _ h => Shade.symm h), shift_l, shift_r] at hc
    have old : ∀ D, Rails m (lft p w) (rgt p w) (Shade D) →
        ∃ e, Rails m (lft p w) (rgt p w) (mark F D e) := by
      intro D hD
      obtain ⟨e,hE⟩ := h.color D ((rails_equiv he w _ (fun _ _ h => Shade.symm h)).mpr hD)
      exact ⟨e,(rails_equiv he w (Linked F D e) linked_swap).mp hE⟩
    obtain ⟨e,hh⟩ := hl.colors hg old C hc
    refine ⟨e,?_⟩
    rw [rails_equiv he _ _ linked_swap, shift_l, shift_r]
    exact hh
  · apply moment_shear he hm v h.value rfl hl.sv
    intro i hi
    rw [shift_l,shift_r]
    exact (hl.ends hg i hi).1
end
end PrimePolygon

namespace PrimePolygon
noncomputable section
open Real
open scoped ComplexConjugate
variable {p m : ℕ} {w : ℂ}

/-- Coordinates relative to consecutive sector rays. -/
def ray (p : ℕ) (A B : ℝ) : ℂ := A + B * e p
def ca (p : ℕ) := Real.cos (π/p)
def sa (p : ℕ) := Real.sin (π/p)

theorem c_bound (hp : 3 ≤ p) : 1/2 ≤ ca p ∧ ca p < 1 := by
  have hp0 : (3:ℝ) ≤ p := by exact_mod_cast hp
  have h : π / p ≤ π / 3 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hp0
  have h' := h.trans (show π / 3 ≤ π by linarith [Real.pi_pos])
  unfold ca
  refine ⟨?_,?_⟩
  · rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) h
  · simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0:ℝ)) h' (by positivity)

theorem e_parts (p : ℕ) : (e p).re = ca p ∧ (e p).im = sa p := by
  unfold e ca sa
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero, zero_add, and_self]

theorem e_norm (p : ℕ) : ‖e p‖ = 1 := by
  rw [e,Complex.norm_exp]
  simp

theorem e_pow (p n : ℕ) : (e p ^ n).re = Real.cos (n*(π/p)) ∧
    (e p ^ n).im = Real.sin (n*(π/p)) := by
  rw [e,← Complex.exp_nat_mul, ← mul_assoc,
      show (n:ℂ) * (↑(π / p):ℂ) = ↑((n:ℝ)*(π / p)) by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero, zero_add, and_self]

theorem e_neg (hp : 0 < p) : e p ^ p = -1 := by
  rw [e,← Complex.exp_nat_mul]
  push_cast
  rw [show (p:ℂ) * (↑π / p * Complex.I) = ↑π * Complex.I by
      have hp0 : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      field_simp, Complex.exp_pi_mul_I]

theorem e_period (hp : 0 < p) : e p ^ (2*p) = 1 := by
  rw [mul_comm, pow_mul, e_neg hp]; norm_num

theorem ray_re (p : ℕ) (A B : ℝ) : (ray p A B).re = A + B * ca p := by
  simp [ray,(e_parts p).1]
theorem ray_im (p : ℕ) (A B : ℝ) : (ray p A B).im = B * sa p := by
  simp [ray,(e_parts p).2]

theorem ray_norm (p : ℕ) (A B : ℝ) :
    ‖ray p A B‖^2 = A^2 + B^2 + 2 * ca p * A * B := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ray_re,ray_im]
  unfold ca sa
  linear_combination B^2 * Real.sin_sq_add_cos_sq (π/p)

theorem ray_swap (p : ℕ) (A B : ℝ) : e p * conj (ray p A B) = ray p B A := by
  have h : e p * conj (e p) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,e_norm]
    norm_num
  simp only [ray,map_add,map_mul,Complex.conj_ofReal]
  linear_combination (B:ℂ)*h

theorem ray_inj (hp : 3 ≤ p) {A B C D : ℝ} (h : ray p A B = ray p C D) :
    A = C ∧ B = D := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [ray_im,ray_im] at him
  have hb := mul_right_cancel₀ (show sa p ≠ 0 from (anglePos hp).ne') him
  rw [ray_re,ray_re,hb] at hre
  exact ⟨add_right_cancel hre,hb⟩

theorem ray_twist (hp : 3 ≤ p) (A B : ℝ) :
    shear p (ray p A B) = ray p (A-2*ca p*B) B := by
  have h : sa p ≠ 0 := (anglePos hp).ne'
  have he : 2*ca p/sa p*(B*sa p) = 2*ca p*B := by field_simp
  unfold shear
  rw [ray_im, show 2*Real.cos (π/p) / Real.sin (π/p) * (B*sa p) = _ from he]
  unfold ray
  push_cast
  ring

theorem clearance {δ : ℝ} {F : ℝ → ℝ} (h : Record p δ w F) (hw : w ≠ 0) :
    δ ≤ 2 * ‖w‖ := by
  by_contra! hlt
  have hn (i : ℕ) : |lev p w i| ≤ ‖w‖ := by
    have hv : ‖vert p i‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
      simp only [vert, Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero, zero_add, one_pow]
      unfold vx vy
      nlinarith [Real.sin_sq_add_cos_sq ((2 * (i:ℝ) + 1) * (π / p))]
    have hm := Complex.abs_im_le_norm (conj w * vert p i)
    rw [norm_mul,hv,mul_one,RCLike.norm_conj] at hm
    simpa only [lev,trans,Complex.mul_im,Complex.conj_re,Complex.conj_im,neg_mul,
      sub_eq_add_neg] using hm
  have hs (i : ℕ) : F (lev p w i) = F (lev p w 0) :=
    h.flat 0 (by omega) _ ((abs_sub _ _).trans_lt (by linarith [hn i, hn 0]))
  apply hw
  rw [← h.value]
  unfold moment
  apply Finset.sum_eq_zero
  intro i _
  rw [hs (i+1),hs i,sub_self, Complex.ofReal_zero,zero_mul]
end
end PrimePolygon

namespace PrimePolygon
noncomputable section
open Real
open scoped ComplexConjugate
variable {p m : ℕ} {A B : ℝ} {w : ℂ}

theorem e_unit (p n : ℕ) : e p ^ n * conj (e p ^ n) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, e_norm]
  norm_num

theorem sin_top (he : p = 2*m+1) :
    Real.sin (((m+1:ℕ):ℝ)*(π/p)) = Real.sin ((m:ℝ)*(π/p)) := by
  have hp : 0 < p := by omega
  have hm : (p:ℝ) = 2*m+1 := by exact_mod_cast he
  rw [show ((m+1:ℕ):ℝ)*(π/p) = π - m*(π/p) by
    push_cast; field_simp; rw [hm]; ring, Real.sin_pi_sub]

theorem sector_line (hp : 3 ≤ p) (A B : ℝ) (i : ℕ) :
    (conj (e p ^ i) * shear p (ray p A B)).im =
    B * Real.sin (((i+1:ℕ):ℝ)*(π/p)) - A * Real.sin ((i:ℝ)*(π/p)) := by
  rw [ray_twist hp,Complex.mul_im,Complex.conj_re,Complex.conj_im,ray_re,ray_im,
    (e_pow p i).1,(e_pow p i).2]
  push_cast
  rw [add_mul,one_mul,Real.sin_add]
  unfold ca sa
  ring

theorem basis_rep (hp : 3 ≤ p) (z : ℂ) :
    ray p (-(conj (e p) * z).im/sa p) (z.im/sa p) = z := by
  have hs : sa p ≠ 0 := (anglePos hp).ne'
  apply Complex.ext
  · rw [ray_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
      (e_parts p).1,(e_parts p).2]
    field_simp
    ring
  rw [ray_im, div_mul_cancel₀ _ hs]

theorem straddle (f : ℕ → ℝ) (hm : 0 < m) (hl : 0 ≤ f 0) (hr : f m ≤ 0) :
    ∃ i < m, 0 ≤ f i ∧ f (i+1) ≤ 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases le_total 0 (f m) with h|h
    · exact ⟨m,Nat.lt_succ_self _,h,hr⟩
    by_cases hm0 : m = 0
    · subst m; exact ⟨0,by omega,hl,hr⟩
    obtain ⟨i,hi,h₁,h₂⟩ := ih (by omega) h
    exact ⟨i, by omega,h₁,h₂⟩

theorem sector (he : p = 2*m+1) (hm : 0 < m) (hBA : B ≤ A) (hb : 0 ≤ B) :
    ∃ r < m, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      shear p (ray p A B) = e p ^ r * ray p a b := by
  have hp : 3 ≤ p := by omega
  let z := shear p (ray p A B)
  let f := fun i : ℕ => (conj (e p ^ i) * z).im
  have h₀ : 0 ≤ f 0 := by
    dsimp only [f,z]
    rw [sector_line hp]
    simpa using mul_nonneg hb (anglePos hp).le
  have h₁ : f m ≤ 0 := by
    dsimp only [f,z]
    rw [sector_line hp,sin_top he,← sub_mul]
    apply mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hBA)
    have hm' : (m:ℝ) ≤ p := by exact_mod_cast show m ≤ p by omega
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    have hpos : 0 < p := by omega
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hm' Real.pi_pos.le]
  obtain ⟨r,hr,hf,hf'⟩ := straddle f hm h₀ h₁
  let y := conj (e p ^ r) * z
  have hy : (conj (e p)*y).im ≤ 0 := by
    dsimp only [f] at hf'
    rw [pow_succ',map_mul,mul_assoc] at hf'
    exact hf'
  have hs : 0 < sa p := anglePos hp
  refine ⟨r,hr,_,_,div_nonneg (neg_nonneg.mpr hy) hs.le,div_nonneg hf hs.le,?_⟩
  change z = e p ^ r * ray p (-(conj (e p)*y).im/sa p) (y.im/sa p)
  rw [basis_rep hp]
  unfold y
  rw [← mul_assoc,e_unit,one_mul]

theorem a_identity (hp : 3 ≤ p) (i : ℕ) :
    e p ^ i = ray p (a p (i+1) - 2*ca p*a p i) (a p i) := by
  have hs : Real.sin (π/p) ≠ 0 := (anglePos hp).ne'
  apply Complex.ext
  · rw [ray_re,(e_pow p i).1]
    unfold a ca
    push_cast
    rw [add_mul,one_mul,Real.sin_add]
    field_simp
    ring
  rw [ray_im,(e_pow p i).2]
  unfold a sa
  rw [div_mul_cancel₀ _ hs]

theorem rebuild (hp : 3 ≤ p) {r : ℕ} {t X Y : ℝ}
    (h : shear p (ray p A B) = e p ^ r * (↑t * ray p X Y)) :
    ray p A B = ↑t * ray p (a p (r+1)*X+a p (r+2)*Y) (a p r*X+a p (r+1)*Y) := by
  rw [ray_twist hp] at h
  let x := a p (r+1)*X+a p (r+2)*Y
  let y := a p r*X+a p (r+1)*Y
  have h₁ : e p ^ r * (↑t * ray p X Y) = ray p (t*x-2*ca p*(t*y)) (t*y) := by
    rw [show e p ^ r * (↑t * ray p X Y) =
      (↑t : ℂ) * (↑X * e p ^ r + ↑Y * e p ^ (r+1)) by unfold ray; rw [pow_succ]; ring,
      a_identity hp (r+1), a_identity hp r]
    unfold x y ray
    push_cast
    ring
  obtain ⟨hA,hB⟩ := ray_inj hp (h.trans h₁)
  have he : A = t*x := by rw [hB] at hA; exact by linarith only [hA]
  change ray p A B = ↑t * ray p x y
  rw [he,hB]
  unfold ray
  push_cast
  ring
end
end PrimePolygon

namespace PrimePolygon

open Complex
open scoped ComplexConjugate
noncomputable section

variable {p m : ℕ} {w : ℂ} {F : ℝ → ℝ} {δ : ℝ}

namespace Direction

open Finset

lemma lev_neg (p : ℕ) (w : ℂ) (i : ℕ) : lev p (-w) i = -lev p w i := by
  simp [lev,trans]; ring

def reversed (F : ℝ → ℝ) (t : ℝ) := -F (-t)

lemma neg_mirror {a b : ℝ} (h : Mirror F a b) :
    Mirror (reversed F) (-a) (-b) := by
  intro t ht
  have hh := h (-t) (by
    rcases ht with ⟨_,_⟩|⟨_,_⟩
    · right; constructor <;> linarith
    · left; constructor <;> linarith)
  simp only [reversed, neg_neg, show -(-a + -b - t) = a+b- -t by ring]
  linarith

lemma neg_shade {C : ℝ → Bool} {a b : ℝ} (h : Shade C (-a) (-b)) :
    Shade (fun t => C (-t)) a b := by
  intro t ht
  have hh := h (-t) (by
    rcases ht with ⟨_,_⟩|⟨_,_⟩
    · right; constructor <;> linarith
    · left; constructor <;> linarith)
  change C (-t) = C (-(a+b-t))
  rw [show -(a+b-t) = -a + -b - -t by ring]
  exact hh

lemma neg_linked {C : ℝ → Bool} {d : Bool} {a b : ℝ}
    (h : Linked F (fun t => C (-t)) d a b) :
    Linked (reversed F) C d (-a) (-b) := by
  intro x y hx hxy hy hn
  have hx' : -y ≥ min a b := by
    rcases le_max_iff.mp hy with h'|h'
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  have hy' : -x ≤ max a b := by
    rcases min_le_iff.mp hx with h'|h'
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith)
  exact congrArg Neg.neg (h (-y) (-x) hx' (neg_le_neg hxy) hy'
    (fun z h₁ h₂ => hn (-z) (by linarith) (by linarith))).symm

end Direction

open Direction in
theorem Record.negated (h : Record p δ w F) : Record p δ (-w) (reversed F) := by
  constructor
  · intro x y hxy
    exact neg_le_neg (h.mono (neg_le_neg hxy))
  · intro i hi t ht
    rw [lev_neg] at ht ⊢
    have h₁ : |-t - lev p w i| < δ := by
      rw [show -t - lev p w i = -(t - -lev p w i) by ring, abs_neg]
      exact ht
    simp only [reversed, neg_neg,h.flat i hi (-t) h₁]
  · intro i hi
    obtain ⟨z,hz⟩ := h.integral i hi
    exact ⟨-z, by simp [reversed,lev_neg,hz]⟩
  · intro i hi
    rw [lev_neg,lev_neg]
    exact neg_mirror (h.symm i hi)
  · intro C hc
    have hc' : OnSides p w (Shade (fun t => C (-t))) := by
      intro i hi
      apply neg_shade
      simpa only [lev_neg] using hc i hi
    obtain ⟨d,hd⟩ := h.color _ hc'
    refine ⟨d, ?_⟩
    intro i hi
    rw [lev_neg,lev_neg]
    exact neg_linked (hd i hi)
  · have hv := h.value
    refine Eq.trans ?_ (congrArg Neg.neg hv)
    unfold moment
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [reversed,lev_neg,neg_neg]
    push_cast
    ring

namespace Direction

lemma onSides_conj (he : p = 2*m+1) {P : ℝ → ℝ → Prop}
    (hs : ∀ a b, P a b → P b a) :
    OnSides p w P ↔ OnSides p (conj w) P := by
  have hl (i : ℕ) : lft p (conj w) i = rgt p w i := by simp [lft,rgt]
  have hr (i : ℕ) : rgt p (conj w) i = lft p w i := by simp [lft,rgt,sub_eq_add_neg]
  rw [onSides_iff he hs, onSides_iff he hs]
  simp only [hl,hr]
  exact ⟨fun h => ⟨hs _ _ h.1,h.2.2,h.2.1⟩, fun h => ⟨hs _ _ h.1,h.2.2,h.2.1⟩⟩

lemma transport {z : ℂ} (h : Record p δ w F) (hp : 0 < p)
    (hc : ∀ P : ℝ → ℝ → Prop, (∀ a b, P a b → P b a) → (OnSides p w P ↔ OnSides p z P))
    (hv : moment p z F = z) : Record p δ z F := by
  have allv (P : ℝ → Prop) (hh : ∀ i, i ≤ p → P (lev p w i)) :
      ∀ i, i ≤ p → P (lev p z i) := by
    have h' : OnSides p z (fun x y => P x ∧ P y) :=
      (hc _ (fun _ _ hxy => hxy.symm)).mp (fun i hi => ⟨hh i hi.le,hh _ hi⟩)
    intro i hi
    rcases hi.eq_or_lt with rfl|hi
    · rw [lev,vert_period hp]
      exact (h' 0 hp).1
    · exact (h' i hi).1
  refine ⟨h.mono,allv _ h.flat,allv (fun t => ∃ a : ℤ, F t = a) h.integral,
    (hc _ (fun _ _ h' => Mirror.symm h')).mp h.symm, ?_,hv⟩
  intro C hC
  obtain ⟨d,hd⟩ := h.color C ((hc _ (fun _ _ h' => Shade.symm h')).mpr hC)
  exact ⟨d,(hc _ (fun a b h' => by simpa [Linked,min_comm b a,max_comm b a] using h')).mp hd⟩

end Direction

open Moments in
theorem Record.conjugated (h : Record p δ w F) (he : p = 2*m+1) :
    Record p δ (conj w) F := by
  apply Direction.transport h (by omega) (fun _ hs => Direction.onSides_conj he hs)
  have hl (i : ℕ) : lft p (conj w) i = rgt p w i := by simp [lft,rgt]
  have hr (i : ℕ) : rgt p (conj w) i = lft p w i := by simp [lft,rgt,sub_eq_add_neg]
  have hs (i : ℕ) : spread p (conj w) F i = -spread p w F i := by
    simp [spread,hl,hr]
  have hx (i : ℕ) : xPart p (conj w) F i = xPart p w F i := by
    rw [xPart,xPart,hl,hl,hr,hr]
    ring
  have hy (i : ℕ) : yPart p (conj w) F i = -yPart p w F i := by
    rw [yPart,yPart,hs,hs]
    ring
  obtain ⟨hx₀,hy₀⟩ := row_components he w F
  obtain ⟨hx₁,hy₁⟩ := row_components he (conj w) F
  rw [h.value] at hx₀ hy₀
  apply Complex.ext
  · simpa only [hx,hx₀,Complex.conj_re] using hx₁
  · rw [hy₁, Complex.conj_im,hs,hy₀]
    simp_rw [hy,Finset.sum_neg_distrib]
    ring

namespace Direction

lemma vert_exp (p i : ℕ) :
    vert p i = Complex.exp (((2 * (i:ℝ) + 1) * (Real.pi / p) : ℝ) * I) * (-I) := by
  rw [Complex.exp_mul_I]
  apply Complex.ext <;> simp [vert,vx,vy,add_comm]

lemma vert_next (p i : ℕ) : vert p (i+1) = root p * vert p i := by
  rw [vert_exp,vert_exp,root,e,← Complex.exp_nat_mul, ← mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

lemma root_norm (p : ℕ) : ‖root p‖ = 1 := by
  rw [root,norm_pow,e,Complex.norm_exp]
  simp

lemma root_turn (p : ℕ) (w z : ℂ) : trans (root p * w) (root p * z) = trans w z := by
  have hr : (root p).re^2 + (root p).im^2 = 1 := by
    rw [sq,sq,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,root_norm,one_pow]
  unfold trans
  rw [Complex.mul_re,Complex.mul_im,Complex.mul_re,Complex.mul_im]
  linear_combination (w.re * z.im - w.im * z.re) * hr

lemma lev_next (p : ℕ) (w : ℂ) (i : ℕ) :
    lev p (root p * w) (i+1) = lev p w i := by
  rw [lev,vert_next,root_turn]
  rfl

lemma cyclic_pred {p : ℕ} (hp : 0 < p) (P : ℕ → Prop) (hper : P p ↔ P 0) :
    (∀ i, i < p → P (i+1)) ↔ (∀ i, i < p → P i) := by
  constructor
  · rintro h (_|i) hi
    · exact hper.mp (by simpa only [Nat.sub_add_cancel hp] using h (p-1) (by omega))
    · exact h i (by omega)
  · intro h i hi
    by_cases hh : i+1 = p
    · rw [hh]
      exact hper.mpr (h 0 hp)
    · exact h _ (by omega)

lemma vert_last_next (hp : 0 < p) : vert p (p+1) = vert p (0+1) := by
  rw [vert_next,vert_period hp,vert_next]

lemma sides_next (hp : 0 < p) (P : ℝ → ℝ → Prop) :
    OnSides p w P ↔ OnSides p (root p * w) P := by
  have h₀ : lev p (root p * w) p = lev p (root p * w) 0 := by
    rw [lev,lev,vert_period hp]
  have h₁ : lev p (root p * w) (p+1) = lev p (root p * w) (0+1) := by
    rw [lev,lev,vert_last_next hp]
  rw [OnSides,OnSides, ← cyclic_pred hp (fun i =>
    P (lev p (root p * w) i) (lev p (root p * w) (i+1))) (by rw [h₀,h₁])]
  simp only [lev_next]

open Moments Finset in
lemma moment_turn (hp : 0 < p) :
    moment p (root p * w) F = root p * moment p w F := by
  let g := side p (root p * w) F
  have hper : g p = g 0 := by
    dsimp [g,side,lev]
    rw [vert_period hp,vert_last_next hp]
  have hsum : ∑ i ∈ range p, g i = ∑ i ∈ range p, g (i+1) := by
    have hh := Finset.sum_range_succ g p
    rw [sum_range_succ',hper] at hh
    exact (add_right_cancel hh).symm
  change (∑ i ∈ range p, g i) = _ * (∑ i ∈ range p, side p w F i)
  rw [hsum,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [g,side]
  rw [lev_next p w (i+1),lev_next p w i,vert_next p (i+1),vert_next p i]
  ring

end Direction

theorem Record.turn (h : Record p δ w F) (hp : 0 < p) :
    Record p δ (root p * w) F := by
  exact Direction.transport h hp (fun P _ => Direction.sides_next hp P)
    (by rw [Direction.moment_turn hp, h.value])

theorem Record.turn_pow (h : Record p δ w F) (hp : 0 < p) (n : ℕ) :
    Record p δ (root p ^ n * w) F := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    exact ih.turn hp

theorem Record.one_step (h : Record p δ w F) (he : p = 2*m+1) :
    Record p δ (e p * w) (Direction.reversed F) := by
  have hp : 0 < p := by omega
  have hpow : e p ^ p = -1 := by
    have hpz : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    unfold e
    rw [← Complex.exp_nat_mul]
    push_cast
    rw [show (p:ℂ) * (↑Real.pi / p * I) = ↑Real.pi * I by field_simp [hpz], exp_pi_mul_I]
  have hu : -(root p ^ (m+1)) = e p := by
    unfold root
    rw [← pow_mul, show 2*(m+1) = p+1 by omega, pow_succ, hpow]
    ring
  rw [← hu, neg_mul]
  exact (h.turn_pow hp (m+1)).negated

theorem Record.rotated (h : Record p δ w F) (he : p = 2*m+1) (hm : 0 < m) (n : ℕ) :
    ∃ G, Record p δ (e p ^ n * w) G := by
  have _hm : 0 < m := hm
  induction n with
  | zero =>
    exact ⟨F,by simpa using h⟩
  | succ n ih =>
    obtain ⟨G,hG⟩ := ih
    rw [pow_succ',mul_assoc]
    exact ⟨_,hG.one_step he⟩

theorem Record.rotated_conj (h : Record p δ w F) (he : p = 2*m+1) (hm : 0 < m) (n : ℕ) :
    ∃ G, Record p δ (e p ^ n * conj w) G := by
  exact (h.conjugated he).rotated he hm n

end
end PrimePolygon

namespace PrimePolygon

open scoped ComplexConjugate

/-- Turn until the imaginary part changes from nonpositive to nonnegative.
A half-turn reverses its sign, so at most two half-turns are needed. -/
theorem normalize_ray {p : ℕ} (hp : 3 ≤ p) (w : ℂ) :
    ∃ n : ℕ, ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ e p ^ n * w = ray p A B := by
  have hp' : 0 < p := by omega
  have hj : ∃ j : ℕ, (e p ^ j * w).im ≤ 0 := by
    rcases le_total w.im 0 with h|h
    · exact ⟨0, by simpa⟩
    · exact ⟨p, by simpa [e_neg hp']⟩
  obtain ⟨j,hj⟩ := hj
  let f (i : ℕ) := -(e p ^ (j+i) * w).im
  have hf₀ : 0 ≤ f 0 := neg_nonneg.mpr hj
  have hfp : f p ≤ 0 := by
    unfold f
    rw [pow_add,e_neg hp',mul_neg_one,neg_mul,Complex.neg_im,neg_neg]
    exact hj
  obtain ⟨i,_,ha,hb⟩ := straddle f hp' hf₀ hfp
  let z := e p ^ (j+(i+1)) * w
  have hz : 0 ≤ z.im := neg_nonpos.mp hb
  have hconj : 0 ≤ -(conj (e p) * z).im := by
    have he : conj (e p) * e p = 1 := by
      simpa [mul_comm] using e_unit p 1
    unfold z
    rw [← Nat.add_assoc,pow_succ',← mul_assoc,← mul_assoc,he,one_mul]
    exact ha
  have hs : 0 < sa p := anglePos hp
  exact ⟨j+(i+1),_,_,div_nonneg hconj hs.le,div_nonneg hz hs.le,(basis_rep hp z).symm⟩

end PrimePolygon

namespace PrimePolygon
noncomputable section
open Real
open scoped ComplexConjugate

def Certified (p m : ℕ) (δ : ℝ) (w : ℂ) : Prop :=
  ∃ (j q : ℕ) (A B : ℝ) (U V : ℕ), 0 < j ∧ j ≤ m ∧ 0 < q ∧ Raw p A B U V ∧
    w = (↑(q * circ p j : ℝ) : ℂ) * ray p A B ∧ 2 * δ ≤ (q * circ p j) * rise p j

variable {p m : ℕ} {δ A B : ℝ} {w : ℂ} {F : ℝ → ℝ}

theorem Certified.swap (h : Certified p m δ w) :
    Certified p m δ (e p * conj w) := by
  obtain ⟨j,q,x,y,U,V,hj,hj',hq,h,hw,hw'⟩ := h
  refine ⟨j,q,y,x,V,U,hj,hj',hq,h.swap,?_,hw'⟩
  rw [hw,map_mul,Complex.conj_ofReal,mul_left_comm,ray_swap]

theorem Certified.lift (he : p = 2*m+1) (hp : 3 ≤ p) {r : ℕ} (hr : r < m)
    (h : Certified p m δ w) (hw : shear p (ray p A B) = e p^r * w) :
    Certified p m δ (ray p A B) := by
  obtain ⟨j,q,x,y,U,V,hj,hj',hq,h,hz,hw'⟩ := h
  rw [hz] at hw
  exact ⟨j,q,_,_,_,_,hj,hj',hq,h.step r (by omega),rebuild hp hw,hw'⟩

theorem floor_step {x y : ℝ} (hx : 0 ≤ x) (h : x+1 ≤ y) : ⌊x⌋₊ < ⌊y⌋₊ := by
  exact (Nat.floor_lt hx).mpr (by linarith [Nat.lt_floor_add_one y])

def scale (δ : ℝ) (w : ℂ) := ⌊32 * ‖w‖^2 / δ^2⌋₊

lemma scale_step (hp : 3 ≤ p) (h : Record p δ (ray p A B) F)
    (hd : 0 < δ) (ha : B ≤ A) (hb : 0 < B) :
    scale δ (shear p (ray p A B)) ≤ scale δ (ray p A B) ∧
    (A < (1 + 2 * ca p)*B → scale δ (shear p (ray p A B)) < scale δ (ray p A B)) := by
  obtain ⟨hc,hc'⟩ := c_bound hp
  have ha' := hb.trans_le ha
  have hs : ‖shear p (ray p A B)‖^2 + 2 * B^2 ≤ ‖ray p A B‖^2 := by
    rw [ray_twist hp, ray_norm, ray_norm]
    nlinarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg ha'.le hb.le),
      mul_le_mul_of_nonneg_right ha hb.le]
  refine ⟨Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [sq_nonneg B]) (sq_nonneg δ)),?_⟩
  intro hA
  have hne : ray p A B ≠ 0 := by
    intro he
    have hi := congrArg Complex.im he
    rw [ray_im,Complex.zero_im] at hi
    exact (mul_pos hb (anglePos hp)).ne' hi
  have hlength : ‖ray p A B‖ ≤ A+B := by
    unfold ray
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,e_norm,mul_one,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg ha'.le,Real.norm_of_nonneg hb.le]
  have hδ : δ ≤ 8*B := by linarith [clearance h hne,mul_lt_mul_of_pos_right hc' hb]
  apply floor_step (by positivity)
  rw [div_add_one (by positivity : δ^2 ≠ 0)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg δ)
  nlinarith [sq_le_sq₀ hd.le (show 0 ≤ 8*B by positivity) |>.mpr hδ]

lemma scale_rotate (δ : ℝ) (p r : ℕ) (w : ℂ) :
    scale δ (e p ^ r * w) = scale δ w := by
  simp [scale,norm_pow,e_norm]

theorem Record.unrotate (he : p = 2*m+1) (hm : 0 < m) (r : ℕ) (hr : r ≤ 2*p)
    (h : Record p δ (e p ^ r * w) F) : ∃ G, Record p δ w G := by
  obtain ⟨G,hG⟩ := h.rotated he hm (2*p-r)
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hr,e_period (by omega),one_mul] at hG
  exact ⟨_,hG⟩

theorem straight (he : p = 2*m+1) (hm : 0 < m) (h : Record p δ (ray p A 0) F)
    (hd : 0 < δ) (ha : 0 < A) : Certified p m δ (ray p A 0) := by
  obtain ⟨j,q,hj,hj',hq,hx,hw⟩ :=
    horizontal he hm h hd (by rw [ray_im,zero_mul]) (by simpa [ray_re] using ha)
  rw [hx] at hw
  refine ⟨j,q,1,0,1,0,hj,hj',hq,Raw.start,?_,hw⟩
  rw [ray_re,zero_mul,add_zero] at hx
  simp [ray,hx]

/-- Induct on discretized length, using a secondary counter for the
consecutive shear steps which leave the vector in the first half-sector. -/
theorem descend (he : p = 2*m+1) (hm : 0 < m) (hd : 0 < δ)
    (n t : ℕ) (h : Record p δ (ray p A B) F) (ha : 0 < A) (hb : 0 ≤ B) (hba : B ≤ A)
    (hn : scale δ (ray p A B) ≤ n) (ht : ⌊A/B⌋₊ ≤ t) :
    Certified p m δ (ray p A B) := by
  have hp : 3 ≤ p := by omega
  induction n using Nat.strong_induction_on generalizing t A B F with
  | h n ih =>
    induction t using Nat.strong_induction_on generalizing A B F with
    | h t small =>
      rcases hb.eq_or_lt with hb|hb
      · subst B
        exact straight he hm h hd ha
      have hs : 0 < sa p := anglePos hp
      have hy : 0 < (ray p A B).im := by rw [ray_im]; exact mul_pos hb hs
      have hw : (ray p A B).im * Real.cos (π/p) ≤ (ray p A B).re * Real.sin (π/p) := by
        rw [ray_im,ray_re]
        change B*sa p*ca p ≤ (A+B*ca p)*sa p
        linarith [mul_pos ha hs]
      obtain ⟨G,hG⟩ := h.twist he hm hd hy.le hw
      obtain ⟨h₁,h₂⟩ := scale_step hp h hd hba hb
      rcases le_or_gt ((1+2*ca p)*B) A with hA|hA
      · let A' := A-2*ca p*B
        have hab : B ≤ A' := by dsimp [A']; linarith
        have ha' := hb.trans_le hab
        have hr : ⌊A'/B⌋₊ < ⌊A/B⌋₊ := by
          apply floor_step (div_nonneg ha'.le hb.le)
          rw [div_add_one hb.ne']
          exact div_le_div_of_nonneg_right (by
            unfold A'
            linarith [mul_le_mul_of_nonneg_right (c_bound hp).1 hb.le]) hb.le
        have heq := ray_twist hp A B
        rw [heq] at hG h₁
        have H := small _ (hr.trans_le ht) hG ha' hb.le hab (h₁.trans hn) le_rfl
        exact H.lift he hp (show 0 < m from hm) (by rw [pow_zero,one_mul,heq])
      obtain ⟨r,hr,a,b,ha',hb',hz⟩ := sector he hm hba hb.le
      rw [hz] at hG
      obtain ⟨K,hK⟩ := Record.unrotate he hm r (by omega) hG
      have hlen := (h₂ hA).trans_le hn
      rw [hz, scale_rotate] at hlen
      have hnz : 0 < a ∨ 0 < b := by
        by_contra! hc
        rw [show a=0 by linarith,show b=0 by linarith] at hz
        have hi := congrArg Complex.im hz
        rw [ray_twist hp,ray_im] at hi
        simp only [ray, Complex.ofReal_zero, zero_mul, add_zero, mul_zero, Complex.zero_im] at hi
        exact (mul_pos hb hs).ne' hi
      apply Certified.lift he hp hr _ hz
      rcases le_total b a with hcmp|hcmp
      · exact ih _ hlen ⌊a/b⌋₊ hK (by rcases hnz with h|h <;> linarith) hb' hcmp le_rfl le_rfl
      obtain ⟨J,hJ⟩ := hK.rotated_conj he hm 1
      rw [pow_one,ray_swap] at hJ
      have hm' : scale δ (ray p b a) < n := by
        simpa only [← ray_swap p a b, scale, norm_mul, e_norm, one_mul, RCLike.norm_conj] using hlen
      have H := ih _ hm' ⌊b/a⌋₊ hJ (by rcases hnz with h|h <;> linarith) ha' hcmp le_rfl le_rfl
      simpa only [ray_swap] using H.swap
end
end PrimePolygon

namespace PrimePolygon
noncomputable section
open Real
open scoped ComplexConjugate

variable {p m k j : ℕ} {δ L : ℝ} {w : ℂ} {F : ℝ → ℝ}

lemma any_dir (he : p = 2*m+1) (hm : 0 < m) (hd : 0 < δ)
    (h : Record p δ w F) (hw : w ≠ 0) :
    ∃ n : ℕ, Certified p m δ (e p ^ n * w) := by
  obtain ⟨n,A,B,ha,hb,hw'⟩ := normalize_ray (show 3 ≤ p by omega) w
  obtain ⟨K,hK⟩ := h.rotated he hm n
  refine ⟨n,?_⟩
  rw [hw'] at hK ⊢
  have hnz : 0 < A ∨ 0 < B := by
    by_contra! hc
    have hn : e p ^ n * w ≠ 0 := mul_ne_zero
      (pow_ne_zero _ (norm_ne_zero_iff.mp (by rw [e_norm]; norm_num))) hw
    apply hn
    rw [hw',show A=0 by linarith,show B=0 by linarith]
    simp [ray]
  rcases le_total B A with hle|hle
  · exact descend he hm hd _ _ hK (by rcases hnz with h|h <;> linarith) hb hle le_rfl le_rfl
  obtain ⟨G,hG⟩ := hK.rotated_conj he hm 1
  rw [pow_one,ray_swap] at hG
  have H := descend he hm hd _ _ hG (by rcases hnz with h|h <;> linarith) ha hle le_rfl le_rfl
  simpa only [ray_swap] using H.swap

def baseVec (p : ℕ) : ℂ := -2 * Complex.I * ↑(Real.cos (π/p))

lemma real_cos_pos (hp : 3 ≤ p) : 0 < Real.cos (π/p) :=
  lt_of_lt_of_le (by norm_num) (c_bound hp).1

lemma tan_pos (hp : 3 ≤ p) : 0 < Real.tan (π/p) := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos (anglePos hp) (real_cos_pos hp)

lemma circ_base (hp : 3 ≤ p) (hj : j ≤ p) :
    (↑(circ p j) : ℂ) / baseVec p = root p ^ j - root p ^ (p-j) := by
  have hc := real_cos_pos hp
  have hn : baseVec p ≠ 0 := by
    unfold baseVec
    exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hc.ne')
  have h₁ : root p ^ (p-j) = conj (root p ^ j) := by
    have hz : root p ^ j ≠ 0 := by
      unfold root
      exact pow_ne_zero _ (pow_ne_zero _ (norm_ne_zero_iff.mp (by rw [e_norm]; norm_num)))
    apply mul_left_cancel₀ hz
    rw [← pow_add, Nat.add_sub_of_le hj, (root_prim (by omega : 0 < p)).pow_eq_one]
    unfold root
    rw [← pow_mul,e_unit]
  have h₂ : root p ^ j - conj (root p ^ j) =
      2 * ↑(Real.sin (2 * j * (π/p))) * Complex.I := by
    unfold root
    rw [← pow_mul]
    have hi := (e_pow p (2*j)).2
    push_cast at hi
    rw [Complex.sub_conj, hi, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [h₁,h₂,div_eq_iff hn]
  unfold circ baseVec
  rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_ofNat]
  grind [Complex.I_mul_I]

lemma ratio_eq (hp : 3 ≤ p) (j : ℕ) : 2 * rise p j = circ p j * Real.tan (π/p) := by
  have hc := (real_cos_pos hp).ne'
  unfold rise circ
  rw [Real.tan_eq_sin_div_cos]
  field_simp
  ring

lemma index_of_certificate (hp : p.Prime) (ho : Odd p) (hk : 0 < k)
    (hw : ‖w‖ = L) (hL : 0 < L)
    (hz : Aug p (root p) ((w / baseVec p) / (root p - 1)) 0)
    (h : Certified p ((p-1)/2) (L * (L/k) * Real.tan (π/p) / 2) w) :
    2*p ≤ k := by
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨n,h⟩ := ho; omega
  obtain ⟨j,q,A,B,U,V,hj,hj',hq,hr,heq,hwidth⟩ := h
  apply index_bound hr hp ho hq hj hj'
  · rw [heq, Complex.ofReal_mul,Complex.ofReal_natCast] at hz
    have hz' : ↑(q:ℕ) * (↑(circ p j):ℂ) * ray p A B / baseVec p =
        ((↑(circ p j):ℂ)/baseVec p) * q * ray p A B := by ring
    rw [hz',circ_base hp3 (by omega)] at hz
    exact hz
  have hm : L^2 = (q * circ p j : ℝ)^2 * (A^2+B^2+2*Real.cos (π/p)*A*B) := by
    rw [← hw,heq,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,ray_norm]
    rfl
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hn : circ p j ≠ 0 := by
    intro h0
    rw [h0,mul_zero] at hm
    nlinarith
  have hpos := mul_pos (mul_pos hq' (sq_pos_of_ne_zero hn)) (tan_pos hp3)
  apply le_of_mul_le_mul_left _ hpos
  have hh : 2*L^2*Real.tan (π / p) ≤ q * circ p j ^ 2 * Real.tan (π/p) * k := by
    have hw' : L^2*Real.tan (π/p) / k ≤ q*circ p j*rise p j := by
      convert hwidth using 1
      ring
    have h1 := (div_le_iff₀ hk').mp hw'
    have h2 := congrArg (fun x : ℝ => (q:ℝ) * circ p j * x * k) (ratio_eq hp3 j)
    linarith only [h1,h2]
  rw [hm] at hh
  linarith only [hh]

theorem lower_bound (hp : p.Prime) (ho : Odd p) (hk : 0 < k)
    (hL : 0 < L) (hw : ‖w‖ = L)
    (hz : Aug p (root p) ((w / baseVec p) / (root p - 1)) 0)
    (h : Record p (L * (L / k) * Real.tan (π/p) / 2) w F) :
    2*p ≤ k := by
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨n,h⟩ := ho; omega
  have ht := tan_pos hp3
  have hd : 0 < L * (L / k) * Real.tan (π/p) / 2 := by positivity
  have hn : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact hL.ne')
  have he : p = 2*((p-1)/2)+1 := by obtain ⟨t,ht'⟩ := ho; omega
  obtain ⟨n,hc⟩ := any_dir he (by omega) hd h hn
  refine index_of_certificate hp ho hk (by rw [norm_mul,norm_pow,e_norm,one_pow,one_mul,hw])
    hL ?_ hc
  have ha := ((aug_e hp.pos ho).pow n).mul hz
  rw [mul_zero,← mul_div_assoc,← mul_div_assoc] at ha
  exact ha
end
end PrimePolygon

namespace PrimePolygon

open OMA.S_arxiv_1909_09275

noncomputable section

namespace Boundary

variable {p k : ℕ} {γ : ℝ → Pt p} {L t : ℝ}

theorem proj_le (h : Nonempty (bdry p)) (x y : Pt p) :
    dist x.1.val y.1.val ≤ D p x y := by
  unfold D
  split
  · exact (dist_eq_norm _ _).le
  · refine le_ciInf fun b => ?_
    simpa only [dist_eq_norm] using dist_triangle x.1.val b.val y.1.val

theorem proj_eq (x y : Pt p) (hx : x.1.val ∈ bdry p) :
    dist x.1.val y.1.val = D p x y := by
  let b : bdry p := ⟨x.1.val, hx⟩
  refine (proj_le ⟨b⟩ x y).antisymm ?_
  unfold D
  split
  · exact (dist_eq_norm _ _).ge
  · have hb : BddBelow (Set.range (fun z : bdry p =>
        ‖x.1.val - z.val‖ + ‖z.val - y.1.val‖)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨z, rfl⟩
      positivity
    refine (ciInf_le hb b).trans ?_
    simp [b, dist_eq_norm]

/-- Equality through a boundary endpoint forces a straight projected leg. -/
theorem straight {e : ℝ} (f : ℝ → ℂ) (he : 0 < e)
    (h : ∀ s : ℝ, 0 ≤ s → s ≤ e → dist (f 0) (f s) = s)
    (hl : ∀ s : ℝ, 0 ≤ s → s ≤ e → dist (f s) (f e) ≤ e - s) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ s : ℝ, 0 ≤ s → s ≤ e → f s = f 0 + (s : ℂ) * v := by
  have hh := h e he.le le_rfl
  refine ⟨(f e - f 0) / e, ?_, ?_⟩
  · rw [norm_div, ← dist_eq_norm, dist_comm, hh, Complex.norm_real, Real.norm_of_nonneg he.le,
      div_self he.ne']
  intro s hs hse
  have h₁ := h s hs hse
  have h₂ : dist (f s) (f e) = e-s := (hl s hs hse).antisymm
    (by linarith [dist_triangle (f 0) (f s) (f e)])
  have he' : (s / e) * e = s := div_mul_cancel₀ s he.ne'
  have hw := eq_lineMap_of_dist_eq_mul_of_dist_eq_mul
    (x := f 0) (y := f s) (z := f e) (r := s/e)
    (by rw [h₁, hh, he']) (by rw [h₂, hh, sub_mul, he', one_mul])
  rw [hw, AffineMap.lineMap_apply_module', Complex.real_smul, Complex.ofReal_div]
  ring

/-- Positive and negative time offsets are treated by the same isometry. -/
theorem ray {g : ℝ → ℝ} (h : IsKGeod p k γ L) (hk : 0 < k)
    (hg : ∀ a b : ℝ, |g a - g b| = |a - b|) (ht : (γ (g 0)).1.val ∈ bdry p) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ s : ℝ, 0 ≤ s → s ≤ L/k →
      (γ (g s)).1.val = (γ (g 0)).1.val + (s : ℂ) * v := by
  have he := div_pos h.1 (show (0 : ℝ) < k by exact_mod_cast hk)
  apply straight (fun s => (γ (g s)).1.val) he
  · intro s hs hs'
    rw [proj_eq _ _ ht, h.2.2 _ _ (by rw [hg, zero_sub, abs_neg, abs_of_nonneg hs]; exact hs'),
      hg, zero_sub, abs_neg, abs_of_nonneg hs]
  · intro s hs hs'
    refine (proj_le ⟨⟨_, ht⟩⟩ _ _).trans ?_
    have habs : |g s - g (L/k)| = L/k-s := by
      rw [hg, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs')]
    exact (h.2.2 _ _ (habs.le.trans (sub_le_self _ hs))).le.trans habs.le

theorem forward (h : IsKGeod p k γ L) (hk : 0 < k) (ht : (γ t).1.val ∈ bdry p) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ s : ℝ, 0 ≤ s → s ≤ L/k →
      (γ (t+s)).1.val = (γ t).1.val + (s : ℂ) * v := by
  simpa only [add_zero] using
    ray (g := fun s => t+s) h hk (fun a b => by simp) (by simpa using ht)

/-- If an interior point of a straight segment lies on the boundary, its far endpoint
cannot be in the interior of the polygon. -/
theorem farBoundary {x y z : ℂ} (hx : x ∈ poly p) (hz : z ∈ poly p)
    (hy : y ∈ bdry p) (hy' : y ∈ openSegment ℝ x z) : z ∈ bdry p := by
  exact ⟨subset_closure hz, fun hin =>
    hy.2 ((convex_convexHull ℝ _).openSegment_self_interior_subset_interior hx hin hy')⟩

end Boundary

namespace Boundary

variable {p k : ℕ} {γ : ℝ → Pt p} {L t s : ℝ} {v : ℂ}

/-- A second boundary time in an open leg propagates the boundary to the far
endpoint, and the outgoing direction at that second time equals the old one. -/
theorem advance (h : IsKGeod p k γ L) (hk : 0 < k)
    (hs : 0 < s) (hs' : s < L/k) (hb : (γ (t+s)).1.val ∈ bdry p)
    (hv : ∀ u : ℝ, 0 ≤ u → u ≤ L/k →
      (γ (t+u)).1.val = (γ t).1.val + (u : ℂ) * v) :
    (γ (t + L/k)).1.val ∈ bdry p ∧
    ∀ u : ℝ, 0 ≤ u → u ≤ L/k →
      (γ (t+s+u)).1.val = (γ (t+s)).1.val + (u : ℂ) * v := by
  let e := L / (k : ℝ)
  have he : 0 < e := hs.trans hs'
  have hu := hv s hs.le hs'.le
  have het := hv e he.le le_rfl
  constructor
  · apply farBoundary (γ t).1.property (γ (t+e)).1.property hb
    have hm : (γ (t+s)).1.val =
        AffineMap.lineMap (γ t).1.val (γ (t+e)).1.val (s/e) := by
      rw [hu, het, AffineMap.lineMap_apply_module', Complex.real_smul, Complex.ofReal_div]
      have h0 : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
      field_simp
      ring
    rw [hm]
    apply lineMap_mem_openSegment
    exact ⟨div_pos hs he, (div_lt_one he).mpr hs'⟩
  · obtain ⟨w, _, hw⟩ := forward h hk hb
    have hw' := hw (e-s) (sub_nonneg.mpr hs'.le) (sub_le_self e hs.le)
    rw [show t + s + (e-s) = t + e by ring, het, hu, Complex.ofReal_sub] at hw'
    have h0 : ((e-s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hs').ne'
    have heq : v = w := by
      apply mul_left_cancel₀ h0
      rw [Complex.ofReal_sub]
      linear_combination hw'
    simpa only [heq] using hw

theorem isolated (h : IsKGeod p k γ L) (hk : 0 < k) (ht : (γ t).1.val ∈ bdry p)
    (hs : 0 < s) (hs' : s < L/k) : (γ (t+s)).1.val ∉ bdry p := by
  intro hb
  let e := L / (k : ℝ)
  have he : 0 < e := hs.trans hs'
  obtain ⟨v, hv, hray⟩ := forward h hk ht
  have iter (i : ℕ) :
      (γ (t + i * e)).1.val = (γ t).1.val + ((i : ℂ) * e) * v ∧
      (γ (t + i * e + s)).1.val ∈ bdry p ∧
      ∀ u : ℝ, 0 ≤ u → u ≤ e →
        (γ (t + i * e + u)).1.val = (γ (t + i * e)).1.val + (u : ℂ) * v := by
    induction i with
    | zero => simpa using And.intro hb hray
    | succ i ih =>
      obtain ⟨hi, hi', hr⟩ := ih
      let z := t + i * e
      obtain ⟨b₁, r₁⟩ := advance h hk hs hs' hi' hr
      have b₂ : (γ (z+s+(e-s))).1.val ∈ bdry p := by
        rw [show z+s+(e-s) = z+e by ring]
        exact b₁
      obtain ⟨b₃, r₂⟩ := advance h hk (sub_pos.mpr hs') (sub_lt_self e hs) b₂ r₁
      rw [show z+s+(e-s) = z+e by ring] at r₂
      change (γ (z+s+e)).1.val ∈ bdry p at b₃
      rw [show z+s+e = z+e+s by ring] at b₃
      rw [show t + ((i+1 : ℕ) : ℝ) * e = z+e by simp [z, add_mul, add_assoc]]
      refine ⟨?_, b₃, r₂⟩
      change (γ (t + i * e + e)).1.val = _
      rw [hr e he.le le_rfl, hi, Nat.cast_add, Nat.cast_one]
      ring
  have hc : (k : ℝ) * e = L := by
    dsimp [e]
    have hk₀ : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp
  have hp : (γ (t+L)).1.val = (γ t).1.val := by
    apply dist_le_zero.mp
    exact (proj_le ⟨⟨_, ht⟩⟩ _ _).trans (h.2.1 t).le
  have hend := (iter k).1
  rw [hc, hp, eq_comm, add_eq_left] at hend
  have hk₀ : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have he₀ : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  exact (mul_ne_zero (mul_ne_zero hk₀ he₀) (norm_ne_zero_iff.mp (by rw [hv]; norm_num))) hend

end Boundary

namespace Boundary

variable {p k : ℕ} {γ : ℝ → Pt p} {L t : ℝ}

/-- Any sufficiently short segment strictly straddling a crossing must switch sheets. -/
theorem sheet_ne (h : IsKGeod p k γ L) (hk : 0 < k) (ht : (γ t).1.val ∈ bdry p)
    {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (hsr : s + r ≤ L/k) :
    (γ (t-s)).2 ≠ (γ (t+r)).2 := by
  intro heq
  let x := (γ (t-s)).1.val
  let y := (γ t).1.val
  let z := (γ (t+r)).1.val
  have hxy : dist x y = s := by
    dsimp only [x,y]
    rw [dist_comm, proj_eq _ _ ht, h.2.2 _ _ (by
      rw [sub_sub_cancel, abs_of_pos hs]
      linarith), sub_sub_cancel, abs_of_pos hs]
  have hyz : dist y z = r := by
    dsimp only [y,z]
    have ht' : |t-(t+r)| = r := by rw [abs_sub_comm, add_sub_cancel_left, abs_of_pos hr]
    rw [proj_eq _ _ ht, h.2.2 _ _ (by linarith), ht']
  have hxz : dist x z = s+r := by
    have ht' : |t-s-(t+r)| = s+r := by
      rw [abs_sub_comm, show t+r-(t-s) = s+r by ring, abs_of_pos (by positivity)]
    have hd := h.2.2 _ _ (ht'.le.trans hsr)
    rw [D, if_pos heq, ht'] at hd
    exact (dist_eq_norm x z).trans hd
  have h0 : 0 < s+r := by positivity
  have hmul := div_mul_cancel₀ s h0.ne'
  have hm : y = AffineMap.lineMap x z (s/(s+r)) :=
    eq_lineMap_of_dist_eq_mul_of_dist_eq_mul (by rw [hxy, hxz, hmul])
      (by rw [hyz, hxz, sub_mul, hmul, one_mul]; ring)
  have hseg : y ∈ openSegment ℝ x z := by
    rw [hm]
    apply lineMap_mem_openSegment
    exact ⟨div_pos hs h0, (div_lt_one h0).mpr (by linarith)⟩
  exact isolated h hk ht hr (by linarith)
    (farBoundary (γ (t-s)).1.property (γ (t+r)).1.property ht hseg)

private lemma same_of_opposite {b c d : Bool} (h₁ : b ≠ d) (h₂ : c ≠ d) : b = c := by
  cases b <;> cases c <;> cases d <;> simp_all

end Boundary

/-- The two straight unit-speed legs adjacent to a boundary time.
Both velocity vectors point in the direction of increasing time. -/
theorem boundary_legs {p k : ℕ} {γ : ℝ → Pt p} {L t : ℝ}
    (h : IsKGeod p k γ L) (hk : 0 < k) (ht : (γ t).1.val ∈ bdry p) :
    ∃ (v w : ℂ) (i j : Bool), ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ i ≠ j ∧
      (∀ s : ℝ, 0 ≤ s → s ≤ L / k →
        (γ (t-s)).1.val = (γ t).1.val - (s : ℂ) * v ∧
        (γ (t+s)).1.val = (γ t).1.val + (s : ℂ) * w) ∧
      ∀ s : ℝ, 0 < s → s < L / k →
        (γ (t-s)).1.val ∉ bdry p ∧ (γ (t+s)).1.val ∉ bdry p ∧
        (γ (t-s)).2 = i ∧ (γ (t+s)).2 = j := by
  have he := div_pos h.1 (show (0 : ℝ) < k by exact_mod_cast hk)
  obtain ⟨w, hw, hw'⟩ := Boundary.forward h hk ht
  have hback := Boundary.ray (g := fun s => t-s) h hk (fun a b => by
    rw [show t-a-(t-b) = b-a by ring, abs_sub_comm]) (by simpa using ht)
  simp only [sub_zero] at hback
  obtain ⟨v, hv, hv'⟩ := hback
  let d := L / (k : ℝ) / 2
  have hd : 0 < d := by unfold d; positivity
  refine ⟨-v, w, (γ (t-d)).2, (γ (t+d)).2, by simpa using hv, hw,
    Boundary.sheet_ne h hk ht hd hd (by unfold d; linarith), ?_, ?_⟩
  · intro s hs hs'
    exact ⟨by simpa using hv' s hs hs', hw' s hs hs'⟩
  · intro s hs hs'
    refine ⟨?_, Boundary.isolated h hk ht hs hs', ?_, ?_⟩
    · intro hb
      exact Boundary.isolated h hk hb hs hs' (by simpa using ht)
    · have hu : 0 < (L/k-s)/2 := by linarith
      exact Boundary.same_of_opposite
        (Boundary.sheet_ne h hk ht hs hu (by linarith))
        (Boundary.sheet_ne h hk ht hd hu (by unfold d; linarith))
    · have hu : 0 < (L/k-s)/2 := by linarith
      exact Boundary.same_of_opposite
        (Boundary.sheet_ne h hk ht hu hs (by linarith)).symm
        (Boundary.sheet_ne h hk ht hu hd (by unfold d; linarith)).symm

end

end PrimePolygon

namespace PrimePolygon

open OMA.S_arxiv_1909_09275

noncomputable section

/-- Data for one period. The velocities use the positive orientation of time.
The last two clauses include the transition from the last leg to the first. -/
structure Cycle (p k : ℕ) (γ : ℝ → Pt p) (L : ℝ) where
  n : ℕ
  pos : 0 < n
  even : Even n
  time : Fin (n+1) → ℝ
  vel : Fin n → ℂ
  sheet : Fin n → Bool
  period : time (Fin.last n) = time 0 + L
  increasing : StrictMono time
  boundary : ∀ i, (γ (time i)).1.val ∈ bdry p
  length : ∀ i : Fin n, L / k ≤ time i.succ - time i.castSucc
  unit : ∀ i, ‖vel i‖ = 1
  line : ∀ (i : Fin n) (s : ℝ), time i.castSucc ≤ s → s ≤ time i.succ →
    (γ s).1.val = (γ (time i.castSucc)).1.val + ((s - time i.castSucc : ℝ) : ℂ) * vel i
  leg : ∀ (i : Fin n) (s : ℝ), time i.castSucc < s → s < time i.succ →
    (γ s).1.val ∉ bdry p ∧ (γ s).2 = sheet i
  switch : ∀ i j : Fin n, (i.val + 1) % n = j.val → sheet i ≠ sheet j
  seam : ∀ i j : Fin n, (i.val + 1) % n = j.val →
    ∀ s : ℝ, 0 ≤ s → s ≤ L/k →
    (γ (time i.succ-s)).1.val = (γ (time i.succ)).1.val - (s : ℂ) * vel i ∧
    (γ (time i.succ+s)).1.val = (γ (time i.succ)).1.val + (s : ℂ) * vel j

namespace Cycle

variable {p k : ℕ} {γ : ℝ → Pt p} {L t a b : ℝ}

/-- A point in a finite polygon certifies nonemptiness of its boundary. -/
theorem hasBoundary (x : Pt p) : Nonempty (bdry p) := by
  have hc : IsCompact (poly p) := (Set.finite_range _).isCompact_convexHull ℝ
  apply Set.nonempty_coe_sort.mpr
  apply nonempty_frontier_iff.mpr
  refine ⟨⟨x.1.val,x.1.property⟩, ?_⟩
  intro hf
  rw [hf] at hc
  exact not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℂ)
    (isCompact_univ_iff.mp hc)

theorem periodic (h : IsKGeod p k γ L) (t : ℝ) :
    (γ (t+L)).1.val = (γ t).1.val :=
  dist_le_zero.mp ((Boundary.proj_le (hasBoundary (γ t)) _ _).trans (h.2.1 t).le)

theorem continuous (h : IsKGeod p k γ L) (hk : 0 < k) :
    Continuous fun t => (γ t).1.val := by
  apply Metric.continuous_iff.mpr
  intro t ε hε
  have he := div_pos h.1 (show (0 : ℝ) < k by exact_mod_cast hk)
  refine ⟨min ε (L/k), lt_min hε he, ?_⟩
  intro s hst
  rw [Real.dist_eq] at hst
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hst
  exact lt_of_le_of_lt (Boundary.proj_le (hasBoundary (γ t)) _ _)
    ((h.2.2 s t h₂.le).trans_lt h₁)

theorem proj_eq_right (x y : Pt p) (hy : y.1.val ∈ bdry p) :
    dist x.1.val y.1.val = D p x y := by
  let c : bdry p := ⟨y.1.val, hy⟩
  refine (Boundary.proj_le ⟨c⟩ x y).antisymm ?_
  unfold D
  split
  · exact (dist_eq_norm _ _).ge
  · have hb : BddBelow (Set.range (fun z : bdry p =>
        ‖x.1.val - z.val‖ + ‖z.val - y.1.val‖)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨z, rfl⟩
      positivity
    refine (ciInf_le hb c).trans ?_
    simp [c, dist_eq_norm]

theorem sheet_ball (y : Pt p) (hy : y.1.val ∉ bdry p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Pt p, D p x y < δ → x.2 = y.2 := by
  have hi : y.1.val ∈ interior (poly p) := by
    by_contra hh
    exact hy ⟨subset_closure y.1.property, hh⟩
  obtain ⟨δ, pos, hδ⟩ := Metric.isOpen_iff.mp isOpen_interior y.1.val hi
  refine ⟨δ, pos, ?_⟩
  intro x hx
  by_contra hxy
  rw [D, if_neg hxy] at hx
  have hn := hasBoundary y
  refine (not_lt.mpr (le_ciInf ?_)) hx
  intro z
  have hlow : δ ≤ ‖z.val - y.1.val‖ := by
    by_contra! hlt
    exact z.property.2 (hδ (by simpa [Metric.mem_ball, dist_eq_norm] using hlt))
  exact hlow.trans (le_add_of_nonneg_left (norm_nonneg _))

theorem periodic_sheet (h : IsKGeod p k γ L) (ht : (γ t).1.val ∉ bdry p) :
    (γ (t+L)).2 = (γ t).2 := by
  obtain ⟨δ,hd,hs⟩ := sheet_ball (γ t) ht
  exact hs _ ((h.2.1 t).trans_lt hd)

theorem sheet_constant (h : IsKGeod p k γ L) (hk : 0 < k)
    {S : Set ℝ} (hc : IsPreconnected S) (hi : ∀ x ∈ S, (γ x).1.val ∉ bdry p)
    {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    (γ x).2 = (γ y).2 := by
  apply hc.constant (f := fun z => (γ z).2) _ hx hy
  intro t ht
  apply ContinuousAt.continuousWithinAt
  apply (continuousAt_const (y := (γ t).2)).congr_of_eventuallyEq
  apply Metric.eventually_nhds_iff.mpr
  obtain ⟨δ, hd, hs⟩ := sheet_ball (γ t) (hi t ht)
  have he := div_pos h.1 (show (0 : ℝ) < k by exact_mod_cast hk)
  refine ⟨min δ (L/k), lt_min hd he, ?_⟩
  intro s hst
  rw [Real.dist_eq] at hst
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hst
  exact hs (γ s) ((h.2.2 s t h₂.le).trans_lt h₁)

end Cycle

namespace Cycle

/-- Short isometries glue to a single straight segment on any real interval.
An overlap of two successive half-steps fixes the next point by its midpoint. -/
theorem extend_line {a b e : ℝ} (f : ℝ → ℂ) (hab : a < b) (he : 0 < e)
    (hf : ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b → y-x ≤ e → dist (f x) (f y) = y-x) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ s, a ≤ s → s ≤ b → f s = f a + ((s-a : ℝ) : ℂ) * v := by
  let d := min e (b-a) / 2
  have hd : 0 < d := by dsimp [d]; exact half_pos (lt_min he (sub_pos.mpr hab))
  have hide : 2*d ≤ e := by dsimp [d]; linarith [min_le_left e (b-a)]
  have hidb : 2*d ≤ b-a := by dsimp [d]; linarith [min_le_right e (b-a)]
  obtain ⟨v,hv,hv'⟩ := Boundary.straight (fun u => f (a+u)) (show 0 < 2*d by linarith)
    (by
      intro u hu hu'
      rw [hf _ _ (by linarith) (by linarith) (by linarith) (by linarith)]
      ring)
    (by
      intro u hu hu'
      rw [hf _ _ (by linarith) (by linarith) (by linarith) (by linarith)]
      linarith)
  refine ⟨v,hv,?_⟩
  have hbase : ∀ s, a ≤ s → s-a ≤ 2*d → f s = f a + ((s-a : ℝ) : ℂ) * v := by
    intro s hs hstep
    simpa using hv' (s-a) (sub_nonneg.mpr hs) hstep
  have hstep (n : ℕ) : ∀ s, a ≤ s → s ≤ b → s-a ≤ n*d →
      f s = f a + ((s-a : ℝ) : ℂ) * v := by
    induction n with
    | zero =>
      intro s hs _ h0
      simp only [Nat.cast_zero, zero_mul] at h0
      exact hbase s hs (by linarith)
    | succ n ih =>
      intro s hs hs' hcap
      by_cases hh : s-a ≤ 2*d
      · exact hbase s hs hh
      push_cast at hcap
      have hm : f (s-d) = AffineMap.lineMap (f (s-2*d)) (f s) (1/2 : ℝ) := by
        apply eq_lineMap_of_dist_eq_mul_of_dist_eq_mul
        · rw [hf _ _ (by linarith) (by linarith) (by linarith) (by linarith),
            hf _ _ (by linarith) (by linarith) (by linarith) (by linarith)]
          ring
        · rw [hf _ _ (by linarith) (by linarith) (by linarith) (by linarith),
            hf _ _ (by linarith) (by linarith) (by linarith) (by linarith)]
          ring
      rw [ih (s-d) (by linarith) (by linarith) (by linarith),
        ih (s-2*d) (by linarith) (by linarith) (by linarith),
        AffineMap.lineMap_apply_module', Complex.real_smul] at hm
      push_cast at hm ⊢
      linear_combination -2 * hm
  intro s hs hs'
  obtain ⟨n,hn⟩ := exists_nat_gt ((s-a) / d)
  exact hstep n s hs hs' ((div_lt_iff₀ hd).mp hn).le

variable {p k : ℕ} {γ : ℝ → Pt p} {L a b : ℝ}

theorem leg_line (h : IsKGeod p k γ L) (hk : 0 < k) (hab : a < b)
    (hi : ∀ x ∈ Set.Ioo a b, (γ x).1.val ∉ bdry p) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ s, a ≤ s → s ≤ b →
      (γ s).1.val = (γ a).1.val + ((s-a : ℝ) : ℂ) * v := by
  have he := div_pos h.1 (show (0 : ℝ) < k by exact_mod_cast hk)
  apply extend_line (fun x => (γ x).1.val) hab he
  intro x y hx hxy hy hcap
  have hh : |x-y| = y-x := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
  have hd := (h.2.2 x y (hh.le.trans hcap)).trans hh
  by_cases hb : (γ x).1.val ∈ bdry p
  · exact (Boundary.proj_eq _ _ hb).trans hd
  by_cases hc : (γ y).1.val ∈ bdry p
  · exact (proj_eq_right _ _ hc).trans hd
  by_cases hs : (γ x).2 = (γ y).2
  · rw [D, if_pos hs] at hd
    exact (dist_eq_norm _ _).trans hd
  have hclosed : ∀ z ∈ Set.Icc x y, (γ z).1.val ∉ bdry p := by
    rintro z ⟨hxz,hzy⟩
    rcases hxz.eq_or_lt with rfl | hxz'
    · exact hb
    rcases hzy.eq_or_lt with rfl | hzy'
    · exact hc
    exact hi z ⟨hx.trans_lt hxz', hzy'.trans_le hy⟩
  exact (hs (sheet_constant h hk isPreconnected_Icc hclosed
    (Set.left_mem_Icc.mpr hxy) (Set.right_mem_Icc.mpr hxy))).elim

end Cycle

theorem exists_boundary {p k : ℕ} {γ : ℝ → Pt p} {L : ℝ} (h : IsKGeod p k γ L)
    (hk : 0 < k) : ∃ t, (γ t).1.val ∈ bdry p := by
  by_contra! hn
  obtain ⟨v,hv,hl⟩ := Cycle.leg_line h hk h.1 (fun x _ => hn x)
  have hline := hl L h.1.le le_rfl
  rw [sub_zero, show (γ L).1.val = (γ 0).1.val by simpa using Cycle.periodic h 0,
    eq_comm, add_eq_left] at hline
  exact (mul_ne_zero (by exact_mod_cast h.1.ne' : (L : ℂ) ≠ 0)
    (norm_ne_zero_iff.mp (by rw [hv]; norm_num))) hline

namespace Cycle

variable {p k : ℕ} {γ : ℝ → Pt p} {L t : ℝ}

/-- The first boundary time strictly after a given one is separated by at least L/k. -/
theorem next_boundary (h : IsKGeod p k γ L) (hk : 0 < k) (ht : (γ t).1.val ∈ bdry p) :
    ∃ u : ℝ, (γ u).1.val ∈ bdry p ∧ L/k ≤ u - t ∧
      ∀ x ∈ Set.Ioo t u, (γ x).1.val ∉ bdry p := by
  let S := Set.Icc (t+L/k) (t+L) ∩ (fun z => (γ z).1.val) ⁻¹' bdry p
  have hs : IsCompact S := isCompact_Icc.inter_right
    (isClosed_frontier.preimage (continuous h hk))
  have hu : t+L ∈ S := by
    have hlo : L / (k : ℝ) ≤ L :=
      div_le_self h.1.le (by exact_mod_cast (show 1 ≤ k by omega))
    refine ⟨⟨by linarith, le_rfl⟩, ?_⟩
    change (γ (t+L)).1.val ∈ bdry p
    rwa [periodic h]
  obtain ⟨u,hm,hmin⟩ := hs.exists_isMinOn ⟨_,hu⟩ continuous_id.continuousOn
  refine ⟨u, hm.2, by linarith [hm.1.1], ?_⟩
  rintro x ⟨hlo,hhi⟩ hx
  by_cases hnear : x-t < L/k
  · exact Boundary.isolated h hk ht (sub_pos.mpr hlo) hnear (by simpa using hx)
  have hx' : x ∈ S := ⟨⟨by linarith, by linarith [hm.1.2]⟩,hx⟩
  exact hhi.not_ge (hmin hx')

/-- Index consecutive boundary encounters on an infinite ray. A period closes after
finitely many of them because their times are uniformly separated. -/
theorem orbit (h : IsKGeod p k γ L) (hk : 0 < k) :
    ∃ (n : ℕ) (u : ℕ → ℝ), 0 < n ∧ u n = u 0 + L ∧ StrictMono u ∧
      (∀ i, (γ (u i)).1.val ∈ bdry p) ∧
      (∀ i, L/k ≤ u (i+1) - u i) ∧
      ∀ i, ∀ x ∈ Set.Ioo (u i) (u (i+1)), (γ x).1.val ∉ bdry p := by
  classical
  obtain ⟨t₀,ht₀⟩ := exists_boundary h hk
  let T := {t : ℝ // (γ t).1.val ∈ bdry p}
  have step (s : T) : ∃ z : T, L/k ≤ z.val - s.val ∧
      ∀ x ∈ Set.Ioo s.val z.val, (γ x).1.val ∉ bdry p := by
    obtain ⟨v,hv,hs⟩ := next_boundary h hk s.property
    exact ⟨⟨v,hv⟩,hs⟩
  choose g hg using step
  let seq : ℕ → T := Nat.rec ⟨t₀, ht₀⟩ (fun _ a => g a)
  let u : ℕ → ℝ := fun i => (seq i).val
  have hb (i : ℕ) : (γ (u i)).1.val ∈ bdry p := (seq i).property
  have hl (i : ℕ) : L/k ≤ u (i+1) - u i := (hg (seq i)).1
  have hi (i : ℕ) : ∀ x ∈ Set.Ioo (u i) (u (i+1)), (γ x).1.val ∉ bdry p :=
    (hg (seq i)).2
  have he := div_pos h.1 (show (0 : ℝ) < k by exact_mod_cast hk)
  have hmono : StrictMono u := strictMono_nat_of_lt_succ fun i => by linarith [hl i]
  have hbound (i : ℕ) : u 0 + i * (L / (k : ℝ)) ≤ u i := by
    induction i with
    | zero => simp
    | succ i ih =>
      push_cast
      linarith [hl i]
  have ex : ∃ i, u 0 + L ≤ u i := by
    have hh := hbound k
    have hke : (k : ℝ) * (L / k) = L := by
      have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      field_simp
    exact ⟨k, by rwa [hke] at hh⟩
  let n := Nat.find ex
  have hn : u 0 + L ≤ u n := Nat.find_spec ex
  have hn₀ : 0 < n := by
    by_contra! hn'
    rw [show n = 0 by omega] at hn
    linarith [h.1]
  refine ⟨n,u,hn₀, le_antisymm ?_ hn,hmono,hb,hl,hi⟩
  by_contra! hlarge
  have hbefore : u (n-1) < u 0 + L :=
    lt_of_not_ge (Nat.find_min ex (show n-1 < n by omega))
  have hhit : (γ (u 0 + L)).1.val ∈ bdry p := by rw [periodic h]; exact hb 0
  exact hi (n-1) _ ⟨hbefore, by simpa only [Nat.sub_add_cancel hn₀] using hlarge⟩ hhit

end Cycle

namespace Cycle

private lemma even_return {n : ℕ} {f : ℕ → Bool} (h : ∀ i, f i ≠ f (i+1))
    (hret : f n = f 0) : Even n := by
  have hm (i : ℕ) : f (i+1+1) = f i := by
    have h₁ := h i
    have h₂ := h (i+1)
    cases ha : f i <;> cases hb : f (i+1) <;> cases hc : f (i+1+1) <;> simp_all
  have he (i : ℕ) : f (i+i) = f 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [show i+1+(i+1) = i+i+1+1 by omega, hm, ih]
  rcases Nat.even_or_odd n with h₁ | ⟨a,ha⟩
  · exact h₁
  · exact (h (a+a) ((he a).trans (by simpa only [ha,two_mul] using hret.symm))).elim

end Cycle

theorem exists_cycle {p k : ℕ} {γ : ℝ → Pt p} {L : ℝ} (h : IsKGeod p k γ L)
    (hk : 0 < k) : Nonempty (Cycle p k γ L) := by
  classical
  obtain ⟨n,u,hn,hper,hu,hb,hlen,hi⟩ := Cycle.orbit h hk
  have he := div_pos h.1 (show (0 : ℝ) < k by exact_mod_cast hk)
  let d := L / (k : ℝ) / 2
  have hd : 0 < d := half_pos he
  have hf (i : ℕ) : u i + d < u (i+1) := by unfold d; linarith [hlen i]
  have hg (i : ℕ) : u i < u (i+1) - d := by unfold d; linarith [hlen i]
  have hu' (i : ℕ) : u i < u (i+1) := hu (Nat.lt_succ_self _)
  choose v hv line using fun i => Cycle.leg_line h hk (hu' i) (hi i)
  let c : ℕ → Bool := fun i => (γ (u i + d)).2
  have hmid (i : ℕ) : u i + d ∈ Set.Ioo (u i) (u (i+1)) :=
    ⟨lt_add_of_pos_right _ hd, hf i⟩
  have hs (i : ℕ) (s : ℝ) (hs : u i < s) (ht : s < u (i+1)) :
      (γ s).1.val ∉ bdry p ∧ (γ s).2 = c i :=
    ⟨hi i s ⟨hs,ht⟩, Cycle.sheet_constant h hk isPreconnected_Ioo (hi i) ⟨hs,ht⟩ (hmid i)⟩
  have hsw (i : ℕ) : c i ≠ c (i+1) := by
    have hne := Boundary.sheet_ne h hk (hb (i+1)) hd hd (by unfold d; linarith)
    rw [(hs i _ (hg i) (sub_lt_self _ hd)).2] at hne
    exact hne
  have hret : c n = c 0 := by
    dsimp only [c]
    rw [hper, show u 0 + L + d = u 0 + d + L by ring]
    exact Cycle.periodic_sheet h (hi 0 _ (hmid 0))
  have heven := Cycle.even_return hsw hret
  have wrap (i j : Fin n) (hw : (i.val+1)%n = j.val) :
      c (i.val+1) = c j.val ∧ ∀ s : ℝ,
        (γ (u (i.val+1)+s)).1.val = (γ (u j.val+s)).1.val := by
    by_cases hlast : i.val+1 = n
    · rw [hlast, Nat.mod_self] at hw
      rw [hlast, ← hw, hper]
      refine ⟨hret, ?_⟩
      intro s
      rw [show u 0 + L + s = u 0 + s + L by ring, Cycle.periodic h]
    · rw [Nat.mod_eq_of_lt (by omega : i.val+1 < n)] at hw
      rw [hw]
      exact ⟨rfl, fun _ => rfl⟩
  refine ⟨⟨n,hn,heven,fun i => u i.val,fun i => v i.val,fun i => c i.val,hper,
    fun _ _ hh => hu (show _ < _ from hh), fun i => hb i.val,
    fun i => hlen i.val,fun i => hv i.val,fun i => line i.val,
    fun i => hs i.val, ?_, ?_⟩⟩
  · intro i j hw
    exact (hsw i.val).trans_eq (wrap i j hw).1
  intro i j hw s hs₀ hse
  change (γ (u (i.val+1)-s)).1.val =
      (γ (u (i.val+1))).1.val - (s : ℂ) * v i.val ∧
    (γ (u (i.val+1)+s)).1.val =
      (γ (u (i.val+1))).1.val + (s : ℂ) * v j.val
  constructor
  · rw [line i.val _ (by linarith [hlen i.val]) (by linarith),
      line i.val _ (hu' i.val).le le_rfl]
    push_cast
    ring
  · have hw₀ := (wrap i j hw).2 0
    simp only [add_zero] at hw₀
    rw [(wrap i j hw).2 s, hw₀, line j.val _ (by linarith) (by linarith [hlen j.val]),
      add_sub_cancel_left]

end

end PrimePolygon

namespace PrimePolygon

noncomputable section

namespace Potential

/-- Half a unit per leg, sharing the contribution equally at equality. -/
def mass (z t : ℝ) : ℝ := if z < t then 1/2 else if z = t then 1/4 else 0

def flag (z t : ℝ) : ℤ := if z < t then 1 else 0

variable {n : ℕ} {z a b t δ : ℝ}

lemma mass_lo (h : t < z) : mass z t = 0 :=
  by simp [mass, h.not_gt, h.ne']

lemma mass_hi (h : z < t) : mass z t = 1/2 :=
  by simp [mass, h]

lemma mass_mono (z : ℝ) : Monotone (mass z) := by
  intro x y hx
  unfold mass
  split_ifs <;> first | linarith | grind

lemma mass_flat (hc : δ ≤ |z-a|) : Flat (mass z) δ a := by
  intro t ht
  obtain ⟨h₁,h₂⟩ := abs_lt.mp ht
  rcases le_abs.mp hc with hl | hr
  · rw [mass_lo (by linarith : t < z), mass_lo (by linarith : a < z)]
  · rw [mass_hi (by linarith : z < t), mass_hi (by linarith : z < a)]

lemma mass_flag (ha : z ≠ a) : mass z a = (flag z a : ℝ) / 2 := by
  rcases ha.lt_or_gt with h | h
  · simp [mass,flag,h]
  · simp [mass_lo h,flag,h.not_gt]

lemma mass_compl (z t c : ℝ) : mass z t + mass (c-z) (c-t) = 1/2 := by
  rcases lt_trichotomy z t with h | rfl | h
  · rw [mass_hi h, mass_lo (by linarith : c-t < c-z), add_zero]
  · norm_num [mass]
  · rw [mass_lo h, mass_hi (by linarith : c-z < c-t), zero_add]

/-- The defect in the reflection relation for a single leg. -/
def defect (a b t z : ℝ) :=
  (mass z t + mass z (a+b-t)) - (mass z a + mass z b)

lemma defect_cancel (a b t z : ℝ) :
    defect a b t z + defect a b t (a+b-z) = 0 := by
  have h₁ := mass_compl z t (a+b)
  have h₂ := mass_compl z (a+b-t) (a+b)
  have h₃ := mass_compl z a (a+b)
  have h₄ := mass_compl z b (a+b)
  rw [sub_sub_cancel] at h₂
  rw [add_sub_cancel_left] at h₃
  rw [add_sub_cancel_right] at h₄
  unfold defect
  linarith

lemma defect_weight (h : (a ≤ t ∧ t ≤ b) ∨ (b ≤ t ∧ t ≤ a))
    (ha : z ≠ a) (hb : z ≠ b) :
    ((flag z b - flag z a : ℤ) : ℝ) * defect a b t z =
      (if a ≤ b then (1 : ℝ) else -1) * defect a b t z := by
  rcases ha.lt_or_gt with h₁ | h₁ <;> rcases hb.lt_or_gt with h₂ | h₂
  · have hl : z < t := by rcases h with h|h <;> linarith
    have hr : z < a+b-t := by rcases h with h|h <;> linarith
    simp [defect,mass_hi hl,mass_hi hr,mass_hi h₁,mass_hi h₂]
  · simp [flag,h₁,h₂.not_gt,not_le.mpr (h₂.trans h₁)]
  · simp [flag,h₁.not_gt,h₂,(h₁.trans h₂).le]
  · have hl : t < z := by rcases h with h|h <;> linarith
    have hr : a+b-t < z := by rcases h with h|h <;> linarith
    simp [defect,mass_lo hl,mass_lo hr,mass_lo h₁,mass_lo h₂]

def total (y : Fin n → ℝ) (t : ℝ) := ∑ i, mass (y i) t

lemma jump (y : Fin n → ℝ) (w : Fin n → ℤ)
    (ha : ∀ i, y i ≠ a) (hb : ∀ i, y i ≠ b)
    (hw : ∀ i, flag (y i) b - flag (y i) a = w i + w ((finRotate n).symm i)) :
    total y b - total y a = ((∑ i, w i : ℤ) : ℝ) := by
  have aux : total y b - total y a =
      ((∑ i, (w i + w ((finRotate n).symm i)) : ℤ) : ℝ) / 2 := by
    rw [total, total, ← Finset.sum_sub_distrib, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hw, mass_flag (hb i), mass_flag (ha i), Int.cast_sub, sub_div]
  rw [aux, Finset.sum_add_distrib, Equiv.sum_comp, Int.cast_add]
  ring

lemma reflect_total (y : Fin n → ℝ) (w : Fin n → ℤ)
    (ha : ∀ i, y i ≠ a) (hb : ∀ i, y i ≠ b)
    (hw : ∀ i, flag (y i) b - flag (y i) a = w i + w ((finRotate n).symm i))
    (hf : ∀ i, w i ≠ 0 → y i + y (finRotate n i) = a+b) :
    Mirror (total y) a b := by
  intro t ht
  let g := defect a b t
  have hi :
      (∑ i, ((w ((finRotate n).symm i) : ℝ) * g (y i))) =
      ∑ i, ((w i : ℝ) * g (y (finRotate n i))) := by
    rw [← Equiv.sum_comp (finRotate n) (fun i => (w ((finRotate n).symm i) : ℝ) * g (y i))]
    simp only [Equiv.symm_apply_apply]
  have hzero : (∑ i, ((flag (y i) b - flag (y i) a : ℤ) : ℝ) * g (y i)) = 0 := by
    simp_rw [hw, Int.cast_add, add_mul]
    rw [Finset.sum_add_distrib, hi, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hz : w i = 0
    · simp [hz]
    have he : y (finRotate n i) = a+b-y i := by linarith [hf i hz]
    rw [he, ← mul_add, defect_cancel, mul_zero]
  have hsum : (∑ i, g (y i)) = 0 := by
    have hmul : (if a ≤ b then (1 : ℝ) else -1) * (∑ i, g (y i)) = 0 := by
      rw [Finset.mul_sum]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hzero
      exact (defect_weight ht (ha i) (hb i)).symm
    split at hmul <;> simpa using hmul
  simpa only [g, defect, Finset.sum_sub_distrib, Finset.sum_add_distrib, sub_eq_zero,
    total] using hsum

end Potential

namespace Potential

/-- Every next step preserves the color, so the whole cycle has one color. -/
lemma oneColor {n : ℕ} (hn : 0 < n) (c : Fin n → Bool)
    (hc : ∀ i, c i = c (finRotate n i)) : ∃ e, ∀ i, c i = e := by
  cases n with
  | zero => omega
  | succ n =>
    refine ⟨c 0, ?_⟩
    rintro ⟨k,hk⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk' : k < n := by omega
      have h := hc ⟨k,hk'.trans_le n.le_succ⟩
      rw [finRotate_of_lt hk'] at h
      exact h.symm.trans (ih _)

lemma tagged_total {n : ℕ} (y : Fin n → ℝ) (C : ℝ → Bool) (e : Bool)
    (hc : ∀ i, C (y i) = e) (s t : ℝ) : Tagged (total y) C e s t := by
  intro a b _ hab _ he
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hl : y i < a
  · rw [mass_hi hl, mass_hi (hl.trans_le hab)]
  have hr : b < y i := by
    by_contra! h
    exact he _ (not_lt.mp hl) h (hc i)
  rw [mass_lo hr, mass_lo (hab.trans_lt hr)]

end Potential

open Potential in
/-- Assemble the transverse potential from one periodic list of legs.
Its additive constant is fixed by F (T 0) = 0. -/
theorem exists_potential {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (T : ℕ → ℝ) (y : Fin n → ℝ) (j : Fin n → ℕ) (σ : Fin n → ℤ) (δ : ℝ)
    (hδ : 0 < δ) (hT : T p = T 0) (hj : ∀ i, j i < p)
    (hclear : ∀ i r, r < p → δ ≤ |y i - T r|)
    (hflip : ∀ i, y i + y (finRotate n i) = T (j i) + T (j i + 1))
    (hside : ∀ i, (T (j i) < y i ∧ y i < T (j i + 1)) ∨
      (T (j i + 1) < y i ∧ y i < T (j i)))
    (hcount : ∀ r, r < p → ∀ i,
      (if y i < T (r+1) then (1 : ℤ) else 0) - (if y i < T r then (1 : ℤ) else 0) =
        (if j i = r then σ i else 0) +
        (if j ((finRotate n).symm i) = r then σ ((finRotate n).symm i) else 0)) :
    ∃ F : ℝ → ℝ, Monotone F ∧ F (T 0) = 0 ∧
      (∀ r, r < p → Mirror F (T r) (T (r+1))) ∧
      (∀ r, r ≤ p → Flat F δ (T r)) ∧
      (∀ r, r ≤ p → ∃ z : ℤ, F (T r) = z) ∧
      (∀ r, r < p → F (T (r+1)) - F (T r) =
        ((∑ i : Fin n, if j i = r then σ i else 0 : ℤ) : ℝ)) ∧
      ∀ C, (∀ r, r < p → Shade C (T r) (T (r+1))) →
        ∃ e, ∀ s t, Tagged F C e s t := by
  let M := total y
  let F : ℝ → ℝ := fun t => M t - M (T 0)
  have hsep (i : Fin n) (r : ℕ) (hr : r ≤ p) : δ ≤ |y i - T r| := by
    rcases hr.eq_or_lt with rfl | hr'
    · rw [hT]
      exact hclear i 0 hp
    · exact hclear i r hr'
  have hne (r : ℕ) (hr : r ≤ p) (i : Fin n) : y i ≠ T r := by
    exact sub_ne_zero.mp (abs_pos.mp (hδ.trans_le (hsep i r hr)))
  let w : ℕ → Fin n → ℤ := fun r i => if j i = r then σ i else 0
  have hw (r : ℕ) (hr : r < p) (i : Fin n) :
      flag (y i) (T (r+1)) - flag (y i) (T r) = w r i + w r ((finRotate n).symm i) :=
    hcount r hr i
  have hdiff (r : ℕ) (hr : r < p) :
      F (T (r+1)) - F (T r) = ((∑ i, w r i : ℤ) : ℝ) := by
    dsimp only [F,M]
    rw [sub_sub_sub_cancel_right]
    exact jump y (w r) (hne r hr.le) (hne _ hr) (hw r hr)
  have hzero : F (T 0) = 0 := sub_self _
  refine ⟨F,?_,hzero,?_,?_,?_,hdiff,?_⟩
  · intro x z h
    exact sub_le_sub (Finset.sum_le_sum fun i _ => mass_mono (y i) h) le_rfl
  · intro r hr t ht
    have hs : ∀ i, w r i ≠ 0 → y i + y (finRotate n i) = T r + T (r+1) := by
      intro i hi
      have hji : j i = r := by
        by_contra h
        exact hi (by simp [w,h])
      simpa only [hji] using hflip i
    have h := reflect_total y (w r) (hne r hr.le) (hne _ hr) (hw r hr) hs t ht
    dsimp only [F,M]
    linarith only [h]
  · intro r hr t ht
    refine congrArg (fun x => x - M (T 0)) ?_
    exact Finset.sum_congr rfl fun i _ => mass_flat (hsep i _ hr) t ht
  · intro r hr
    induction r with
    | zero => exact ⟨0, by simpa using hzero⟩
    | succ r ih =>
      obtain ⟨z,hz⟩ := ih (by omega)
      refine ⟨(∑ i, w r i) + z, ?_⟩
      rw [Int.cast_add, ← hdiff r hr, ← hz, sub_add_cancel]
  · intro C hC
    obtain ⟨e,he⟩ := oneColor hn (fun i => C (y i)) (by
      intro i
      have hh : y (finRotate n i) = T (j i) + T (j i + 1) - y i := by linarith [hflip i]
      rw [hh]
      apply hC _ (hj i)
      rcases hside i with ⟨hl,hr⟩ | ⟨hl,hr⟩
      · exact Or.inl ⟨hl.le,hr.le⟩
      · exact Or.inr ⟨hl.le,hr.le⟩)
    refine ⟨e, ?_⟩
    intro s t x z hs hxz ht hz
    exact congrArg (fun a => a - M (T 0))
      (tagged_total y C e he s t x z hs hxz ht hz)

end

end PrimePolygon

namespace OMA.PolyGeo

open OMA.S_arxiv_1909_09275
open scoped ComplexConjugate
noncomputable section

def α (p : ℕ) : ℝ := Real.pi / p
def u (p : ℕ) : ℂ := Complex.exp ((α p : ℂ) * Complex.I)
def normal (p i : ℕ) : ℂ := vtx p i * u p
def tangent (p i : ℕ) : ℂ := normal p i * Complex.I
def height (p i : ℕ) (x : ℂ) : ℝ := Real.cos (α p) - (conj (normal p i) * x).re
def reflect (p i : ℕ) (x : ℂ) : ℂ := -(normal p i)^2 * conj x

variable {p : ℕ} {x : ℂ}

lemma α_pos (hp : 3 ≤ p) : 0 < α p := by
  have : 0 < p := by omega
  unfold α
  positivity

lemma α_le (hp : 3 ≤ p) : α p ≤ Real.pi / 3 :=
  div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hp)

lemma sin_pos (hp : 3 ≤ p) : 0 < Real.sin (α p) :=
  Real.sin_pos_of_pos_of_lt_pi (α_pos hp) (by linarith [α_le hp, Real.pi_pos])

lemma cos_pos (hp : 3 ≤ p) : 0 < Real.cos (α p) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [α_pos hp, Real.pi_pos], by linarith [α_le hp, Real.pi_pos]⟩

lemma u_re (p : ℕ) : (u p).re = Real.cos (α p) := Complex.exp_ofReal_mul_I_re _
lemma u_im (p : ℕ) : (u p).im = Real.sin (α p) := Complex.exp_ofReal_mul_I_im _
lemma norm_u (p : ℕ) : ‖u p‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma u_sq (p : ℕ) : (u p)^2 = vtx p 1 := by
  unfold u α vtx
  rw [sq, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma vtx_zero (p : ℕ) : vtx p 0 = 1 := by simp [vtx]

lemma vtx_add (p i j : ℕ) : vtx p (i+j) = vtx p i * vtx p j := by
  unfold vtx
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma vtx_pow (p i : ℕ) : vtx p i = (vtx p 1)^i := by
  induction i with
  | zero => rw [vtx_zero, pow_zero]
  | succ i ih => rw [vtx_add, pow_succ, ih]

lemma vtx_period (hp : 3 ≤ p) (i : ℕ) : vtx p (i+p) = vtx p i := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  rw [vtx_add, show vtx p p = 1 by
    unfold vtx
    rw [mul_div_cancel_right₀ _ hp', Complex.exp_two_pi_mul_I], mul_one]

lemma vtx_mod (hp : 3 ≤ p) (i : ℕ) : vtx p (i%p) = vtx p i := by
  have hv : ∀ k : ℕ, vtx p (i%p + p*k) = vtx p (i%p) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, vtx_period hp, ih]
  simpa only [Nat.mod_add_div] using (hv (i / p)).symm

lemma vtx_exp (p i : ℕ) : vtx p i = Complex.exp (((2 * i * α p : ℝ) : ℂ) * Complex.I) := by
  unfold vtx α
  congr 1
  push_cast
  ring

lemma norm_vtx (p i : ℕ) : ‖vtx p i‖ = 1 := by
  rw [vtx_exp, Complex.norm_exp_ofReal_mul_I]

lemma norm_normal (p i : ℕ) : ‖normal p i‖ = 1 := by
  rw [normal, norm_mul, norm_vtx, norm_u, mul_one]

lemma norm_tangent (p i : ℕ) : ‖tangent p i‖ = 1 := by
  rw [tangent, norm_mul, norm_normal, Complex.norm_I, mul_one]

lemma conj_normal_mul (p i : ℕ) : conj (normal p i) * normal p i = 1 := by
  rw [Complex.conj_mul', norm_normal]
  norm_num

lemma normal_ne_zero (p i : ℕ) : normal p i ≠ 0 := by
  intro h
  have := norm_normal p i
  simp [h] at this

lemma normal_vtx (p i : ℕ) : conj (normal p i) * vtx p i = conj (u p) := by
  rw [normal, map_mul, mul_right_comm, Complex.conj_mul', norm_vtx]
  simp

lemma normal_vtx_succ (p i : ℕ) : conj (normal p i) * vtx p (i+1) = u p := by
  rw [vtx_add, ← u_sq, sq, ← mul_assoc, ← mul_assoc, normal_vtx,
    Complex.conj_mul', norm_u]
  simp

lemma transform_smul (a z : ℂ) (c : ℝ) : a * (c • z) = c • (a * z) := by
  simp only [Complex.real_smul]
  ring

lemma vtx_sub (p i : ℕ) : vtx p (i+1) - vtx p i =
    (2 * Real.sin (α p) : ℝ) • tangent p i := by
  apply mul_left_cancel₀ (show conj (normal p i) ≠ 0 from (map_ne_zero _).mpr (normal_ne_zero p i))
  rw [mul_sub, normal_vtx, normal_vtx_succ, tangent, transform_smul, ← mul_assoc,
    conj_normal_mul, one_mul]
  apply Complex.ext <;> simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.I_re, Complex.I_im, u_im] <;> ring

lemma vtx_sum (p i : ℕ) : vtx p i + vtx p (i+1) =
    (2 * Real.cos (α p) : ℝ) • normal p i := by
  apply mul_left_cancel₀ (show conj (normal p i) ≠ 0 from (map_ne_zero _).mpr (normal_ne_zero p i))
  rw [mul_add, normal_vtx, normal_vtx_succ, transform_smul, conj_normal_mul]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.one_re, Complex.one_im, u_re] <;> ring

lemma reflect_normal (p i : ℕ) : reflect p i (normal p i) = -normal p i := by
  rw [reflect, neg_mul, mul_comm, sq, ← mul_assoc, conj_normal_mul, one_mul]

lemma reflect_tangent (p i : ℕ) : reflect p i (tangent p i) = tangent p i := by
  rw [reflect, tangent, map_mul, Complex.conj_I, ← mul_assoc]
  change reflect p i (normal p i) * -Complex.I = _
  rw [reflect_normal, neg_mul_neg]

lemma reflect_eq (p i : ℕ) (z : ℂ) : reflect p i z =
    z - (2 * (conj (normal p i) * z).re : ℝ) • normal p i := by
  have hr : ∀ y : ℂ, ((2*y.re : ℝ) : ℂ) = y + conj y := by
    intro y
    apply Complex.ext <;> simp
    ring
  rw [Complex.real_smul, hr, map_mul, starRingEnd_self_apply, add_mul,
    mul_right_comm (conj _) z, conj_normal_mul, reflect]
  ring

lemma norm_reflect (p i : ℕ) (z : ℂ) : ‖reflect p i z‖ = ‖z‖ := by
  simp [reflect, norm_pow, norm_normal]

lemma poly_closed (p : ℕ) : IsClosed (poly p) :=
  (Set.Finite.isCompact_convexHull (𝕜 := ℝ)
    (Set.finite_range fun j : Fin p => vtx p j)).isClosed

lemma vtx_mem (hp : 3 ≤ p) (i : ℕ) : vtx p i ∈ poly p := by
  rw [← vtx_mod hp i]
  exact subset_convexHull ℝ _ ⟨⟨i % p, Nat.mod_lt _ (by omega)⟩, rfl⟩

lemma height_left (p i : ℕ) : height p i (vtx p i) = 0 := by
  rw [height, normal_vtx, Complex.conj_re, u_re, sub_self]

lemma height_right (p i : ℕ) : height p i (vtx p (i+1)) = 0 := by
  rw [height, normal_vtx_succ, u_re, sub_self]

end
end OMA.PolyGeo

namespace OMA.PolyGeo

open OMA.S_arxiv_1909_09275
open scoped ComplexConjugate
noncomputable section
variable {p : ℕ} {x : ℂ}

lemma vtx_shift (hp : 3 ≤ p) (i j : ℕ) : ∃ k < p, vtx p j = vtx p (i+k) := by
  have hi := Nat.mod_lt i (show 0 < p by omega)
  have hj := Nat.mod_lt j (show 0 < p by omega)
  by_cases h : i%p ≤ j%p
  · refine ⟨j%p - i%p, by omega, ?_⟩
    rw [vtx_add, ← vtx_mod hp i, ← vtx_add, Nat.add_sub_of_le h, vtx_mod hp]
  · refine ⟨j%p + p - i%p, by omega, ?_⟩
    rw [vtx_add, ← vtx_mod hp i, ← vtx_add, Nat.add_sub_of_le (by omega),
      vtx_period hp, vtx_mod hp]

lemma height_vtx_pos (hp : 3 ≤ p) (i j : ℕ) (h₁ : vtx p j ≠ vtx p i)
    (h₂ : vtx p j ≠ vtx p (i+1)) : 0 < height p i (vtx p j) := by
  obtain ⟨k,hk,h⟩ := vtx_shift hp i j
  have hk₂ : 2 ≤ k := by
    by_contra! hh
    interval_cases k
    · exact h₁ h
    · exact h₂ h
  have hkR : 2 ≤ (k : ℝ) := by exact_mod_cast hk₂
  have kpR : (k : ℝ) < p := by exact_mod_cast hk
  have ha := α_pos hp
  have hpR : 0 < (p : ℝ) := by linarith
  have hπ : (p : ℝ) * α p = Real.pi := by
    rw [α, mul_div_cancel₀ _ hpR.ne']
  have hh : 0 < (k : ℝ)*α p := mul_pos (by linarith) ha
  have hh' : (k : ℝ)*α p < Real.pi := by
    rw [← hπ]
    exact mul_lt_mul_of_pos_right kpR ha
  have s1 := Real.sin_pos_of_pos_of_lt_pi hh hh'
  have s2 := Real.sin_pos_of_pos_of_lt_pi
    (show 0 < ((k : ℝ)-1)*α p from mul_pos (by linarith) ha) (by nlinarith)
  rw [h, height, vtx_add, ← mul_assoc, normal_vtx, vtx_exp, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, u_re, u_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  rw [show Real.cos (α p) * Real.cos (2 * (k : ℝ) * α p) -
      -Real.sin (α p) * Real.sin (2 * (k : ℝ) * α p) =
      Real.cos (2 * (k : ℝ) * α p - α p) by rw [Real.cos_sub]; ring,
    Real.cos_sub_cos,
    show (α p + (2 * (k : ℝ) * α p - α p)) / 2 = (k : ℝ) * α p by ring,
    show (α p - (2 * (k : ℝ) * α p - α p)) / 2 = -(((k : ℝ)-1) * α p) by ring,
    Real.sin_neg]
  nlinarith [mul_pos s1 s2]

lemma height_affine (p i : ℕ) (x y : ℂ) (a b : ℝ) (hab : a+b=1) :
    height p i (a • x + b • y) = a * height p i x + b * height p i y := by
  unfold height
  rw [mul_add, transform_smul, transform_smul, Complex.add_re, Complex.smul_re,
    Complex.smul_re, smul_eq_mul, smul_eq_mul]
  linear_combination -(Real.cos (α p)) * hab

lemma height_nonneg (hp : 3 ≤ p) (i : ℕ) (hx : x ∈ poly p) : 0 ≤ height p i x := by
  have hs : Set.range (fun j : Fin p => vtx p j) ⊆ {y | 0 ≤ height p i y} := by
    rintro _ ⟨j,rfl⟩
    change 0 ≤ height p i (vtx p j)
    by_cases h₁ : vtx p j = vtx p i
    · rw [h₁, height_left]
    by_cases h₂ : vtx p j = vtx p (i+1)
    · rw [h₂, height_right]
    exact (height_vtx_pos hp i j h₁ h₂).le
  have hc : Convex ℝ {y | 0 ≤ height p i y} := by
    intro y hy z hz a b ha hb hab
    change 0 ≤ height p i (a • y + b • z)
    rw [height_affine _ _ _ _ _ _ hab]
    exact add_nonneg (mul_nonneg ha hy) (mul_nonneg hb hz)
  exact convexHull_min hs hc hx

lemma vtx_one_ne (hp : 3 ≤ p) : vtx p 1 ≠ 1 := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi
    (show 0 < 2 * (1 : ℝ) * α p by linarith [α_pos hp]) (by linarith [α_le hp, Real.pi_pos])
  intro h
  rw [vtx_exp] at h
  have h' := congrArg Complex.im h
  rw [Complex.exp_ofReal_mul_I_im, Nat.cast_one, Complex.one_im] at h'
  exact hsin.ne' h'

lemma zero_mem (hp : 3 ≤ p) : (0 : ℂ) ∈ poly p := by
  have hn : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hs : ∑ i ∈ Finset.range p, vtx p i = 0 := by
    have h := geom_sum_mul (vtx p 1) p
    rw [← vtx_pow, show vtx p p = 1 by simpa [vtx_zero] using vtx_period hp 0, sub_self] at h
    have := (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr (vtx_one_ne hp))
    rw [Finset.sum_congr rfl (fun i _ => vtx_pow p i)]
    exact this
  have hv : Convex ℝ (poly p) := convex_convexHull _ _
  have hmem := hv.sum_mem (t := Finset.range p) (w := fun _ => (p : ℝ)⁻¹)
    (z := vtx p) (fun _ _ => by positivity)
    (by simp [hn.ne']) (fun i _ => vtx_mem hp i)
  rwa [← Finset.smul_sum, hs, smul_zero] at hmem

lemma normal_succ (p i : ℕ) : normal p (i+1) = normal p i * vtx p 1 := by
  rw [normal, vtx_add, normal, mul_right_comm]

lemma normal_prev (hp : 3 ≤ p) (i : ℕ) :
    normal p (i + p - 1) = normal p i * conj (vtx p 1) := by
  have h : normal p (i + p - 1) * vtx p 1 = normal p i := by
    rw [← normal_succ, show i + p - 1 + 1 = i + p by omega, normal, vtx_period hp, normal]
  conv_rhs => rw [← h, mul_assoc, mul_comm (vtx p 1), Complex.conj_mul', norm_vtx]
  simp

lemma normal_mod (hp : 3 ≤ p) (i : ℕ) : normal p (i % p) = normal p i := by
  rw [normal, vtx_mod hp, normal]

/-- A supporting normal with maximal scalar product spans a triangular sector with its endpoints. -/
lemma sector_coords (hp : 3 ≤ p) (i : ℕ)
    (hm : ∀ j : ℕ, (conj (normal p j) * x).re ≤ (conj (normal p i) * x).re) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b = (conj (normal p i) * x).re / Real.cos (α p) ∧
      a • vtx p i + b • vtx p (i+1) = x := by
  let z := conj (normal p i) * x
  have hr := hm (i+1)
  have hl := hm (i+p-1)
  rw [normal_succ, map_mul, mul_comm (conj _), mul_assoc] at hr
  rw [normal_prev hp, map_mul, starRingEnd_self_apply, mul_comm (conj _), mul_assoc] at hl
  change (conj (vtx p 1) * z).re ≤ z.re at hr
  change (vtx p 1 * z).re ≤ z.re at hl
  have hc := cos_pos hp
  have hs := sin_pos hp
  have hu : (u p).re ^ 2 + (u p).im ^ 2 = 1 := by
    rw [u_re, u_im, add_comm, Real.sin_sq_add_cos_sq]
  rw [u_re, u_im] at hu
  rw [Complex.mul_re (conj _), Complex.conj_re, Complex.conj_im, ← u_sq, sq, Complex.mul_re,
    Complex.mul_im, u_re, u_im] at hr
  rw [Complex.mul_re _ z, ← u_sq, sq, Complex.mul_re, Complex.mul_im, u_re, u_im] at hl
  have ha : z.im / Real.sin (α p) ≤ z.re / Real.cos (α p) := by
    rw [div_le_div_iff₀ hs hc]
    apply le_of_mul_le_mul_left _ hs
    nlinarith only [hr, congrArg (fun r : ℝ => r*z.re) hu]
  have hb : -(z.im / Real.sin (α p)) ≤ z.re / Real.cos (α p) := by
    rw [← neg_div, div_le_div_iff₀ hs hc]
    apply le_of_mul_le_mul_left _ hs
    nlinarith only [hl, congrArg (fun r : ℝ => r*z.re) hu]
  refine ⟨(z.re / Real.cos (α p) - z.im / Real.sin (α p))/2,
      (z.re / Real.cos (α p) + z.im / Real.sin (α p))/2, by linarith, by linarith, ?_, ?_⟩
  · change _ = z.re / Real.cos (α p)
    ring
  · apply mul_left_cancel₀ (show conj (normal p i) ≠ 0 from (map_ne_zero _).mpr (normal_ne_zero p i))
    rw [mul_add, transform_smul, transform_smul, normal_vtx, normal_vtx_succ]
    change _ = z
    apply Complex.ext
    · simp only [Complex.add_re, Complex.smul_re, Complex.conj_re, u_re, smul_eq_mul]
      field_simp
      ring
    · simp only [Complex.add_im, Complex.smul_im, Complex.conj_im, u_im, smul_eq_mul]
      field_simp
      ring

lemma height_eq_zero_iff (hp : 3 ≤ p) (i : ℕ) (hx : x ∈ poly p) :
    height p i x = 0 ↔ x ∈ segment ℝ (vtx p i) (vtx p (i+1)) := by
  constructor
  · intro hz
    have hi := (sub_eq_zero.mp hz).symm
    obtain ⟨a,b,ha,hb,hs,he⟩ := sector_coords (x := x) hp i (fun j => by
      rw [hi]
      exact sub_nonneg.mp (height_nonneg hp j hx))
    rw [hi, div_self (cos_pos hp).ne'] at hs
    exact ⟨a,b,ha,hb,hs,he⟩
  · rintro ⟨a,b,ha,hb,hs,rfl⟩
    rw [height_affine _ _ _ _ _ _ hs, height_left, height_right]
    ring

lemma mem_poly_iff (hp : 3 ≤ p) : x ∈ poly p ↔ ∀ i : ℕ, 0 ≤ height p i x := by
  refine ⟨fun hx i => height_nonneg hp i hx, fun hx => ?_⟩
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image (Finset.range p)
    (fun j => (conj (normal p j) * x).re) (Finset.nonempty_range_iff.mpr (by omega))
  have hmax : ∀ j : ℕ, (conj (normal p j) * x).re ≤ (conj (normal p i) * x).re := by
    intro j
    simpa only [normal_mod hp] using
      hm (j%p) (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
  obtain ⟨a,b,ha,hb,hs,he⟩ := sector_coords hp i hmax
  have hsum : a+b ≤ 1 := by
    rw [hs, div_le_one (cos_pos hp)]
    exact sub_nonneg.mp (hx i)
  have hv : Convex ℝ (poly p) := convex_convexHull _ _
  rw [← he]
  by_cases h : a+b=0
  · rw [show a = 0 by linarith, show b=0 by linarith, zero_smul, zero_smul, add_zero]
    exact zero_mem hp
  have hm := hv (vtx_mem hp i) (vtx_mem hp (i+1))
    (div_nonneg ha (add_nonneg ha hb)) (div_nonneg hb (add_nonneg ha hb))
    (by rw [← add_div, div_self h])
  have hm' := hv hm (zero_mem hp) (add_nonneg ha hb) (sub_nonneg.mpr hsum) (by ring)
  rwa [smul_zero, add_zero, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h,
    mul_div_cancel₀ _ h] at hm'

lemma height_shift (p i : ℕ) (x d : ℂ) (r : ℝ) :
    height p i (x + r • d) = height p i x - r * (conj (normal p i) * d).re := by
  rw [height, height, mul_add, transform_smul, Complex.add_re, Complex.smul_re, smul_eq_mul]
  ring

lemma mem_interior_iff (hp : 3 ≤ p) : x ∈ interior (poly p) ↔ ∀ i : ℕ, 0 < height p i x := by
  constructor
  · intro hx i
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    have hy : x + (r/2) • normal p i ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), norm_normal, mul_one]
      linarith
    have hh := height_nonneg hp i (hb hy)
    rw [height_shift, conj_normal_mul, Complex.one_re] at hh
    linarith
  · intro hx
    refine mem_interior.mpr ⟨⋂ i : Fin p, {y : ℂ | 0 < height p i y}, ?_, ?_, ?_⟩
    · intro y hy
      refine (mem_poly_iff hp).mpr fun i => ?_
      have h : 0 < height p (i%p) y :=
        Set.mem_iInter.mp hy ⟨i%p, Nat.mod_lt _ (by omega)⟩
      simpa only [height, normal_mod hp] using h.le
    · apply isOpen_iInter_of_finite
      intro i
      apply isOpen_lt continuous_const
      unfold height
      fun_prop
    · exact Set.mem_iInter.mpr fun i => hx i

lemma segment_mem_bdry (hp : 3 ≤ p) (i : ℕ) (hx : x ∈ segment ℝ (vtx p i) (vtx p (i+1))) :
    x ∈ bdry p := by
  have hm := (convex_convexHull ℝ _).segment_subset (vtx_mem hp i) (vtx_mem hp (i+1)) hx
  exact ⟨subset_closure hm, fun hi =>
    (mem_interior_iff hp |>.mp hi i).ne' ((height_eq_zero_iff hp i hm).mpr hx)⟩

lemma bdry_iff (hp : 3 ≤ p) : x ∈ bdry p ↔ ∃ i < p, x ∈ segment ℝ (vtx p i) (vtx p (i+1)) := by
  constructor
  · intro hx
    have hm : x ∈ poly p := (poly_closed p).closure_eq ▸ hx.1
    have hni := hx.2
    rw [mem_interior_iff hp] at hni
    push Not at hni
    obtain ⟨i,hi⟩ := hni
    refine ⟨i%p, Nat.mod_lt _ (by omega), (height_eq_zero_iff hp (i%p) hm).mp ?_⟩
    simpa only [height, normal_mod hp] using hi.antisymm (height_nonneg hp i hm)
  · rintro ⟨i,_,hi⟩
    exact segment_mem_bdry hp i hi

end
end OMA.PolyGeo

namespace PrimePolygon.Cycle

open OMA.S_arxiv_1909_09275 OMA.PolyGeo
open scoped ComplexConjugate

noncomputable section

variable {p k : ℕ} {γ : ℝ → Pt p} {L : ℝ}

/-- Side labels, outgoing reflection and a clearance estimate at both endpoints of each side.
The label of a leg refers to its final point. -/
structure Billiard (C : Cycle p k γ L) where
  side : Fin C.n → ℕ
  bound (i : Fin C.n) : side i < p
  edge (i : Fin C.n) :
    (γ (C.time i.succ)).1.val ∈ openSegment ℝ (vtx p (side i)) (vtx p (side i + 1))
  bounce (i j : Fin C.n) (hij : (i.val+1)%C.n = j.val) :
    C.vel j = reflect p (side i) (C.vel i)
  incidence (i : Fin C.n) : 0 < (conj (normal p (side i)) * C.vel i).re
  width (i : Fin C.n) (x : ℂ) (hx : x = vtx p (side i) ∨ x = vtx p (side i+1)) :
    L / k * Real.tan (α p) ≤
      2 * ‖(γ (C.time i.succ)).1.val - x‖ * (conj (normal p (side i)) * C.vel i).re

end
end PrimePolygon.Cycle

/-!
# Transverse width and the cyclic count

To bound a broken path across the seam, reflect its second endpoint
in an adjacent supporting line. The segment to the mirror image meets
the boundary, and reflection increases the distance from every polygon
point. For normal speed at least sin(π/p), varying the two arc lengths
then gives the width bound by a quadratic calculation. For a more
tangential crossing, follow the ray toward the chosen endpoint. The
new normal speed is at least sin(π/p), and the product of normal speed
and distance to that endpoint stays fixed.

Translate a chord in its transverse coordinate by less than this bound.
The translated line still intersects the two original open sides.
Convexity and the supporting lines force every polygon point at that
level to be between those intersections, which rules out a third edge.
Summing the resulting signed crossings gives the input for the potential.
-/

namespace OMA.PolyGeo
open OMA.S_arxiv_1909_09275
open scoped ComplexConjugate
noncomputable section

variable {p i : ℕ} {z v w : ℂ} {ℓ : ℝ}

def Crossing (p _i : ℕ) (z v w : ℂ) (ℓ : ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b ≤ ℓ →
    z-a•v ∈ poly p ∧ z+b•w ∈ poly p ∧
    ∀ y ∈ bdry p, a+b ≤ ‖z-a•v-y‖ + ‖z+b•w-y‖

namespace WidthInternal

def px (p i : ℕ) (x : ℂ) : ℂ := conj (normal p i) * x

lemma norm_px (p i : ℕ) (x : ℂ) : ‖px p i x‖ = ‖x‖ := by
  simp [px, norm_normal]

lemma pair_px (p i : ℕ) (x : ℂ) :
    (px p i x).re^2 + (px p i x).im^2 = ‖x‖^2 := by
  rw [← norm_px p i x, Complex.sq_norm, Complex.normSq_apply]
  ring

lemma px_add (p i : ℕ) (x y : ℂ) : px p i (x+y) = px p i x + px p i y :=
  mul_add _ _ _

lemma px_sub (p i : ℕ) (x y : ℂ) : px p i (x-y) = px p i x - px p i y :=
  mul_sub _ _ _

lemma px_smul (p i : ℕ) (a : ℝ) (x : ℂ) :
    px p i (a • x) = a • px p i x := by
  simp only [px,Complex.real_smul]
  ring

lemma px_normal (p i : ℕ) : px p i (normal p i) = 1 :=
  conj_normal_mul p i

lemma px_refl (p i : ℕ) (v : ℂ) :
    px p i (reflect p i v) = -conj (px p i v) := by
  rw [reflect_eq, px_sub, px_smul, px_normal]
  change px p i v - ((2 * (px p i v).re) • (1 : ℂ)) = _
  apply Complex.ext <;> simp
  ring

lemma hits_frontier {x y : ℂ} (hx : x ∈ poly p) (hy : y ∉ interior (poly p)) :
    ∃ b ∈ bdry p, b ∈ segment ℝ x y := by
  by_contra! hn
  have hem (b : ℂ) (hb : b ∈ segment ℝ x y) (hc : b ∈ poly p) :
      b ∈ interior (poly p) := by
    by_contra hz
    exact hn b ⟨subset_closure hc,hz⟩ hb
  have hp : IsPreconnected (segment ℝ x y) := (convex_segment (𝕜 := ℝ) x y).isPreconnected
  have hcov : segment ℝ x y ⊆ interior (poly p) ∪ (poly p)ᶜ := by
    intro b hb
    by_cases hc : b ∈ poly p
    · exact Or.inl (hem _ hb hc)
    · exact Or.inr hc
  obtain ⟨b,_,hb,hn⟩ := hp _ _ isOpen_interior (poly_closed p).isOpen_compl hcov
    ⟨x,left_mem_segment _ _ _,hem x (left_mem_segment _ _ _) hx⟩
    ⟨y,right_mem_segment _ _ _,fun h => hy (hem y (right_mem_segment _ _ _) h)⟩
  exact hn (interior_subset hb)

end WidthInternal
open WidthInternal

lemma line_distance (hp : 3 ≤ p) (j : ℕ) {x y : ℂ}
    (hx : x ∈ poly p) (hy : y ∈ poly p) (hl : 0 ≤ ℓ)
    (h : ∀ b ∈ bdry p, ℓ ≤ ‖x-b‖ + ‖y-b‖) :
    ℓ ^ 2 ≤ ‖x-y‖ ^ 2 + 4 * height p j x * height p j y := by
  let yy := y + (2 * height p j y) • normal p j
  have hh (a : ℂ) : height p j a = Real.cos (α p) - (px p j a).re := rfl
  have hyy : yy ∉ interior (poly p) := by
    intro hy'
    have ht := (mem_interior_iff hp).mp hy' j
    have ht' := height_nonneg hp j hy
    unfold yy at ht
    rw [hh, px_add, px_smul, px_normal] at ht
    rw [hh] at ht'
    simp only [hh, Complex.add_re, Complex.smul_re, Complex.one_re, smul_eq_mul] at ht
    linarith
  have he (a : ℂ) : ‖a-yy‖^2 = ‖a-y‖^2 + 4 * height p j a * height p j y := by
    rw [← pair_px p j, ← pair_px p j (a-y)]
    unfold yy
    simp only [px_sub,px_add,px_smul,px_normal,hh,Complex.sub_re,Complex.sub_im,
      Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,Complex.one_re,
      Complex.one_im,smul_eq_mul]
    ring
  obtain ⟨b,hb,hseg⟩ := hits_frontier hx hyy
  have hyb : ‖y-b‖ ≤ ‖b-yy‖ := by
    rw [norm_sub_rev y b]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [he]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num)
      (height_nonneg hp j ((poly_closed p).frontier_subset hb))) (height_nonneg hp j hy))
  have hxy := dist_add_dist_of_mem_segment hseg
  simp only [dist_eq_norm] at hxy
  rw [← he x]
  exact pow_le_pow_left₀ hl (by linarith [h b hb]) 2

end
end OMA.PolyGeo

namespace OMA.PolyGeo.WidthInternal
variable {ℓ : ℝ}

lemma algebraic_width {d c r s t : ℝ} (hd : 0 ≤ d) (hl : 0 < ℓ)
    (hs : 0 < s) (ht : 0 < t) (hunit : s^2+t^2=1) (hvel : c^2+r^2=1) (hc : s ≤ c)
    (h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = ℓ →
      a*b*c^2 ≤ (d*(2*s*t)+a*(r*(2*s*t)+c*(t^2-s^2))) *
                (d*(2*s*t)+b*(-r*(2*s*t)+c*(t^2-s^2)))) :
    ℓ*s ≤ 2*d*c*t := by
  by_contra! hn
  have hcp : 0 < c := hs.trans_le hc
  have hsq : (|r| * s)^2 ≤ (c*t)^2 := by
    rw [mul_pow, sq_abs, mul_pow]
    linear_combination -c^2 * hunit + s^2 * hvel + (s+c) * hc
  have hrt := le_of_sq_le_sq hsq (by positivity)
  have hds : d * |r| < ℓ / 2 := by
    apply lt_of_mul_lt_mul_right _ hs.le
    linarith [mul_le_mul_of_nonneg_left hrt hd]
  let a := ℓ / 2 - d*r
  let b := ℓ / 2 + d*r
  have ha : 0 ≤ a := by
    unfold a
    linarith [mul_le_mul_of_nonneg_left (le_abs_self r) hd]
  have hb : 0 ≤ b := by
    unfold b
    linarith [mul_le_mul_of_nonneg_left (neg_le_abs r) hd]
  let A := 2*s*t
  let B := t^2-s^2
  have hAB : A^2+B^2=1 := by
    unfold A B
    linear_combination (s^2+t^2+1)*hunit
  have hfg : (r*A+c*B)*(-r*A+c*B)-c^2 = -A^2 := by
    linear_combination c^2 * hAB - A^2 * hvel
  have hx : 0 ≤ (d*A+a*(r*A+c*B))*(d*A+b*(-r*A+c*B))-a*b*c^2 :=
    sub_nonneg.mpr (h a b ha hb (by unfold a b; ring))
  have hy : 0 ≤ d^2*c^2*A^2 + d*c*ℓ*A*B - ℓ^2*A^2/4 := by
    unfold a b at hx
    linear_combination hx + (ℓ/2-d*r)*(ℓ/2+d*r)*hfg - d^2*A^2*hvel
  have hm : 0 ≤ s*t*(2*d*c*t-ℓ*s)*(2*d*c*s+ℓ*t) := by
    unfold A B at hy
    convert hy using 1
    ring
  exact (not_lt_of_ge hm) (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hn)) (by positivity))

lemma small_speed {c r s t : ℝ} (hs : 0 < s) (ht : 1 / 2 ≤ t)
    (hunit : s^2+t^2=1) (hvel : c^2+r^2=1) (hr : 0 ≤ r) (hc : 0 < c) (h : c < s) :
    s ≤ r*(2*s*t) - c*(t^2-s^2) := by
  have ht' : 0 < t := by linarith
  have hr' : t ≤ r := by
    nlinarith [sq_nonneg (s-c)]
  have hr₁ : r ≤ 1 := by nlinarith [sq_nonneg c]
  let A := 2*s*t
  let B := t^2-s^2
  have hA : 0 < A := by unfold A; positivity
  have hh : 0 ≤ A*(s+c)+B*(r+t) := by
    rcases le_total 0 B with hb|hb
    · positivity
    have h₀ : 0 ≤ A*s+B*(1+t) := by
      unfold A B
      have hy : 0 ≤ (2*t-1)*(1+t) :=
        mul_nonneg (by linarith) (by positivity)
      linear_combination hy + (1-t)*hunit
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hb (sub_nonneg.mpr hr₁)]
  have ht₂ : t*A-s*B=s := by
    unfold A B
    linear_combination s*hunit
  change s ≤ r*A-c*B
  apply le_of_mul_le_mul_right _ (show 0 < r+t by positivity)
  have hz : 0 ≤ (s-c)*(A*(s+c)+B*(r+t)) :=
    mul_nonneg (sub_nonneg.mpr h.le) hh
  linear_combination hz - A*hvel + A*hunit - (r+t)*ht₂

end OMA.PolyGeo.WidthInternal

namespace OMA.PolyGeo
open OMA.S_arxiv_1909_09275
open scoped ComplexConjugate
noncomputable section

variable {p i : ℕ} {z v w : ℂ} {ℓ : ℝ}

namespace WidthInternal

def sn (p : ℕ) := 2 * Real.sin (α p) * Real.cos (α p)
def cs (p : ℕ) := Real.cos (α p)^2 - Real.sin (α p)^2

lemma sn_pos (hp : 3 ≤ p) : 0 < sn p :=
  mul_pos (mul_pos (by norm_num) (sin_pos hp)) (cos_pos hp)

lemma turn_unit (p : ℕ) : (sn p)^2 + (cs p)^2 = 1 := by
  unfold sn cs
  linear_combination (Real.sin (α p)^2+Real.cos (α p)^2+1)*Real.sin_sq_add_cos_sq (α p)

lemma half_cos (hp : 3 ≤ p) : 1/2 ≤ Real.cos (α p) := by
  rw [← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (α_pos hp).le (by linarith [Real.pi_pos]) (α_le hp)

lemma right_turn (p i : ℕ) :
    px p i (normal p (i+1)) = ⟨cs p, sn p⟩ := by
  unfold px
  rw [normal_succ, ← mul_assoc, conj_normal_mul, one_mul, ← u_sq, sq]
  apply Complex.ext <;> simp [u_re,u_im,cs,sn] <;> ring

lemma left_turn (hp : 3 ≤ p) (i j : ℕ) (hj : j+1=i+p) :
    px p i (normal p j) = ⟨cs p, -sn p⟩ := by
  have hh := right_turn p j
  rw [hj, show normal p (i+p) = normal p i by rw [normal, normal, vtx_period hp]] at hh
  have h : px p i (normal p j) = conj (px p j (normal p i)) := by
    simp [px,mul_comm]
  rw [h, hh]
  rfl

lemma edge_inner (_hp : 3 ≤ p) (i : ℕ) (d : ℝ) (hd : 0 < d) (h : d < 2*Real.sin (α p)) :
    vtx p i + d • tangent p i ∈ openSegment ℝ (vtx p i) (vtx p (i+1)) ∧
    vtx p (i+1) + (-d) • tangent p i ∈ openSegment ℝ (vtx p i) (vtx p (i+1)) := by
  let S := 2*Real.sin (α p)
  have hs : 0 < S := hd.trans h
  have hd' : 0 < d/S := by positivity
  have h' : 0 < 1-d/S := sub_pos.mpr ((div_lt_one hs).mpr h)
  have he : (d/S) • (vtx p (i+1)-vtx p i) = d • tangent p i := by
    rw [vtx_sub]
    change (d/S) • S • _ = _
    rw [smul_smul,div_mul_cancel₀ _ hs.ne']
  constructor
  · refine ⟨1-d/S,d/S,h',hd',by ring,?_⟩
    rw [← he]
    module
  · refine ⟨d/S,1-d/S,hd',h',by ring,?_⟩
    rw [neg_smul,← he]
    module

structure Adj (p i j : ℕ) (z q : ℂ) (ε : ℝ) : Prop where
  sign : ε ^ 2 = 1
  endpt : q = vtx p j ∨ q = vtx p (j+1)
  offset : q-z = (ε * ‖z-q‖) • tangent p i
  dist : ‖z-q‖ ≤ 2 * Real.sin (α p)
  turn : px p i (normal p j) = ⟨cs p, ε * sn p⟩
  interior : ∀ d : ℝ, 0 < d → d < 2 * Real.sin (α p) →
    q + (ε*d) • tangent p j ∈ openSegment ℝ (vtx p j) (vtx p (j+1))

lemma adj_exists (hp : 3 ≤ p) (hz : z ∈ segment ℝ (vtx p i) (vtx p (i+1)))
    {q : ℂ} (hq : q = vtx p i ∨ q = vtx p (i+1)) :
    ∃ j ε, Adj p i j z q ε := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hz
  let S := 2*Real.sin (α p)
  let z₀ := a • vtx p i + b • vtx p (i+1)
  have hs : 0 < S := mul_pos (by norm_num) (sin_pos hp)
  have hh : vtx p (i+1) - vtx p i = S • tangent p i := vtx_sub p i
  have h₁ : z₀ - vtx p i = (b*S) • tangent p i := by
    unfold z₀
    rw [← smul_smul, ← hh, show a = 1-b by linarith]
    module
  have h₂ : vtx p (i+1) - z₀ = (a*S) • tangent p i := by
    unfold z₀
    rw [← smul_smul, ← hh, show b = 1-a by linarith]
    module
  change ∃ j ε, Adj p i j z₀ q ε
  rcases hq with rfl|rfl
  · let j := i + p - 1
    have hj : j+1=i+p := by unfold j; omega
    have he : vtx p i = vtx p (j+1) := by rw [hj,vtx_period hp]
    have hd : ‖z₀ - vtx p i‖ = b*S := by
      rw [h₁,norm_smul,norm_tangent,Real.norm_of_nonneg (mul_nonneg hb hs.le),mul_one]
    refine ⟨j,-1,by norm_num,Or.inr he,?_,?_,?_,?_⟩
    · rw [hd,neg_one_mul,neg_smul,← h₁,neg_sub]
    · rw [hd]
      exact mul_le_of_le_one_left hs.le (by linarith)
    · rw [neg_one_mul]
      exact left_turn hp i j hj
    · intro d hd hd'
      rw [he,neg_one_mul]
      exact (edge_inner hp j d hd hd').2
  · have hd : ‖z₀ - vtx p (i+1)‖ = a*S := by
      rw [norm_sub_rev,h₂,norm_smul,norm_tangent,Real.norm_of_nonneg (mul_nonneg ha hs.le),mul_one]
    refine ⟨i+1,1,by norm_num,Or.inl rfl,?_,?_,?_,?_⟩
    · rw [hd,one_mul,h₂]
    · rw [hd]
      exact mul_le_of_le_one_left hs.le (by linarith)
    · rw [one_mul]
      exact right_turn p i
    · intro d hd hd'
      rw [one_mul]
      exact (edge_inner hp (i+1) d hd hd').1

end WidthInternal

end
end OMA.PolyGeo

namespace OMA.PolyGeo
open OMA.S_arxiv_1909_09275
open scoped ComplexConjugate
noncomputable section

variable {p i : ℕ} {z v w : ℂ} {ℓ : ℝ}

namespace WidthInternal

variable {q : ℂ} {ε : ℝ} {j : ℕ}

lemma px_tangent (p i : ℕ) : px p i (tangent p i) = Complex.I := by
  rw [tangent, px, ← mul_assoc, conj_normal_mul, one_mul]

lemma Adj.to_next (ha : Adj p i j z q ε) (x : ℂ) :
    (px p j x).re = cs p * (px p i x).re + ε * sn p * (px p i x).im := by
  have hh : px p j x = conj (px p i (normal p j)) * px p i x := by
    unfold px
    rw [map_mul, starRingEnd_self_apply]
    have hk := conj_normal_mul p i
    linear_combination -conj (normal p j) * x * hk
  rw [hh,ha.turn]
  simp [Complex.mul_re]

lemma Adj.height_z (ha : Adj p i j z q ε) :
    height p j z = ‖z-q‖ * sn p := by
  have hq : height p j q = 0 := by
    rcases ha.endpt with h|h
    · rw [h,height_left]
    · rw [h,height_right]
  have hs : height p j z = height p j q + (px p j (q-z)).re := by
    rw [px_sub, Complex.sub_re]
    unfold height px
    ring
  rw [hs,hq,zero_add,ha.to_next,ha.offset,px_smul,px_tangent]
  simp only [Complex.smul_re,Complex.smul_im,Complex.I_re,Complex.I_im,smul_eq_mul]
  linear_combination sn p * ‖z-q‖ * ha.sign

lemma height_plus (j : ℕ) (x y : ℂ) (a : ℝ) :
    height p j (x+a•y) = height p j x - a*(px p j y).re := by
  change _ - (px p j (x+a•y)).re = _ - (px p j x).re - _
  rw [px_add,px_smul,Complex.add_re,Complex.smul_re,smul_eq_mul]
  ring

lemma height_minus (j : ℕ) (x y : ℂ) (a : ℝ) :
    height p j (x-a•y) = height p j x + a*(px p j y).re := by
  rw [sub_eq_add_neg,← neg_smul,height_plus]
  ring

lemma unit_px (i : ℕ) (hv : ‖v‖ = 1) :
    (px p i v).re^2 + (px p i v).im^2 = 1 := by rw [pair_px,hv,one_pow]

lemma broken_distance (i : ℕ) (z : ℂ) (hv : ‖v‖ = 1) (hw : w = reflect p i v)
    (a b : ℝ) : ‖z-a•v-(z+b•w)‖^2 = (a+b)^2-4*a*b*(px p i v).re^2 := by
  rw [← pair_px p i, px_sub, px_sub, px_add, px_smul, px_smul,hw,px_refl]
  simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.smul_re,
    Complex.smul_im,Complex.neg_re,Complex.neg_im,Complex.conj_re,Complex.conj_im,smul_eq_mul]
  linear_combination (a+b)^2 * unit_px (p:=p) i hv

end WidthInternal

open WidthInternal

lemma nonGrazingWidth (hp : 3 ≤ p) (hz : z ∈ segment ℝ (vtx p i) (vtx p (i+1)))
    (hv : ‖v‖ = 1) (hw : w = reflect p i v)
    (hc : Real.sin (α p) ≤ (conj (normal p i)*v).re)
    (hl : 0 < ℓ) (h : Crossing p i z v w ℓ) :
    ∀ q : ℂ, q = vtx p i ∨ q = vtx p (i+1) →
      ℓ*Real.sin (α p) ≤ 2*‖z-q‖*(conj (normal p i)*v).re*Real.cos (α p) := by
  intro q hq
  obtain ⟨j,ε,ha⟩ := adj_exists hp hz hq
  let c := (px p i v).re
  let r := ε * (px p i v).im
  have hvel : c^2 + r^2 = 1 := by
    unfold c r
    rw [mul_pow,ha.sign,one_mul,unit_px i hv]
  apply algebraic_width (norm_nonneg (z-q)) hl (sin_pos hp) (cos_pos hp)
    (Real.sin_sq_add_cos_sq (α p)) hvel hc
  intro a b hx hy hab
  obtain ⟨hx',hy',hf⟩ := h a b hx hy hab.le
  have hdist := line_distance hp j hx' hy' (add_nonneg hx hy) hf
  rw [broken_distance i z hv hw, height_minus, height_plus, ha.height_z, ha.to_next,
    ha.to_next,hw,px_refl] at hdist
  simp only [Complex.neg_re,Complex.conj_re,Complex.neg_im,Complex.conj_im] at hdist
  change a*b*c^2 ≤ (‖z-q‖*sn p + a*(r*sn p+c*cs p))*
    (‖z-q‖*sn p + b*(-r*sn p+c*cs p))
  unfold r c
  linarith only [hdist]

end
end OMA.PolyGeo

namespace OMA.PolyGeo
open OMA.S_arxiv_1909_09275
open scoped ComplexConjugate
noncomputable section

variable {p i : ℕ} {z v w : ℂ} {ℓ : ℝ}

namespace WidthInternal

variable {q : ℂ} {ε : ℝ} {j : ℕ}

lemma direction (hw : w = reflect p i v) (hl : 0 < ℓ) (h : Crossing p i z v w ℓ)
    (ε : ℝ) :
    ∃ y : ℂ, (y = w ∨ y = -v) ∧ z+ℓ•y ∈ poly p ∧
      (px p i y).re = -(px p i v).re ∧
      (px p i y).im^2 = (px p i v).im^2 ∧ 0 ≤ ε*(px p i y).im := by
  by_cases hs : 0 ≤ ε*(px p i v).im
  · have hy := (h 0 ℓ le_rfl hl.le (by simp)).2.1
    refine ⟨w, Or.inl rfl,hy,?_⟩
    simpa [hw,px_refl] using hs
  · have hy := (h ℓ 0 hl.le le_rfl (by simp)).1
    refine ⟨-v,Or.inr rfl,?_,?_⟩
    · simpa [sub_eq_add_neg] using hy
    · rw [show px p i (-v) = -px p i v by simp [px]]
      simp [le_of_not_ge hs]

lemma Adj.hit_formula {y : ℂ} {c : ℝ} (ha : Adj p i j z q ε)
    (hy : (px p i y).re = -c) (hpos : 0 < (px p j y).re) :
    z + (‖z-q‖ * sn p / (px p j y).re) • y =
      q + (ε * (‖z-q‖ * c / (px p j y).re)) • tangent p j := by
  have hq : px p i q - px p i z = (ε * ‖z-q‖) • Complex.I := by
    rw [← px_sub,ha.offset,px_smul,px_tangent]
  have ht : px p i (tangent p j) = (⟨cs p, ε * sn p⟩ : ℂ) * Complex.I := by
    rw [tangent,← ha.turn]
    exact (mul_assoc _ _ _).symm
  apply mul_left_cancel₀ (show conj (normal p i) ≠ 0 by simp [normal_ne_zero])
  change px p i _ = px p i _
  rw [px_add,px_add,px_smul,px_smul,ht,eq_add_of_sub_eq hq]
  apply Complex.ext
  · simp only [Complex.add_re,Complex.I_re,Complex.smul_re,Complex.mul_re,Complex.I_im,
      hy,smul_eq_mul]
    field_simp
    linear_combination ‖z-q‖ * c * sn p * ha.sign
  · simp only [Complex.add_im,Complex.I_im,Complex.smul_im,Complex.mul_im,Complex.I_re,
      smul_eq_mul]
    field_simp
    have hh := ha.to_next y
    rw [hy] at hh
    linear_combination -ε * ‖z-q‖ * hh - ‖z-q‖ * sn p * (px p i y).im * ha.sign

end WidthInternal

open WidthInternal

lemma crossingWidth (hp : 3 ≤ p) (hz : z ∈ segment ℝ (vtx p i) (vtx p (i+1)))
    (hv : ‖v‖ = 1) (hw : w = reflect p i v)
    (hc : 0 < (conj (normal p i)*v).re)
    (hl : 0 < ℓ) (h : Crossing p i z v w ℓ)
    (hn : ∀ y : ℂ, y = w ∨ y = -v → ∀ j : ℕ, ∀ t : ℝ, 0 < t →
      z+t•y ∈ openSegment ℝ (vtx p j) (vtx p (j+1)) →
      Crossing p j (z+t•y) y (reflect p j y) ℓ) :
    ∀ q : ℂ, q = vtx p i ∨ q = vtx p (i+1) →
      ℓ*Real.sin (α p) ≤ 2*‖z-q‖*(conj (normal p i)*v).re*Real.cos (α p) := by
  let c := (px p i v).re
  have hc' : 0 < c := hc
  rcases le_or_gt (Real.sin (α p)) c with hlarge|hsmall
  · exact nonGrazingWidth hp hz hv hw hlarge hl h
  intro q hq
  obtain ⟨j,ε,ha⟩ := adj_exists hp hz hq
  obtain ⟨y,hy,hmem,hyc,hyr,hy₀⟩ := direction hw hl h ε
  have hyv : ‖y‖ = 1 := by
    rcases hy with h|h
    · rw [h,hw,norm_reflect,hv]
    · rw [h,norm_neg,hv]
  let b := (px p j y).re
  have hb : Real.sin (α p) ≤ b := by
    have hvel : c^2 + (ε * (px p i y).im)^2 = 1 := by
      rw [mul_pow,ha.sign,one_mul,hyr]
      exact unit_px i hv
    have hsp := small_speed (sin_pos hp) (half_cos hp)
      (Real.sin_sq_add_cos_sq (α p)) hvel hy₀ hc' hsmall
    unfold b
    rw [ha.to_next,hyc]
    change _ ≤ cs p * -c + ε * sn p * (px p i y).im
    change _ ≤ ε * (px p i y).im * sn p - c * cs p at hsp
    linarith
  have hb' : 0 < b := (sin_pos hp).trans_le hb
  let d := ‖z-q‖
  have hd : 0 < d := by
    have ht := height_nonneg hp j hmem
    rw [height_plus,ha.height_z] at ht
    change 0 ≤ d * sn p - ℓ*b at ht
    exact pos_of_mul_pos_left (by linarith [mul_pos hl hb'] : 0 < d * sn p) (sn_pos hp).le
  let t := d * sn p / b
  let D := d * c / b
  have ht : 0 < t := div_pos (mul_pos hd (sn_pos hp)) hb'
  have hD : 0 < D := div_pos (mul_pos hd hc') hb'
  have hD' : D < 2*Real.sin (α p) := by
    apply lt_of_lt_of_le _ ha.dist
    exact (div_lt_iff₀ hb').mpr (mul_lt_mul_of_pos_left (hsmall.trans_le hb) hd)
  have hid : z+t•y = q + (ε*D) • tangent p j := ha.hit_formula hyc hb'
  have hz' : z+t•y ∈ openSegment ℝ (vtx p j) (vtx p (j+1)) := by
    rw [hid]
    exact ha.interior D hD hD'
  have hw' := nonGrazingWidth hp (openSegment_subset_segment _ _ _ hz') hyv rfl hb hl
    (hn y hy j t ht hz') q ha.endpt
  have he : ‖z+t•y-q‖ = D := by
    have heps : |ε| = 1 := by
      apply (sq_eq_sq₀ (abs_nonneg ε) zero_le_one).mp
      rw [sq_abs,ha.sign,one_pow]
    rw [hid, add_sub_cancel_left, norm_smul, norm_tangent, Real.norm_eq_abs, abs_mul,
      heps,abs_of_pos hD,one_mul,mul_one]
  rw [he] at hw'
  change _ ≤ 2 * D * b * _ at hw'
  change _ ≤ 2 * d * c * _
  have hd' : D * b = d * c := div_mul_cancel₀ _ hb'.ne'
  linear_combination hw' + 2 * Real.cos (α p) * hd'

end
end OMA.PolyGeo

namespace PrimePolygon

open OMA.PolyGeo OMA.S_arxiv_1909_09275
noncomputable section

namespace ChordInternal
variable {p j k : ℕ} {x y z w : ℂ} {t δ : ℝ}

lemma vtx_step (hp : 3 ≤ p) {i : ℕ} (hi : 0 < i) (hi' : i < p) : vtx p i ≠ 1 := by
  have hα : 0 < (i:ℝ)*α p := mul_pos (by positivity) (α_pos hp)
  have hπ : (i:ℝ)*α p < Real.pi := by
    have hh := mul_lt_mul_of_pos_right (show (i:ℝ) < p by exact_mod_cast hi') (α_pos hp)
    rwa [α, mul_div_cancel₀ _ (by exact_mod_cast (show p ≠ 0 by omega))] at hh
  have hx := Real.sin_pos_of_pos_of_lt_pi hα hπ
  intro h
  rw [vtx_exp, mul_assoc] at h
  have hh := congrArg Complex.re h
  rw [Complex.exp_ofReal_mul_I_re, Real.cos_two_mul', Complex.one_re] at hh
  nlinarith [Real.sin_sq_add_cos_sq ((i:ℝ)*α p)]

lemma vtx_distinct_of_lt (hp : 3 ≤ p) (h : j < k) (hk : k < p) :
    vtx p j ≠ vtx p k := by
  intro hh
  have hn : vtx p j ≠ 0 := by rw [← norm_pos_iff,norm_vtx]; norm_num
  apply vtx_step hp (show 0 < k-j by omega) (by omega)
  apply mul_left_cancel₀ hn
  rw [← vtx_add,Nat.add_sub_of_le h.le,mul_one,hh]

lemma vtx_distinct (hp : 3 ≤ p) (hj : j < p) (hk : k < p) (hne : j ≠ k) :
    vtx p j ≠ vtx p k := by
  rcases hne.lt_or_gt with h|h
  · exact vtx_distinct_of_lt hp h hk
  · exact (vtx_distinct_of_lt hp h hj).symm

lemma other_height (hp : 3 ≤ p) (hj : j < p) (hk : k < p) (hne : j ≠ k)
    (hx : x ∈ openSegment ℝ (vtx p j) (vtx p (j+1))) :
    0 < height p k x := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hx
  rw [height_affine _ _ _ _ _ _ hab]
  have he := vtx_distinct hp hj hk hne
  have he' : vtx p (j+1) ≠ vtx p (k+1) := by
    rw [vtx_add,vtx_add]
    have h₁ : vtx p 1 ≠ 0 := by rw [← norm_pos_iff,norm_vtx]; norm_num
    exact fun h => he (mul_right_cancel₀ h₁ h)
  by_cases hl : vtx p j = vtx p (k+1)
  · have hr : vtx p (j+1) ≠ vtx p k := by
      intro hr
      have hu : vtx p k ≠ 0 := by rw [← norm_pos_iff,norm_vtx]; norm_num
      apply vtx_step hp (show 0 < 2 by decide) (by omega)
      apply mul_left_cancel₀ hu
      rw [← vtx_add, mul_one, show k+2 = (k+1)+1 by omega, vtx_add, ← hl, ← vtx_add,hr]
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (height_nonneg hp k (vtx_mem hp j)))
      (mul_pos hb (height_vtx_pos hp k _ hr he'))
  · exact add_pos_of_pos_of_nonneg (mul_pos ha (height_vtx_pos hp k _ he hl))
      (mul_nonneg hb.le (height_nonneg hp k (vtx_mem hp (j+1))))

lemma height_on (hx : x ∈ segment ℝ (vtx p j) (vtx p (j+1))) : height p j x = 0 := by
  obtain ⟨a,b,_,_,hab,rfl⟩ := hx
  rw [height_affine _ _ _ _ _ _ hab,height_left,height_right]
  ring

lemma parallel (hw : w ≠ 0) (h : trans w x = trans w y) :
    ∃ a : ℝ, x = y+a•w := by
  unfold trans at h
  by_cases hr : w.re = 0
  · have hi : w.im ≠ 0 := fun hi => hw (Complex.ext hr hi)
    refine ⟨(x.im-y.im)/w.im,?_⟩
    apply Complex.ext
    · rw [Complex.add_re,Complex.smul_re,smul_eq_mul,hr,mul_zero,add_zero]
      apply mul_left_cancel₀ hi
      rw [hr] at h
      linarith
    · rw [Complex.add_im,Complex.smul_im,smul_eq_mul,div_mul_cancel₀ _ hi]
      ring
  · refine ⟨(x.re-y.re)/w.re,?_⟩
    apply Complex.ext
    · rw [Complex.add_re,Complex.smul_re,smul_eq_mul,div_mul_cancel₀ _ hr]
      ring
    · rw [Complex.add_im,Complex.smul_im,smul_eq_mul]
      field_simp
      linarith

lemma point_between (hp : 3 ≤ p) (hj : j < p) (hk : k < p) (hne : j ≠ k)
    (hx : x ∈ openSegment ℝ (vtx p j) (vtx p (j+1)))
    (hy : y ∈ openSegment ℝ (vtx p k) (vtx p (k+1)))
    (hz : z ∈ poly p) (hw : w ≠ 0) (hxy : trans w y = trans w x)
    (hxz : trans w z = trans w x) : z ∈ segment ℝ x y := by
  have hxk := other_height hp hj hk hne hx
  have hyj := other_height hp hk hj hne.symm hy
  have hxj := height_on (openSegment_subset_segment ℝ _ _ hx)
  have hyk := height_on (openSegment_subset_segment ℝ _ _ hy)
  obtain ⟨a,ha⟩ := parallel hw hxy
  obtain ⟨b,hb⟩ := parallel hw hxz
  have ha' : a ≠ 0 := by
    intro he
    rw [he,zero_smul,add_zero] at ha
    rw [ha,hxj] at hyj
    exact (lt_irrefl _) hyj
  have he : (1-b/a) • x + (b/a) • y = z := by
    rw [ha,hb,smul_add,smul_smul,div_mul_cancel₀ _ ha']
    module
  have hsj := height_nonneg hp j hz
  have hsk := height_nonneg hp k hz
  have hsum : 1-b/a+b/a = 1 := by ring
  rw [← he,height_affine _ _ _ _ _ _ hsum,hxj,mul_zero,zero_add] at hsj
  rw [← he,height_affine _ _ _ _ _ _ hsum,hyk,mul_zero,add_zero] at hsk
  exact ⟨1-b/a,b/a,nonneg_of_mul_nonneg_left hsk hxk,
    nonneg_of_mul_nonneg_left hsj hyj,hsum,he⟩

end ChordInternal

namespace ChordInternal
variable {p j k r : ℕ} {x y z w : ℂ} {t δ : ℝ}

def Straddles (p j : ℕ) (w : ℂ) (t δ : ℝ) :=
  (trans w (vtx p j) ≤ t-δ ∧ t+δ ≤ trans w (vtx p (j+1))) ∨
  (trans w (vtx p (j+1)) ≤ t-δ ∧ t+δ ≤ trans w (vtx p j))

lemma intermediate (h₁ : trans w x < t) (h₂ : t < trans w y) :
    ∃ a ∈ openSegment ℝ x y, trans w a = t := by
  let u := trans w y - trans w x
  have hu : 0 < u := sub_pos.mpr (h₁.trans h₂)
  let a := (trans w y-t)/u
  let b := (t-trans w x)/u
  have ha : 0 < a := div_pos (sub_pos.mpr h₂) hu
  have hb : 0 < b := div_pos (sub_pos.mpr h₁) hu
  have hab : a+b=1 := by
    unfold a b
    rw [← add_div,div_eq_iff hu.ne']
    unfold u
    ring
  refine ⟨a•x+b•y,⟨a,b,ha,hb,hab,rfl⟩,?_⟩
  have he : trans w (a•x + b•y) = a * trans w x + b * trans w y := by
    simp only [trans,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring
  rw [he]
  unfold a b
  field_simp
  unfold u
  ring

lemma straddle_point (h : Straddles p j w t δ) {u : ℝ} (hu : |u-t| < δ) :
    ∃ x ∈ openSegment ℝ (vtx p j) (vtx p (j+1)), trans w x = u := by
  rw [abs_lt] at hu
  rcases h with h|h
  · exact intermediate (by linarith) (by linarith)
  · rw [openSegment_symm]
    exact intermediate (by linarith) (by linarith)

lemma third_edge (hp : 3 ≤ p) (hj : j < p) (hk : k < p) (hjk : j ≠ k) (hd : 0 < δ)
    (h₁ : Straddles p j w t δ) (h₂ : Straddles p k w t δ)
    (hr : r < p) (hjr : j ≠ r) (hkr : k ≠ r)
    (hz : z ∈ segment ℝ (vtx p r) (vtx p (r+1))) :
    δ ≤ |t - trans w z| := by
  by_contra! hh
  rw [abs_sub_comm] at hh
  have hw : w ≠ 0 := by
    intro hw
    rw [hw] at h₁
    simp [Straddles,trans] at h₁
    linarith
  obtain ⟨x,hx,hxx⟩ := straddle_point h₁ hh
  obtain ⟨y,hy,hyy⟩ := straddle_point h₂ hh
  have hm := (poly_closed p).frontier_subset (segment_mem_bdry hp r hz)
  have hseg := point_between hp hj hk hjk hx hy hm hw (hyy.trans hxx.symm) hxx.symm
  have hxr := other_height hp hj hr hjr hx
  have hyr := other_height hp hk hr hkr hy
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hseg
  have hf := height_on hz
  rw [height_affine _ _ _ _ _ _ hab] at hf
  rcases ha.eq_or_lt with h|h
  · rw [← h, zero_mul,zero_add] at hf
    exact (mul_pos (show 0 < b by linarith) hyr).ne' hf
  · exact (add_pos_of_pos_of_nonneg (mul_pos h hxr) (mul_nonneg hb hyr.le)).ne' hf

lemma abs_left (h : Straddles p j w t δ) : δ ≤ |t - trans w (vtx p j)| := by
  rcases h with h|h
  · linarith [le_abs_self (t-trans w (vtx p j))]
  · linarith [neg_le_abs (t-trans w (vtx p j))]

end ChordInternal
open ChordInternal

lemma chord_clear {p j k : ℕ} {w : ℂ} {δ t : ℝ} (hp : 3 ≤ p)
    (hj : j < p) (hk : k < p) (hjk : j ≠ k) (hd : 0 < δ)
    (h₁ : Straddles p j w t δ) (h₂ : Straddles p k w t δ) :
    (∀ r, r < p → δ ≤ |t - trans w (vtx p r)|) ∧
    ∀ r, r < p → j ≠ r → k ≠ r →
      (t < trans w (vtx p (r+1)) ↔ t < trans w (vtx p r)) := by
  have hf {r : ℕ} {z : ℂ} := third_edge (r:=r) (z:=z) hp hj hk hjk hd h₁ h₂
  constructor
  · intro r hr
    by_cases ha : j = r
    · subst r; exact abs_left h₁
    by_cases hb : k = r
    · subst r; exact abs_left h₂
    exact hf hr ha hb (left_mem_segment _ _ _)
  intro r hr ha hb
  have he (z : ℂ) (hz : z ∈ segment ℝ (vtx p r) (vtx p (r+1))) :
      trans w z ≠ t := by
    intro hz'
    have hh := hf hr ha hb hz
    rw [hz',sub_self,abs_zero] at hh
    linarith
  constructor
  · intro h
    by_contra! h'
    have hlt := lt_of_le_of_ne h' (he _ (left_mem_segment _ _ _))
    obtain ⟨z,hz,ht⟩ := intermediate hlt h
    exact he z (openSegment_subset_segment _ _ _ hz) ht
  · intro h
    by_contra! h'
    have hlt := lt_of_le_of_ne h' (he _ (right_mem_segment _ _ _))
    obtain ⟨z,hz,ht⟩ := intermediate hlt h
    rw [openSegment_symm] at hz
    exact he z (openSegment_subset_segment _ _ _ hz) ht

theorem chord_data {n p : ℕ} (_hn : 0 < n) (j : Fin n → ℕ)
    (σ : Fin n → ℤ) (y : Fin n → ℝ) (w : ℂ) (δ : ℝ) (hp : 3 ≤ p)
    (hj : ∀ i, j i < p) (hd : 0 < δ) (hs : ∀ i, σ (finRotate n i) = -σ i)
    (hc : ∀ i, y i + y (finRotate n i) =
      trans w (vtx p (j i)) + trans w (vtx p (j i+1)))
    (hdist : ∀ i,
      (σ i = 1 ∧ trans w (vtx p (j i)) ≤ y i - δ ∧ y i + δ ≤ trans w (vtx p (j i+1))) ∨
      (σ i = -1 ∧ trans w (vtx p (j i+1)) ≤ y i - δ ∧ y i + δ ≤ trans w (vtx p (j i)))) :
    (∀ i r, r < p → δ ≤ |y i - trans w (vtx p r)|) ∧
    (∀ i, (trans w (vtx p (j i)) < y i ∧ y i < trans w (vtx p (j i+1))) ∨
      (trans w (vtx p (j i+1)) < y i ∧ y i < trans w (vtx p (j i)))) ∧
    (∀ r, r < p → ∀ i,
      (if y i < trans w (vtx p (r+1)) then (1 : ℤ) else 0) -
        (if y i < trans w (vtx p r) then (1 : ℤ) else 0) =
          (if j i = r then σ i else 0) +
          (if j ((finRotate n).symm i) = r then σ ((finRotate n).symm i) else 0)) := by

  let T (r : ℕ) := trans w (vtx p r)
  let prev := (finRotate n).symm
  have hf (i : Fin n) : σ i = -σ (prev i) := by
    simpa only [prev,Equiv.apply_symm_apply] using hs (prev i)
  have hg (i : Fin n) : y (prev i) + y i = T (j (prev i)) + T (j (prev i)+1) := by
    simpa only [prev,T,Equiv.apply_symm_apply] using hc (prev i)
  have he (i : Fin n) : j i ≠ j (prev i) := by
    intro h
    have h₁ := hdist i
    rw [h] at h₁
    have h₂ := hdist (prev i)
    have h₃ := hf i
    rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
      <;> first | omega | linarith
  have h₁ (i : Fin n) : Straddles p (j i) w (y i) δ := by
    rcases hdist i with h|h
    · exact Or.inl h.2
    · exact Or.inr h.2
  have h₂ (i : Fin n) : Straddles p (j (prev i)) w (y i) δ := by
    have hh := hg i
    unfold T at hh
    rcases hdist (prev i) with h|h
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  have hh (i : Fin n) := chord_clear hp (hj i) (hj (prev i)) (he i) hd (h₁ i) (h₂ i)
  refine ⟨fun i => (hh i).1, ?_, ?_⟩
  · intro i
    rcases hdist i with h|h
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  · intro r hr i
    change (if y i < T (r+1) then (1:ℤ) else 0) - (if y i < T r then (1:ℤ) else 0) =
      (if j i = r then σ i else 0) + (if j (prev i) = r then σ (prev i) else 0)
    by_cases h : j i = r
    · subst r
      rw [if_pos rfl,if_neg (he i).symm,add_zero]
      unfold T
      rcases hdist i with ha|ha
      · rw [if_pos (by linarith),if_neg (by linarith),ha.1,sub_zero]
      · rw [if_neg (by linarith),if_pos (by linarith),ha.1,zero_sub]
    rw [if_neg h,zero_add]
    by_cases hb : j (prev i) = r
    · subst r
      rw [if_pos rfl]
      have hsum := hg i
      unfold T at hsum ⊢
      rcases hdist (prev i) with ha|ha
      · rw [if_pos (by linarith),if_neg (by linarith),ha.1,sub_zero]
      · rw [if_neg (by linarith),if_pos (by linarith),ha.1,zero_sub]
    rw [if_neg hb]
    unfold T
    simp only [(hh i).2 r hr h hb,sub_self]

end
end PrimePolygon

namespace OMA.PolyGeo

open OMA.S_arxiv_1909_09275
open WidthInternal
open scoped ComplexConjugate

noncomputable section

variable {p i : ℕ} {z v w : ℂ} {ℓ : ℝ}

private lemma reflected_norm (p i : ℕ) (v w : ℂ) :
    ‖w - reflect p i v‖^2 + ‖v+w‖^2 -
      4 * (px p i v).re * (px p i w).re = 2 * ‖v‖^2 + 2 * ‖w‖^2 := by
  rw [← pair_px p i (w - reflect p i v), ← pair_px p i (v+w), ← pair_px p i v,
    ← pair_px p i w, px_sub, px_add, px_refl]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Minimization between opposite sheets forces specular reflection in every supporting line
through the seam point. -/
lemma crossing_reflect (hp : 3 ≤ p) (hz : height p i z = 0) (hv : ‖v‖ = 1)
    (hw : ‖w‖ = 1) (hl : 0 < ℓ) (h : Crossing p i z v w ℓ) : w = reflect p i v := by
  let t := ℓ/2
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨hx,hy,hd⟩ := h t t ht.le ht.le (by dsimp [t]; linarith)
  have hh := line_distance hp i hx hy (add_nonneg ht.le ht.le) hd
  have hx' : height p i (z - t • v) = t * (px p i v).re := by
    rw [sub_eq_add_neg, ← neg_smul, height_shift, hz, px]
    ring
  have hy' : height p i (z + t • w) = -(t * (px p i w).re) := by
    rw [height_shift, hz, px]
    ring
  rw [hx',hy', show z - t • v - (z + t • w) = -(t • (v+w)) by rw [smul_add]; abel,
    norm_neg, norm_smul, Real.norm_of_nonneg ht.le] at hh
  have hh' : 4 ≤ ‖v+w‖^2 - 4 * (px p i v).re * (px p i w).re := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
    nlinarith only [hh]
  have hh'' := reflected_norm p i v w
  rw [hv, hw] at hh''
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith only [hh'',hh',sq_nonneg ‖w - reflect p i v‖]

lemma reflect_adj_ne (hp : 3 ≤ p) (i : ℕ) (hv : ‖v‖ = 1) :
    reflect p i v ≠ reflect p (i+1) v := by
  have hV : vtx p 1 + 1 ≠ 0 := by
    intro h
    have he := congrArg Complex.im h
    rw [Complex.add_im, Complex.one_im, Complex.zero_im, add_zero,
      vtx_exp, Complex.exp_ofReal_mul_I_im, Nat.cast_one] at he
    exact (Real.sin_pos_of_pos_of_lt_pi
      (show 0 < 2 * (1 : ℝ) * α p by linarith [α_pos hp])
      (by linarith [α_le hp, Real.pi_pos])).ne' he
  have hV' : (vtx p 1)^2 ≠ 1 := by
    intro h
    have h0 : (vtx p 1 - 1) * (vtx p 1 + 1) = 0 := by
      linear_combination h
    exact mul_ne_zero (sub_ne_zero.mpr (vtx_one_ne hp)) hV h0
  have hv' : conj v ≠ 0 := by
    rw [← norm_ne_zero_iff, Complex.norm_conj, hv]
    norm_num
  intro hh
  rw [reflect, reflect, normal_succ, mul_pow] at hh
  have h := neg_injective (mul_right_cancel₀ hv' hh)
  exact hV' (mul_left_cancel₀ (pow_ne_zero 2 (normal_ne_zero p i)) (by rw [← h, mul_one]))

lemma crossing_not_vertex (hp : 3 ≤ p) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hl : 0 < ℓ)
    (h : Crossing p i z v w ℓ) (j : ℕ) : z ≠ vtx p j := by
  rintro rfl
  let l := j+p-1
  have he : vtx p (l+1) = vtx p j := by
    rw [show l+1 = j+p by dsimp [l]; omega, vtx_period hp]
  have h₁ : height p l (vtx p j) = 0 := by rw [← he, height_right]
  have h₂ : height p (l+1) (vtx p j) = 0 := by rw [← he, height_left]
  exact reflect_adj_ne hp l hv
    ((crossing_reflect hp h₁ hv hw hl h).symm.trans (crossing_reflect hp h₂ hv hw hl h))

lemma crossing_open (hp : 3 ≤ p) (hz : z ∈ bdry p) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hl : 0 < ℓ) (h : Crossing p i z v w ℓ) :
    ∃ j < p, z ∈ openSegment ℝ (vtx p j) (vtx p (j+1)) := by
  obtain ⟨j,hj,a,b,ha,hb,hs,he⟩ := (bdry_iff hp).mp hz
  refine ⟨j,hj,a,b,ha.lt_of_ne ?_,hb.lt_of_ne ?_,hs,he⟩
  · intro hh
    apply crossing_not_vertex hp hv hw hl h (j+1)
    rw [← he, ← hh, show b=1 by linarith, zero_smul, one_smul, zero_add]
  · intro hh
    apply crossing_not_vertex hp hv hw hl h j
    rw [← he, ← hh, show a=1 by linarith, zero_smul, one_smul, add_zero]

end
end OMA.PolyGeo

namespace PrimePolygon.Cycle

open OMA.S_arxiv_1909_09275 OMA.PolyGeo
open scoped ComplexConjugate

noncomputable section

variable {p k : ℕ} {γ : ℝ → Pt p} {L : ℝ}

private theorem D_le_at (x y : Pt p) (z : ℂ) (hz : z ∈ bdry p) :
    D p x y ≤ ‖x.1.val - z‖ + ‖y.1.val - z‖ := by
  rw [norm_sub_rev y.1.val]
  unfold D
  split
  · simpa only [dist_eq_norm] using dist_triangle x.1.val z y.1.val
  · have hb : BddBelow (Set.range (fun q : bdry p =>
        ‖x.1.val - q.val‖ + ‖q.val - y.1.val‖)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨q,rfl⟩
      positivity
    exact ciInf_le hb ⟨z,hz⟩

theorem seam_crossing (C : Cycle p k γ L) (h : IsKGeod p k γ L)
    (i j : Fin C.n) (hij : (i.val+1)%C.n = j.val) (q : ℕ) :
    Crossing p q (γ (C.time i.succ)).1.val (C.vel i) (C.vel j) (L/k) := by
  intro a b ha hb hab
  have h₁ := (C.seam i j hij a ha (by linarith)).1
  have h₂ := (C.seam i j hij b hb (by linarith)).2
  rw [Complex.real_smul, Complex.real_smul, ← h₁, ← h₂]
  refine ⟨(γ _).1.property, (γ _).1.property, ?_⟩
  intro z hz
  have he : |C.time i.succ-a-(C.time i.succ+b)| = a+b := by
    rw [abs_sub_comm, show C.time i.succ+b-(C.time i.succ-a) = a+b by ring,
      abs_of_nonneg (add_nonneg ha hb)]
  rw [← he, ← h.2.2 _ _ (he.le.trans hab)]
  exact D_le_at _ _ z hz

theorem seam_join (C : Cycle p k γ L) (h : IsKGeod p k γ L)
    (i j : Fin C.n) (hij : (i.val+1)%C.n = j.val) :
    (γ (C.time i.succ)).1.val = (γ (C.time j.castSucc)).1.val := by
  by_cases hi : i.val+1 < C.n
  · rw [Nat.mod_eq_of_lt hi] at hij
    rw [show i.succ = j.castSucc from Fin.ext hij]
  · have hi' : i.val+1 = C.n := by omega
    rw [hi', Nat.mod_self] at hij
    rw [show i.succ = Fin.last C.n from Fin.ext hi',
      show j.castSucc = 0 from Fin.ext hij.symm, C.period, periodic h]

theorem seam_inward (C : Cycle p k γ L) (hp : 3 ≤ p) (hk : 0 < k) (h : IsKGeod p k γ L)
    (i : Fin C.n) (q : ℕ) (hq : height p q (γ (C.time i.succ)).1.val = 0) :
    0 < (conj (normal p q) * C.vel i).re := by
  have he : 0 < L / k := div_pos h.1 (by exact_mod_cast hk)
  let t := L / (k : ℝ) / 2
  let j : Fin C.n := ⟨(i.val+1)%C.n,Nat.mod_lt _ C.pos⟩
  have ht : 0 < t := by dsimp [t]; positivity
  have hh := (C.seam i j rfl t ht.le (by dsimp [t]; linarith)).1
  have hb := (C.leg i (C.time i.succ - t)
    (by dsimp [t]; linarith [C.length i]) (by linarith)).1
  have hi : (γ (C.time i.succ - t)).1.val ∈ interior (poly p) := by
    by_contra hn
    exact hb ⟨subset_closure (γ _).1.property,hn⟩
  have hy := (mem_interior_iff hp).mp hi q
  rw [hh, ← Complex.real_smul, sub_eq_add_neg, ← neg_smul, height_shift, hq,
    neg_mul, sub_neg_eq_add, zero_add] at hy
  exact pos_of_mul_pos_right hy ht.le

private theorem reverse_crossing {q : ℕ} {z v w : ℂ} {ℓ : ℝ}
    (h : Crossing p q z v w ℓ) : Crossing p q z (-w) (-v) ℓ := by
  intro a b ha hb hab
  obtain ⟨hb',ha',hd⟩ := h b a hb ha (by linarith)
  rw [smul_neg, sub_neg_eq_add, smul_neg, ← sub_eq_add_neg]
  refine ⟨ha',hb',fun y hy => ?_⟩
  rw [add_comm a, add_comm (‖_‖)]
  exact hd y hy

private theorem ray_unique (hp : 3 ≤ p) {z u : ℂ} {d : ℝ} (hz : z ∈ poly p) (hd : 0 < d)
    (hb : z + d • u ∈ bdry p) (hi : ∀ r : ℝ, 0 < r → r < d → z + r • u ∉ bdry p)
    {t : ℝ} (ht : 0 < t) (hy : z + t • u ∈ bdry p) : t = d := by
  rcases lt_trichotomy t d with hlt|heq|hgt
  · exact (hi t ht hlt hy).elim
  · exact heq
  · obtain ⟨q,_,hq⟩ := (bdry_iff hp).mp hb
    have h0 := height_nonneg hp q hz
    have h1 := height_nonneg hp q ((poly_closed p).frontier_subset hy)
    have h2 := (height_eq_zero_iff hp q ((poly_closed p).frontier_subset hb)).mpr hq
    rw [height_shift] at h1 h2
    have hc : (conj (normal p q) * u).re = 0 := by
      rcases lt_trichotomy (conj (normal p q) * u).re 0 with h|h|h
      · nlinarith
      · exact h
      · nlinarith
    have hm : z + (d/2) • u ∈ poly p := by
      have hvm : Convex ℝ (poly p) := convex_convexHull _ _
      have hm := hvm hz ((poly_closed p).frontier_subset hb)
        (show (0 : ℝ) ≤ 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
      rwa [smul_add,smul_smul,show (1/2 : ℝ)*d = d/2 by ring,← add_assoc,← add_smul,
        show (1/2 : ℝ) + 1/2 = 1 by norm_num,one_smul] at hm
    apply (hi (d/2) (by linarith) (by linarith) _).elim
    apply segment_mem_bdry hp q
    apply (height_eq_zero_iff hp q hm).mp
    rw [height_shift, hc, mul_zero, sub_zero]
    rwa [hc, mul_zero, sub_zero] at h2

private theorem forward_pos (C : Cycle p k γ L) (i : Fin C.n)
    (s : ℝ) (hs : 0 ≤ s) (he : s ≤ C.time i.succ - C.time i.castSucc) :
    (γ (C.time i.castSucc)).1.val + s • C.vel i = (γ (C.time i.castSucc+s)).1.val := by
  rw [C.line i (C.time i.castSucc+s) (by linarith) (by linarith), add_sub_cancel_left, Complex.real_smul]

private theorem backward_pos (C : Cycle p k γ L) (i : Fin C.n)
    (s : ℝ) (hs : 0 ≤ s) (he : s ≤ C.time i.succ - C.time i.castSucc) :
    (γ (C.time i.succ)).1.val + s • -C.vel i = (γ (C.time i.succ-s)).1.val := by
  rw [C.line i (C.time i.succ) (by linarith) le_rfl,
    C.line i (C.time i.succ-s) (by linarith) (by linarith), Complex.real_smul]
  push_cast
  ring

private theorem prev_exists {n : ℕ} (i : Fin n) : ∃ r : Fin n, (r.val+1)%n = i.val := by
  by_cases h : i.val = 0
  · refine ⟨⟨n-1, by omega⟩, ?_⟩
    change (n-1+1)%n = i.val
    rw [show n-1+1 = n by omega,Nat.mod_self,h]
  · refine ⟨⟨i.val-1, by omega⟩, ?_⟩
    change (i.val-1+1)%n = i.val
    rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt i.isLt]

private theorem arriving (hp : 3 ≤ p) {q : ℕ} {z u w : ℂ} {ℓ : ℝ}
    (hl : 0 < ℓ) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hz : z ∈ openSegment ℝ (vtx p q) (vtx p (q+1)))
    (h : Crossing p q z u w ℓ) :
    Crossing p q z u (reflect p q u) ℓ := by
  have hs := openSegment_subset_segment ℝ _ _ hz
  have hm := (poly_closed p).frontier_subset (segment_mem_bdry hp q hs)
  have hh := crossing_reflect hp ((height_eq_zero_iff hp q hm).mpr hs) hu hw hl h
  rwa [← hh]

/-- Each positive ray into either adjoining leg first hits another reflected crossing.
The boundary point on this ray is unique, even when the ray is extended past the chord. -/
theorem seam_next (C : Cycle p k γ L) (hp : 3 ≤ p) (hk : 0 < k) (h : IsKGeod p k γ L)
    (i j : Fin C.n) (hij : (i.val+1)%C.n = j.val)
    (u : ℂ) (hu : u = C.vel j ∨ u = -C.vel i) (q : ℕ) (t : ℝ) (ht : 0 < t)
    (hy : (γ (C.time i.succ)).1.val + t • u ∈ openSegment ℝ (vtx p q) (vtx p (q+1))) :
    Crossing p q ((γ (C.time i.succ)).1.val + t • u) u (reflect p q u) (L/k) := by
  have he : 0 < L / k := div_pos h.1 (by exact_mod_cast hk)
  have hb := segment_mem_bdry hp q (openSegment_subset_segment ℝ _ _ hy)
  rcases hu with rfl | rfl
  · rw [C.seam_join h i j hij] at hy hb ⊢
    let d := C.time j.succ - C.time j.castSucc
    have hd : 0 < d := he.trans_le (C.length j)
    have heq : (γ (C.time j.castSucc)).1.val + d • C.vel j = (γ (C.time j.succ)).1.val := by
      rw [C.forward_pos j d hd.le le_rfl, show C.time j.castSucc+d = C.time j.succ by
        dsimp [d]; ring]
    have hi : ∀ r : ℝ, 0 < r → r < d →
        (γ (C.time j.castSucc)).1.val + r • C.vel j ∉ bdry p := by
      intro r hr hr'
      rw [C.forward_pos j r hr.le hr'.le]
      exact (C.leg j _ (by linarith) (by dsimp [d] at hr'; linarith)).1
    have hh := ray_unique hp (γ (C.time j.castSucc)).1.property hd
      (by rw [heq]; exact C.boundary _) hi ht hb
    rw [hh, heq] at hy ⊢
    let l : Fin C.n := ⟨(j.val+1)%C.n,Nat.mod_lt _ C.pos⟩
    exact arriving hp he (C.unit j) (C.unit l) hy (C.seam_crossing h j l rfl q)
  · let d := C.time i.succ - C.time i.castSucc
    have hd : 0 < d := he.trans_le (C.length i)
    have heq : (γ (C.time i.succ)).1.val + d • -C.vel i = (γ (C.time i.castSucc)).1.val := by
      rw [C.backward_pos i d hd.le le_rfl, show C.time i.succ-d = C.time i.castSucc by
        dsimp [d]; ring]
    have hi : ∀ r : ℝ, 0 < r → r < d →
        (γ (C.time i.succ)).1.val + r • -C.vel i ∉ bdry p := by
      intro r hr hr'
      rw [C.backward_pos i r hr.le hr'.le]
      exact (C.leg i _ (by dsimp [d] at hr'; linarith) (by linarith)).1
    have hh := ray_unique hp (γ (C.time i.succ)).1.property hd
      (by rw [heq]; exact C.boundary _) hi ht hb
    rw [hh, heq] at hy ⊢
    obtain ⟨r,hr⟩ := prev_exists i
    have hc := reverse_crossing (C.seam_crossing h r i hr q)
    rw [C.seam_join h r i hr] at hc
    exact arriving hp he (by rw [norm_neg, C.unit]) (by rw [norm_neg, C.unit]) hy hc

end
end PrimePolygon.Cycle

namespace PrimePolygon.Cycle

open OMA.S_arxiv_1909_09275 OMA.PolyGeo
open scoped ComplexConjugate

noncomputable section

variable {p k : ℕ} {γ : ℝ → Pt p} {L : ℝ}

/-- Every leg traversed in one physical period carries the two endpoint clearance estimates. -/
theorem billiard (C : Cycle p k γ L) (hp : 3 ≤ p) (hk : 0 < k) (h : IsKGeod p k γ L) :
    Nonempty C.Billiard := by
  have he : 0 < L / k := div_pos h.1 (by exact_mod_cast hk)
  let J (i : Fin C.n) : Fin C.n := ⟨(i.val+1)%C.n, Nat.mod_lt _ C.pos⟩
  choose side hside hedge using fun i : Fin C.n =>
    crossing_open hp (C.boundary i.succ) (C.unit i) (C.unit (J i)) he
      (C.seam_crossing h i (J i) rfl 0)
  have hseg (i : Fin C.n) := openSegment_subset_segment ℝ _ _ (hedge i)
  have hz (i : Fin C.n) : height p (side i) (γ (C.time i.succ)).1.val = 0 :=
    (height_eq_zero_iff hp _ (γ _).1.property).mpr (hseg i)
  have hi (i : Fin C.n) := C.seam_inward hp hk h i (side i) (hz i)
  have hr (i j : Fin C.n) (hij : (i.val+1)%C.n = j.val) :
      C.vel j = reflect p (side i) (C.vel i) :=
    crossing_reflect hp (hz i) (C.unit i) (C.unit j) he
      (C.seam_crossing h i j hij (side i))
  refine ⟨⟨side,hside,hedge,hr,hi,?_⟩⟩
  intro i x hx
  rw [Real.tan_eq_sin_div_cos, ← mul_div_assoc, div_le_iff₀ (cos_pos hp)]
  exact crossingWidth hp (hseg i) (C.unit i) (hr i (J i) rfl) (hi i) he
    (C.seam_crossing h i (J i) rfl (side i)) (C.seam_next hp hk h i (J i) rfl) x hx

end
end PrimePolygon.Cycle

namespace PrimePolygon

open OMA.S_arxiv_1909_09275 OMA.PolyGeo

noncomputable section

variable {p k : ℕ} {γ : ℝ → Pt p} {L : ℝ}

/-- The periodic labels, transverse levels and center displacements of the unfolded billiard. -/
structure Transport (C : Cycle p k γ L) where
  w : ℂ
  y : Fin C.n → ℝ
  j : Fin C.n → ℕ
  σ : Fin C.n → ℤ
  norm : ‖w‖ = L
  bound : ∀ i, j i < p
  sign : ∀ i, σ i = 1 ∨ σ i = -1
  clear : ∀ i r, r < p → L * (L / k) * Real.tan (α p) / 2 ≤ |y i - lev p w r|
  flip : ∀ i, y i + y (finRotate C.n i) = lev p w (j i) + lev p w (j i + 1)
  side : ∀ i, (lev p w (j i) < y i ∧ y i < lev p w (j i + 1)) ∨
    (lev p w (j i + 1) < y i ∧ y i < lev p w (j i))
  count : ∀ r, r < p → ∀ i,
    (if y i < lev p w (r+1) then (1 : ℤ) else 0) - (if y i < lev p w r then (1 : ℤ) else 0) =
      (if j i = r then σ i else 0) +
      (if j ((finRotate C.n).symm i) = r then σ ((finRotate C.n).symm i) else 0)
  disp : w = ∑ i, (σ i : ℂ) * (vert p (j i) + vert p (j i+1))
  total : ∑ i, σ i = 0
  residue : ∑ i, (σ i : ZMod p) * ((j i : ZMod p) + 1) = 0

end
end PrimePolygon

namespace PrimePolygon.Unfolding

open OMA.S_arxiv_1909_09275 OMA.PolyGeo
open scoped ComplexConjugate

noncomputable section

variable {p : ℕ}

def rot (r : ZMod p) : ℂ := vtx p r.val

lemma rot_zero (p : ℕ) : rot (0 : ZMod p) = 1 := by simp [rot,vtx_zero]

lemma rot_cast (hp : 3 ≤ p) (s : ℕ) : rot (s : ZMod p) = vtx p s := by
  rw [rot, ZMod.val_natCast, vtx_mod hp]

lemma norm_rot (r : ZMod p) : ‖rot r‖ = 1 := norm_vtx _ _

lemma rot_add (hp : 3 ≤ p) (r s : ZMod p) : rot (r+s) = rot r * rot s := by
  let : NeZero p := ⟨by omega⟩
  rw [rot, ZMod.val_add, vtx_mod hp, vtx_add]
  rfl

lemma rot_neg (hp : 3 ≤ p) (r : ZMod p) : rot (-r) = conj (rot r) := by
  apply mul_right_cancel₀ (show rot r ≠ 0 by rw [← norm_ne_zero_iff,norm_rot]; norm_num)
  rw [← rot_add hp, neg_add_cancel, rot_zero, Complex.conj_mul', norm_rot]
  norm_num

lemma rot_injective (hp : 3 ≤ p) : Function.Injective (rot (p := p)) := by
  let : NeZero p := ⟨by omega⟩
  have hr : IsPrimitiveRoot (vtx p 1) p := by
    simpa only [vtx,Nat.cast_one,mul_one] using Complex.isPrimitiveRoot_exp p (by omega)
  intro r s h
  rw [rot, rot, vtx_pow, vtx_pow p s.val] at h
  exact ZMod.val_injective p (hr.pow_inj (ZMod.val_lt r) (ZMod.val_lt s) h)

/-- Maps to one common copy of the regular polygon. Odd legs reverse orientation. -/
def frame (r : ZMod p) (s : ℤ) (x : ℂ) : ℂ := rot r * (if s = 1 then x else conj x)

def label (r : ZMod p) (s : ℤ) (b : ℕ) : ZMod p :=
  if s = 1 then r + b else r - b - 1

def update (r : ZMod p) (s : ℤ) (b : ℕ) : ZMod p := 2 * label r s b + 1 - r

lemma label_update (r : ZMod p) {s : ℤ} (hs : s = 1 ∨ s = -1) (b : ℕ) :
    label (update r s b) (-s) b = label r s b := by
  rcases hs with rfl|rfl <;> norm_num [label,update] <;> ring

lemma frame_add (r : ZMod p) (s : ℤ) (x y : ℂ) :
    frame r s (x+y) = frame r s x + frame r s y := by
  by_cases h : s=1 <;> simp [frame,h,mul_add]

lemma frame_smul (r : ZMod p) (s : ℤ) (x : ℂ) (t : ℝ) :
    frame r s (t • x) = t • frame r s x := by
  by_cases h : s=1 <;> simp [frame, h, Complex.real_smul] <;> ring

lemma frame_before (hp : 3 ≤ p) (r : ZMod p) (b : ℕ) :
    frame r 1 (vtx p b) = rot (label r 1 b) ∧
    frame r 1 (vtx p (b+1)) = rot (label r 1 b + 1) := by
  simp only [frame,label, if_true]
  rw [← rot_cast hp b, ← rot_cast hp (b+1), ← rot_add hp, ← rot_add hp, Nat.cast_add, Nat.cast_one,
    ← add_assoc]
  exact ⟨rfl,rfl⟩

lemma frame_after (hp : 3 ≤ p) (r : ZMod p) (b : ℕ) :
    frame r (-1) (vtx p b) = rot (label r (-1) b + 1) ∧
    frame r (-1) (vtx p (b+1)) = rot (label r (-1) b) := by
  norm_num [frame,label]
  rw [← rot_cast hp b, ← rot_cast hp (b+1), ← rot_neg hp, ← rot_neg hp,
    ← rot_add hp, ← rot_add hp, Nat.cast_add, Nat.cast_one]
  constructor <;> congr 1 <;> ring

lemma rot_normal_sq (hp : 3 ≤ p) (b : ℕ) :
    (normal p b)^2 = rot ((b : ZMod p) + (b : ZMod p) + 1) := by
  rw [normal, mul_pow, u_sq, rot_add hp, rot_add hp, rot_cast hp, sq]
  have h : rot (1 : ZMod p) = vtx p 1 := by simpa using rot_cast hp 1
  rw [h]

lemma frame_bounce (hp : 3 ≤ p) (r : ZMod p) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (b : ℕ) (v : ℂ) :
    frame (update r s b) (-s) (reflect p b v) = -frame r s v := by
  rw [reflect, rot_normal_sq hp]
  rcases hs with rfl|rfl
  · norm_num [frame]
    rw [← rot_neg hp, ← mul_assoc, ← rot_add hp]
    have he : update r 1 b + -((b : ZMod p)+(b : ZMod p)+1) = r := by norm_num [update,label]; ring
    rw [he]
  · norm_num [frame]
    rw [← mul_assoc, ← rot_add hp]
    have he : update r (-1) b + ((b : ZMod p)+(b : ZMod p)+1) = r := by norm_num [update,label]; ring
    rw [he]

lemma trans_rot (r : ZMod p) (x y : ℂ) :
    trans (rot r * x) (rot r * y) = trans x y := by
  have hr : (rot r).re^2 + (rot r).im^2 = 1 := by
    have h := congrArg (fun z : ℂ => z.re) (Complex.conj_mul' (rot r))
    rw [norm_rot] at h
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_one, one_pow,
      Complex.one_re] at h
    nlinarith
  simp only [trans, Complex.mul_re, Complex.mul_im]
  linear_combination (x.re*y.im - x.im*y.re)*hr

lemma frame_trans (r : ZMod p) {s : ℤ} (hs : s = 1 ∨ s = -1) (x y : ℂ) :
    trans ((s : ℂ) * frame r s x) (frame r s y) = trans x y := by
  rcases hs with rfl | rfl
  · simpa [frame] using trans_rot r x y
  · norm_num [frame]
    rw [← mul_neg, trans_rot]
    simp [trans]

end
end PrimePolygon.Unfolding

namespace PrimePolygon.Unfolding

open OMA.S_arxiv_1909_09275 OMA.PolyGeo
open scoped ComplexConjugate

noncomputable section

variable {p k n : ℕ} {γ : ℝ → Pt p} {L : ℝ}

lemma rotate_val (i : Fin n) : (finRotate n i).val = (i.val+1)%n := by
  let : NeZero n := ⟨(Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt).ne'⟩
  rw [finRotate_apply, Fin.add_def]
  simp only [Fin.val_one',Nat.add_mod_mod]

private def idx (hn : 0 < n) (q : ℕ) : Fin n := ⟨q%n, Nat.mod_lt _ hn⟩

private def turns (p : ℕ) (hn : 0 < n) (b : Fin n → ℕ) : ℕ → ZMod p
  | 0 => 0
  | q+1 => update (turns p hn b q) ((-1)^q) (b (idx hn q))

/-- Frame indices and signs along a whole period, including the closing transition. -/
structure Layout {p k : ℕ} {γ : ℝ → Pt p} {L : ℝ}
    {C : Cycle p k γ L} (B : C.Billiard) where
  d : ℂ
  s : Fin C.n → ℤ
  r : Fin C.n → ZMod p
  unit : ‖d‖ = 1
  sign (i : Fin C.n) : s i = 1 ∨ s i = -1
  alt (i : Fin C.n) : s (finRotate C.n i) = -s i
  step (i : Fin C.n) : r (finRotate C.n i) = update (r i) (s i) (B.side i)
  ray (i : Fin C.n) : frame (r i) (s i) (C.vel i) = (s i : ℂ) * d

theorem layout {C : Cycle p k γ L} (B : C.Billiard) (hp : 3 ≤ p) :
    Nonempty (Layout B) := by
  let b := B.side
  let R := turns p C.pos b
  let D := C.vel (idx C.pos 0)
  have hstep (q : ℕ) : R (q+1) = update (R q) ((-1)^q) (b (idx C.pos q)) := by
    simp only [R, turns]
  have he (q : ℕ) (hq : q ≤ C.n) :
      frame (R q) ((-1)^q) (C.vel (idx C.pos q)) = ((-1 : ℂ)^q) * D := by
    induction q with
    | zero =>
      change frame (0 : ZMod p) _ D = _
      simp [frame, rot_zero]
    | succ q ih =>
      have hle : q < C.n := by omega
      have hbo := B.bounce (idx C.pos q) (idx C.pos (q+1))
        (by simp only [idx,Nat.mod_eq_of_lt hle])
      rw [hstep, pow_succ, mul_neg_one, hbo, frame_bounce hp _ (neg_one_pow_eq_or ℤ q),
        ih hle.le, pow_succ]
      ring
  have hdn : D ≠ 0 := by rw [← norm_ne_zero_iff,show ‖D‖=1 from C.unit _]; norm_num
  have hend : R C.n = 0 := by
    have hh := he C.n le_rfl
    rw [show idx C.pos C.n = idx C.pos 0 by apply Fin.ext; simp [idx],
      C.even.neg_one_pow, C.even.neg_one_pow, frame, if_pos rfl] at hh
    apply rot_injective hp
    rw [rot_zero]
    exact mul_right_cancel₀ hdn hh
  have hshift {A : Type} (f : ℕ → A) (hf : f C.n = f 0) (i : Fin C.n) :
      f (finRotate C.n i).val = f (i.val+1) := by
    rw [rotate_val]
    by_cases h : i.val+1 < C.n
    · rw [Nat.mod_eq_of_lt h]
    · rw [show i.val+1=C.n by omega,Nat.mod_self,hf]
  refine ⟨⟨D, (fun i => (-1)^i.val), (fun i => R i.val), C.unit _, fun i => neg_one_pow_eq_or _ _,
    ?_, ?_, ?_⟩⟩
  · intro i
    have hh := hshift (fun q => (-1:ℤ)^q) (by simp [C.even.neg_one_pow]) i
    simpa only [pow_succ,mul_neg_one] using hh
  · intro i
    have h0 : R 0 = 0 := rfl
    rw [hshift R (hend.trans h0.symm), hstep,
      show idx C.pos i.val = i by apply Fin.ext; exact Nat.mod_eq_of_lt i.isLt]
  · intro i
    have hh := he i.val i.isLt.le
    rw [show idx C.pos i.val = i by apply Fin.ext; exact Nat.mod_eq_of_lt i.isLt] at hh
    push_cast
    exact hh

end
end PrimePolygon.Unfolding

namespace PrimePolygon.Unfolding

open OMA.S_arxiv_1909_09275 OMA.PolyGeo
open scoped ComplexConjugate

noncomputable section

variable {p k : ℕ} {γ : ℝ → Pt p} {L : ℝ}
variable {C : Cycle p k γ L} {B : C.Billiard}

lemma rot_succ (hp : 3 ≤ p) (r : ZMod p) : rot (r+1) = vtx p (r.val+1) := by
  rw [rot_add hp,vtx_add,rot]
  have : rot (1 : ZMod p) = vtx p 1 := by simpa using rot_cast hp 1
  rw [this]

lemma frame_pair (hp : 3 ≤ p) (r : ZMod p) {s : ℤ} (hs : s = 1 ∨ s = -1) (b : ℕ)
    {z : ℂ} (hz : z ∈ segment ℝ (vtx p b) (vtx p (b+1))) :
    frame r s z + frame (update r s b) (-s) z =
      vtx p (label r s b).val + vtx p ((label r s b).val+1) := by
  obtain ⟨a,c,ha,hc,hac,rfl⟩ := hz
  rw [frame_add,frame_add,frame_smul,frame_smul,frame_smul,frame_smul]
  rw [← rot_succ hp,← show rot (label r s b) = vtx p (label r s b).val from rfl]
  have hunit : (a : ℂ) + (c : ℂ) = 1 := by exact_mod_cast hac
  have hh := label_update r hs b
  rcases hs with rfl|rfl
  · obtain ⟨h₁,h₂⟩ := frame_before hp r b
    obtain ⟨h₃,h₄⟩ := frame_after hp (update r 1 b) b
    rw [h₁,h₂,h₃,h₄,hh]
    simp only [Complex.real_smul]
    linear_combination (rot (label r 1 b) + rot (label r 1 b + 1))*hunit
  · rw [neg_neg] at hh ⊢
    obtain ⟨h₁,h₂⟩ := frame_after hp r b
    obtain ⟨h₃,h₄⟩ := frame_before hp (update r (-1) b) b
    rw [h₁,h₂,h₃,h₄,hh]
    simp only [Complex.real_smul]
    linear_combination (rot (label r (-1) b) + rot (label r (-1) b + 1))*hunit

namespace Layout

def J (A : Layout B) (i : Fin C.n) : ℕ := (label (A.r i) (A.s i) (B.side i)).val
def V (A : Layout B) : ℂ := L • A.d
def exit (A : Layout B) (i : Fin C.n) : ℂ := frame (A.r i) (A.s i) (γ (C.time i.succ)).1.val
def enter (A : Layout B) (i : Fin C.n) : ℂ := frame (A.r i) (A.s i) (γ (C.time i.castSucc)).1.val
def Y (A : Layout B) (i : Fin C.n) : ℝ := trans A.V (A.exit i)

lemma bound (A : Layout B) (hp : 3 ≤ p) (i : Fin C.n) : A.J i < p := by
  let : NeZero p := ⟨by omega⟩
  exact ZMod.val_lt _

lemma leg_sum (A : Layout B) (hp : 3 ≤ p) (h : IsKGeod p k γ L) (i : Fin C.n) :
    A.exit i + A.enter (finRotate C.n i) = vtx p (A.J i) + vtx p (A.J i+1) := by
  rw [exit,enter,← C.seam_join h i _ (rotate_val i).symm,A.alt,A.step]
  exact frame_pair hp _ (A.sign i) _ (openSegment_subset_segment ℝ _ _ (B.edge i))

lemma leg_eq (A : Layout B) (i : Fin C.n) :
    A.exit i = A.enter i + (C.time i.succ - C.time i.castSucc) • ((A.s i : ℂ) * A.d) := by
  have he : i.castSucc < i.succ := Fin.castSucc_lt_succ
  rw [exit,C.line i _ (C.increasing he).le le_rfl,← Complex.real_smul,
    frame_add,frame_smul,A.ray,enter]

lemma transfer (A : Layout B) (i : Fin C.n) (z : ℂ) :
    trans A.V (frame (A.r i) (A.s i) z) = L * trans (C.vel i) z := by
  have h := frame_trans (A.r i) (A.sign i) (C.vel i) z
  have hs : (A.s i : ℂ) * ((A.s i : ℂ) * A.d) = A.d := by
    rcases A.sign i with h|h <;> simp [h]
  rw [A.ray,hs] at h
  rw [← h, V]
  simp only [trans,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

lemma along (A : Layout B) (i : Fin C.n) : A.Y i = trans A.V (A.enter i) := by
  rw [Y,leg_eq,V]
  rcases A.sign i with h|h <;> rw [h] <;> norm_num [trans,Complex.smul_re,Complex.smul_im] <;> ring

lemma flip (A : Layout B) (hp : 3 ≤ p) (h : IsKGeod p k γ L) (i : Fin C.n) :
    A.Y i + A.Y (finRotate C.n i) =
      trans A.V (vtx p (A.J i)) + trans A.V (vtx p (A.J i+1)) := by
  have add (a b : ℂ) : trans A.V a + trans A.V b = trans A.V (a+b) := by
    simp only [trans,Complex.add_re,Complex.add_im]
    ring
  rw [A.along (finRotate C.n i),Y,add,add,A.leg_sum hp h]

end Layout

end
end PrimePolygon.Unfolding

namespace PrimePolygon.Unfolding

open OMA.S_arxiv_1909_09275 OMA.PolyGeo
open scoped ComplexConjugate

noncomputable section

variable {p k : ℕ} {γ : ℝ → Pt p} {L : ℝ}
variable {C : Cycle p k γ L} {B : C.Billiard}

/-- The signed distance in the transverse coordinate along one physical side. -/
lemma trans_side {i : ℕ} {z : ℂ} (hp : 3 ≤ p)
    (hz : z ∈ segment ℝ (vtx p i) (vtx p (i+1))) (v : ℂ) :
    trans v z - trans v (vtx p i) = ‖z - vtx p i‖ * (conj (normal p i) * v).re ∧
    trans v (vtx p (i+1)) - trans v z = ‖z - vtx p (i+1)‖ * (conj (normal p i) * v).re := by
  have he (x y : ℂ) (t : ℝ) (ht : 0 ≤ t) (hh : x-y = t • tangent p i) :
      trans v x - trans v y = ‖x-y‖ * (conj (normal p i) * v).re := by
    have he' : trans v x - trans v y = trans v (x-y) := by
      simp only [trans,Complex.sub_re,Complex.sub_im]
      ring
    rw [he', hh, norm_smul, norm_tangent, Real.norm_of_nonneg ht, mul_one]
    simp only [trans,tangent,Complex.smul_re,Complex.smul_im,Complex.mul_re,Complex.mul_im,
      Complex.conj_re,Complex.conj_im,Complex.I_re,Complex.I_im,smul_eq_mul]
    ring
  rw [norm_sub_rev z (vtx p (i+1))]
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hz
  have hsin := sin_pos hp
  constructor
  · apply he _ _ (b * (2 * Real.sin (α p))) (by positivity)
    rw [← smul_smul, ← vtx_sub,smul_sub, show a = 1-b by linarith, sub_smul,one_smul]
    abel
  · apply he _ _ (a * (2 * Real.sin (α p))) (by positivity)
    rw [← smul_smul, ← vtx_sub,smul_sub, show b = 1-a by linarith, sub_smul,one_smul]
    abel

lemma raw_gap (B : C.Billiard) (hp : 3 ≤ p) (h : IsKGeod p k γ L) (i : Fin C.n) :
    let d := L * (L/k) * Real.tan (α p) / 2
    let t := L * trans (C.vel i) (γ (C.time i.succ)).1.val
    L * trans (C.vel i) (vtx p (B.side i)) ≤ t-d ∧
      t+d ≤ L * trans (C.vel i) (vtx p (B.side i+1)) := by
  obtain ⟨h₁,h₂⟩ := trans_side hp (openSegment_subset_segment ℝ _ _ (B.edge i)) (C.vel i)
  have hL := mul_le_mul_of_nonneg_left (B.width i _ (Or.inl rfl)) h.1.le
  have hR := mul_le_mul_of_nonneg_left (B.width i _ (Or.inr rfl)) h.1.le
  dsimp only
  constructor
  · nlinarith only [hL,congrArg (fun r : ℝ => L*r) h₁]
  · nlinarith only [hR,congrArg (fun r : ℝ => L*r) h₂]

def swivel (p : ℕ) : ℂ := -Complex.I * u p

lemma norm_swivel (p : ℕ) : ‖swivel p‖ = 1 := by simp [swivel,norm_u]

lemma swivel_vert (p i : ℕ) : swivel p * vtx p i = vert p i := by
  rw [swivel,mul_assoc,u,vtx_exp,← Complex.exp_add]
  have hh : ((α p : ℂ) * Complex.I + ((2*i*α p : ℝ) : ℂ) * Complex.I) =
      (((2*(i : ℝ)+1)*(Real.pi / p) : ℝ) : ℂ) * Complex.I := by
    unfold α
    push_cast
    ring
  rw [hh]
  apply Complex.ext <;> simp only [vert,vx,vy,Complex.neg_re,Complex.neg_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im] <;>
    ring

lemma swivel_lev (p i : ℕ) (v : ℂ) :
    lev p (swivel p * v) i = trans v (vtx p i) := by
  have hr : (swivel p).re^2 + (swivel p).im^2 = 1 := by
    have hh := congrArg (fun z : ℂ => z.re) (Complex.conj_mul' (swivel p))
    rw [norm_swivel] at hh
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_one, one_pow,
      Complex.one_re] at hh
    nlinarith
  rw [lev,← swivel_vert]
  simp only [trans,Complex.mul_re,Complex.mul_im]
  linear_combination (v.re*(vtx p i).im - v.im*(vtx p i).re)*hr

end
end PrimePolygon.Unfolding

namespace PrimePolygon.Unfolding

open OMA.S_arxiv_1909_09275 OMA.PolyGeo
open scoped ComplexConjugate

noncomputable section

variable {p k : ℕ} {γ : ℝ → Pt p} {L : ℝ}
variable {C : Cycle p k γ L} {B : C.Billiard}

namespace Layout

lemma exit_gap (A : Layout B) (hp : 3 ≤ p) (h : IsKGeod p k γ L) (i : Fin C.n) :
    let δ := L * (L / k) * Real.tan (α p) / 2
    (A.s i = 1 ∧ trans A.V (vtx p (A.J i)) ≤ A.Y i - δ ∧
      A.Y i + δ ≤ trans A.V (vtx p (A.J i+1))) ∨
    (A.s i = -1 ∧ trans A.V (vtx p (A.J i+1)) ≤ A.Y i - δ ∧
      A.Y i + δ ≤ trans A.V (vtx p (A.J i))) := by
  have h₀ := raw_gap B hp h i
  have ht := A.transfer i
  have h₁ := ht (vtx p (B.side i))
  have h₂ := ht (vtx p (B.side i+1))
  rw [Y,exit,ht,J,← rot_succ hp]
  rcases A.sign i with hs|hs
  · rw [hs,(frame_before hp _ _).1] at h₁
    rw [hs,(frame_before hp _ _).2] at h₂
    rw [hs,← show rot (label (A.r i) 1 (B.side i)) =
      vtx p (label (A.r i) 1 (B.side i)).val from rfl,h₁,h₂]
    exact Or.inl ⟨rfl,h₀⟩
  · rw [hs,(frame_after hp _ _).1] at h₁
    rw [hs,(frame_after hp _ _).2] at h₂
    rw [hs,← show rot (label (A.r i) (-1) (B.side i)) =
      vtx p (label (A.r i) (-1) (B.side i)).val from rfl,h₁,h₂]
    exact Or.inr ⟨rfl,h₀⟩

lemma time_sum (C : Cycle p k γ L) :
    ∑ i : Fin C.n, (C.time i.succ - C.time i.castSucc) = L := by
  have h := (Fin.sum_univ_succ C.time).symm.trans (Fin.sum_univ_castSucc C.time)
  rw [C.period] at h
  rw [Finset.sum_sub_distrib]
  linarith

lemma displacement (A : Layout B) (hp : 3 ≤ p) (h : IsKGeod p k γ L) :
    A.V = ∑ i, (A.s i : ℂ) * (vtx p (A.J i) + vtx p (A.J i+1)) := by
  have hs (i : Fin C.n) : (A.s i : ℂ) * (A.exit i - A.enter i) =
      ((C.time i.succ - C.time i.castSucc : ℝ) : ℂ) * A.d := by
    rw [A.leg_eq,add_sub_cancel_left,Complex.real_smul]
    rcases A.sign i with h|h <;> simp [h]
  calc
    A.V = ∑ i : Fin C.n, ((C.time i.succ - C.time i.castSucc : ℝ) : ℂ) * A.d := by
      rw [V, Complex.real_smul, ← Finset.sum_mul, ← Complex.ofReal_sum, time_sum C]
    _ = ∑ i, (A.s i : ℂ) * (A.exit i - A.enter i) := by simp only [hs]
    _ = (∑ i, (A.s i : ℂ) * A.exit i) - ∑ i, (A.s i : ℂ) * A.enter i := by
      simp only [mul_sub,Finset.sum_sub_distrib]
    _ = _ := by
      rw [← Equiv.sum_comp (finRotate C.n) (fun i => (A.s i : ℂ) * A.enter i),
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [A.alt,Int.cast_neg,neg_mul,sub_neg_eq_add,← mul_add,A.leg_sum hp h]

lemma disp (A : Layout B) (hp : 3 ≤ p) (h : IsKGeod p k γ L) :
    swivel p * A.V = ∑ i, (A.s i : ℂ) * (vert p (A.J i) + vert p (A.J i+1)) := by
  rw [A.displacement hp h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← swivel_vert,← swivel_vert]
  ring

end Layout

end
end PrimePolygon.Unfolding

namespace PrimePolygon.Unfolding.Layout

open OMA.S_arxiv_1909_09275

variable {p k : ℕ} {γ : ℝ → Pt p} {L : ℝ}
variable {C : Cycle p k γ L} {B : C.Billiard}

theorem total (A : Layout B) : ∑ i, A.s i = 0 := by
  have hm := Equiv.sum_comp (finRotate C.n) A.s
  simp_rw [A.alt, Finset.sum_neg_distrib] at hm
  omega

theorem residue (A : Layout B) (hp : p.Prime) (ho : Odd p) :
    ∑ i, (A.s i : ZMod p) * ((A.J i : ZMod p) + 1) = 0 := by
  let _hp : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    have hgt : 2 < p := by
      obtain ⟨m,hm⟩ := ho
      have := hp.two_le
      omega
    exact_mod_cast (show ((2 : ℕ) : ZMod p) ≠ 0 from
      fun h => hgt.not_ge (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h)))
  let f (i : Fin C.n) := (A.s i : ZMod p) * A.r i
  have hid (i : Fin C.n) :
      2 * ((A.s i : ZMod p) * ((A.J i : ZMod p) + 1)) =
        f i - f (finRotate C.n i) + A.s i := by
    dsimp only [f,J]
    rw [ZMod.natCast_zmod_val,A.alt,A.step,Int.cast_neg,update]
    ring
  have hzero : ∑ i, (A.s i : ZMod p) = 0 := by
    rw [← Int.cast_sum,A.total,Int.cast_zero]
  apply mul_left_cancel₀ htwo
  rw [mul_zero,Finset.mul_sum]
  simp_rw [hid,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Equiv.sum_comp,hzero,sub_self,add_zero]

end PrimePolygon.Unfolding.Layout

namespace PrimePolygon

open OMA.S_arxiv_1909_09275 OMA.PolyGeo Unfolding

noncomputable section

variable {p k : ℕ} {γ : ℝ → Pt p} {L : ℝ}

/-- The periodic signed edge data of the physical billiard, in the rotated polygon with
a horizontal bottom side. -/
theorem Cycle.Billiard.transport (C : Cycle p k γ L) (B : C.Billiard)
    (hp : p.Prime) (ho : Odd p) (hk : 0 < k) (h : IsKGeod p k γ L) :
    Nonempty (Transport C) := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨m,hm⟩ := ho
    omega
  obtain ⟨A⟩ := layout B hp3
  have hd : 0 < L * (L / k) * Real.tan (α p) / 2 := by
    have hl := h.1
    have ht : 0 < Real.tan (α p) := by
      rw [Real.tan_eq_sin_div_cos]
      exact div_pos (sin_pos hp3) (cos_pos hp3)
    positivity
  obtain ⟨hclear,hside,hcount⟩ := chord_data C.pos A.J A.s A.Y A.V _ hp3
    (A.bound hp3) hd A.alt (A.flip hp3 h) (A.exit_gap hp3 h)
  refine ⟨⟨swivel p * A.V, A.Y, A.J, A.s, ?_, A.bound hp3, A.sign, ?_, ?_, ?_, ?_,
    A.disp hp3 h, A.total, A.residue hp ho⟩⟩
  · rw [norm_mul,norm_swivel,one_mul,Layout.V,norm_smul,Real.norm_of_nonneg h.1.le,A.unit,
      mul_one]
  · simpa only [swivel_lev] using hclear
  · simpa only [swivel_lev] using A.flip hp3 h
  · simpa only [swivel_lev] using hside
  · simpa only [swivel_lev] using hcount

end
end PrimePolygon

namespace PrimePolygon

open OMA.S_arxiv_1909_09275 Complex
noncomputable section

variable {p k : ℕ} {γ : ℝ → Pt p} {L : ℝ} {C : Cycle p k γ L}

namespace Transport

open Finset

private lemma eval_moment (T : Transport C) {F : ℝ → ℝ}
    (hd : ∀ r, r < p → F (lev p T.w (r+1)) - F (lev p T.w r) =
      ((∑ i : Fin C.n, if T.j i = r then T.σ i else 0 : ℤ) : ℝ)) :
    moment p T.w F = T.w := by
  calc
    moment p T.w F = ∑ r ∈ range p, ∑ i : Fin C.n,
        (if T.j i = r then (T.σ i : ℂ) * (vert p r + vert p (r+1)) else 0) := by
      apply sum_congr rfl
      intro r hr
      rw [hd r (mem_range.mp hr)]
      push_cast
      rw [Finset.sum_mul]
      refine sum_congr rfl fun i _ => ?_
      by_cases h : T.j i = r <;> simp [h]
    _ = T.w := by
      rw [Finset.sum_comm]
      refine Eq.trans ?_ T.disp.symm
      apply sum_congr rfl
      intro i _
      simp [T.bound i]

private lemma side_formula (p j : ℕ) :
    vert p j + vert p (j+1) =
      (-2 * I * ↑(Real.cos (Real.pi/p))) * root p ^ (j+1) := by
  induction j with
  | zero =>
    have e₀ : e p ≠ 0 := Complex.exp_ne_zero _
    have ha : e p + (e p)⁻¹ = ↑(2 * Real.cos (Real.pi / p)) := by
      unfold e
      rw [← Complex.exp_neg, ofReal_mul, ofReal_ofNat, ofReal_cos, Complex.cos]
      ring
    have hv : vert p 0 = e p * (-I) := by
      rw [Direction.vert_exp,e]
      simp
    rw [Direction.vert_next,hv,root]
    rw [ofReal_mul,ofReal_ofNat] at ha
    have hq := congrArg (fun z => z * (e p)^2 * (-I)) ha
    rw [add_mul,sq,← mul_assoc (e p)⁻¹, inv_mul_cancel₀ e₀, one_mul] at hq
    linear_combination hq
  | succ j ih =>
    calc
      _ = root p * (vert p j + vert p (j+1)) := by
        rw [mul_add, ← Direction.vert_next, ← Direction.vert_next]
      _ = _ := by rw [ih,pow_succ _ (j+1)]; ring

end Transport

theorem Transport.record (T : Transport C) (hp : 3 ≤ p) (hk : 0 < k) (hL : 0 < L) :
    ∃ F, Record p (L * (L / k) * Real.tan (Real.pi / p) / 2) T.w F := by
  have hp₀ : 0 < p := by omega
  have ht : 0 < Real.tan (Real.pi/p) := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos (OMA.PolyGeo.sin_pos hp) (OMA.PolyGeo.cos_pos hp)
  have hper : lev p T.w p = lev p T.w 0 := by rw [lev,lev,vert_period hp₀]
  obtain ⟨F,hmono,_,hmir,hflat,hint,hd,hcolor⟩ :=
    exists_potential C.pos hp₀ (lev p T.w) T.y T.j T.σ
      (L * (L / k) * Real.tan (Real.pi / p) / 2) (by positivity)
      hper T.bound T.clear T.flip T.side T.count
  refine ⟨F,hmono,hflat,hint,hmir,?_,T.eval_moment hd⟩
  intro C' hc
  obtain ⟨d, hd'⟩ := hcolor C' hc
  exact ⟨d,fun _ _ => hd' _ _⟩

theorem Transport.aug (T : Transport C) (hp : 3 ≤ p) :
    Aug p (root p) ((T.w / (-2 * I * ↑(Real.cos (Real.pi / p)))) / (root p - 1)) 0 := by
  let b := -2 * I * ↑(Real.cos (Real.pi / p))
  have hb : b ≠ 0 := by
    have hc : 0 < Real.cos (Real.pi / p) := OMA.PolyGeo.cos_pos hp
    exact mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hc.ne')
  have hh : T.w / b = ∑ i, (T.σ i : ℂ) * (root p ^ (T.j i + 1) - 1) := by
    have hσ : ∑ i, (T.σ i : ℂ) = 0 := by exact_mod_cast T.total
    simp_rw [mul_sub,mul_one]
    rw [Finset.sum_sub_distrib,hσ,sub_zero]
    refine Eq.trans (congrArg (· / b) T.disp) ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Transport.side_formula,div_eq_iff hb]
    unfold b
    ring
  have hz := (root_prim (show 0 < p by omega)).ne_one (by omega)
  have hw (i : Fin C.n) : Aug p (root p) (T.σ i) (T.σ i) :=
    ⟨T.σ i, by simp, by simp⟩
  have hsum := Aug.sum Finset.univ fun i => (hw i).mul (Aug.chord p hz (T.j i + 1) 0)
  change Aug p (root p) ((T.w / b) / (root p - 1)) 0
  rw [hh, Finset.sum_div]
  simpa only [pow_zero,Nat.cast_add,Nat.cast_one,Nat.cast_zero,sub_zero,T.residue,
    mul_div_assoc] using hsum

end
end PrimePolygon

-- Upper bound adapted from PR #222647. The boundary estimates use the polygon lemmas above.
section

open Complex OMA.S_arxiv_1909_09275

namespace OMA.H1Aux1909


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/arxiv-1909.09275.R1.H1.lean#L8-L48 (via LTS Wiki)
lemma poly_core (m1 m2 c s α β b1 b2 : ℝ) (hzc : c ^ 2 + s ^ 2 = 1) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h1 : α + β ≤ 1) (hbm : m1 ^ 2 + m2 ^ 2 ≤ b1 ^ 2 + b2 ^ 2) :
    0 ≤ 2 * ((α + β) ^ 2 * ((m1 ^ 2 + m2 ^ 2) * ((c - 1) ^ 2 + s ^ 2))) *
        ((m1 + α * ((m1 * c + m2 * s) - m1) - b1) ^ 2 + (m2 + α * ((m2 * c - m1 * s) - m2) - b2) ^ 2 +
          ((b1 - (m1 + β * ((m1 * c - m2 * s) - m1))) ^ 2 + (b2 - (m2 + β * ((m2 * c + m1 * s) - m2))) ^ 2)) -
        ((m1 + α * ((m1 * c + m2 * s) - m1) - b1) ^ 2 + (m2 + α * ((m2 * c - m1 * s) - m2) - b2) ^ 2 -
          ((b1 - (m1 + β * ((m1 * c - m2 * s) - m1))) ^ 2 + (b2 - (m2 + β * ((m2 * c + m1 * s) - m2))) ^ 2)) ^ 2 -
        ((α + β) ^ 2 * ((m1 ^ 2 + m2 ^ 2) * ((c - 1) ^ 2 + s ^ 2))) ^ 2 := by
  have hc : c ≤ 1 := by nlinarith [sq_nonneg s, sq_nonneg (c - 1)]
  have key : 2 * ((α + β) ^ 2 * ((m1 ^ 2 + m2 ^ 2) * ((c - 1) ^ 2 + s ^ 2))) *
        ((m1 + α * ((m1 * c + m2 * s) - m1) - b1) ^ 2 + (m2 + α * ((m2 * c - m1 * s) - m2) - b2) ^ 2 +
          ((b1 - (m1 + β * ((m1 * c - m2 * s) - m1))) ^ 2 + (b2 - (m2 + β * ((m2 * c + m1 * s) - m2))) ^ 2)) -
        ((m1 + α * ((m1 * c + m2 * s) - m1) - b1) ^ 2 + (m2 + α * ((m2 * c - m1 * s) - m2) - b2) ^ 2 -
          ((b1 - (m1 + β * ((m1 * c - m2 * s) - m1))) ^ 2 + (b2 - (m2 + β * ((m2 * c + m1 * s) - m2))) ^ 2)) ^ 2 -
        ((α + β) ^ 2 * ((m1 ^ 2 + m2 ^ 2) * ((c - 1) ^ 2 + s ^ 2))) ^ 2 =
      (8 * (1 - c) * ((m1 ^ 2 + m2 ^ 2) * ((c - 1) ^ 2 + s ^ 2)) * α * β * (α + β)) *
          (b1 ^ 2 + b2 ^ 2 - (m1 ^ 2 + m2 ^ 2)) +
        (4 * ((α + β) ^ 2 * ((m1 ^ 2 + m2 ^ 2) * ((c - 1) ^ 2 + s ^ 2)))
          - 8 * (1 - c) * ((m1 ^ 2 + m2 ^ 2) * ((c - 1) ^ 2 + s ^ 2)) * α * β * (α + β)
          - 4 * ((α * ((m1 * c + m2 * s) - m1) - β * ((m1 * c - m2 * s) - m1)) ^ 2 +
                 (α * ((m2 * c - m1 * s) - m2) - β * ((m2 * c + m1 * s) - m2)) ^ 2)) *
          ((b1 - m1) ^ 2 + (b2 - m2) ^ 2) +
        4 * ((b1 - m1) * (α * ((m2 * c - m1 * s) - m2) - β * ((m2 * c + m1 * s) - m2)) -
             (b2 - m2) * (α * ((m1 * c + m2 * s) - m1) - β * ((m1 * c - m2 * s) - m1))) ^ 2 := by
    ring
  have hK : 4 * ((α + β) ^ 2 * ((m1 ^ 2 + m2 ^ 2) * ((c - 1) ^ 2 + s ^ 2)))
          - 8 * (1 - c) * ((m1 ^ 2 + m2 ^ 2) * ((c - 1) ^ 2 + s ^ 2)) * α * β * (α + β)
          - 4 * ((α * ((m1 * c + m2 * s) - m1) - β * ((m1 * c - m2 * s) - m1)) ^ 2 +
                 (α * ((m2 * c - m1 * s) - m2) - β * ((m2 * c + m1 * s) - m2)) ^ 2)
        = 16 * α * β * (m1 ^ 2 + m2 ^ 2) * (1 - c) ^ 2 * (1 - α - β) := by
    have hs : s ^ 2 = 1 - c ^ 2 := by linarith
    ring_nf; rw [hs]; ring
  rw [key, hK]
  have h1c : 0 ≤ 1 - c := by linarith
  have : 0 ≤ 1 - α - β := by linarith
  have hL : 0 ≤ (m1 ^ 2 + m2 ^ 2) * ((c - 1) ^ 2 + s ^ 2) := by positivity
  have := sub_nonneg.mpr hbm
  have : 0 ≤ 8 * (1 - c) * ((m1 ^ 2 + m2 ^ 2) * ((c - 1) ^ 2 + s ^ 2)) * α * β * (α + β) := by
    have : 0 ≤ α + β := by linarith
    positivity
  positivity

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/arxiv-1909.09275.R1.H1.lean#L50-L64 (via LTS Wiki)
lemma real_final (P R T : ℝ) (hP : 0 ≤ P) (hR : 0 ≤ R) (hΔ : |P - R| ≤ T)
    (hG : 0 ≤ 2 * T ^ 2 * (P ^ 2 + R ^ 2) - (P ^ 2 - R ^ 2) ^ 2 - (T ^ 2) ^ 2) : T ≤ P + R := by
  have hT0 : 0 ≤ T := (abs_nonneg _).trans hΔ
  have hΔ2 : (P - R) ^ 2 ≤ T ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hΔ 2
  by_contra hlt
  push Not at hlt
  have hS2 : (P + R) ^ 2 < T ^ 2 := by nlinarith
  have hfac : 2 * T ^ 2 * (P ^ 2 + R ^ 2) - (P ^ 2 - R ^ 2) ^ 2 - (T ^ 2) ^ 2
      = ((P + R) ^ 2 - T ^ 2) * (T ^ 2 - (P - R) ^ 2) := by ring
  rw [hfac] at hG
  have h3 : T ^ 2 - (P - R) ^ 2 ≤ 0 := by
    by_contra h; push Not at h
    nlinarith
  nlinarith [mul_nonneg hP hR]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/arxiv-1909.09275.R1.H1.lean#L66-L123 (via LTS Wiki)
lemma core (m z b : ℂ) (α β : ℝ) (hz : ‖z‖ = 1) (hα : 0 ≤ α) (hβ : 0 ≤ β) (h1 : α + β ≤ 1)
    (hb : ‖m‖ ≤ ‖b‖) :
    (α + β) * ‖m * z - m‖ ≤
      ‖(m + (α:ℂ) * (m * (starRingEnd ℂ) z - m)) - b‖ + ‖b - (m + (β:ℂ) * (m * z - m))‖ := by
  have hl1 : ‖m * (starRingEnd ℂ) z - m‖ = ‖m * z - m‖ := by
    rw [show m * (starRingEnd ℂ) z - m = m * ((starRingEnd ℂ) (z - 1)) by simp [mul_sub],
      show m * z - m = m * (z - 1) by ring, norm_mul, norm_mul, Complex.norm_conj]
  have hxy : ‖(m + (α:ℂ) * (m * (starRingEnd ℂ) z - m)) - (m + (β:ℂ) * (m * z - m))‖ ≤
      (α + β) * ‖m * z - m‖ := by
    rw [show (m + (α:ℂ) * (m * (starRingEnd ℂ) z - m)) - (m + (β:ℂ) * (m * z - m)) =
      (α:ℂ) * (m * (starRingEnd ℂ) z - m) - (β:ℂ) * (m * z - m) by ring]
    calc _ ≤ ‖(α:ℂ) * (m * (starRingEnd ℂ) z - m)‖ + ‖(β:ℂ) * (m * z - m)‖ := norm_sub_le _ _
      _ = _ := by
        rw [norm_mul, norm_mul, hl1, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hα,
          Real.norm_of_nonneg hβ]; ring
  apply real_final _ _ _ (norm_nonneg _) (norm_nonneg _)
  · have := abs_norm_sub_norm_le ((m + (α:ℂ) * (m * (starRingEnd ℂ) z - m)) - b)
      ((m + (β:ℂ) * (m * z - m)) - b)
    rw [norm_sub_rev (m + (β:ℂ) * (m * z - m)) b] at this
    refine this.trans (le_trans (le_of_eq ?_) hxy)
    congr 1; ring
  · have hzc : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := Complex.sq_norm z
      rw [hz, Complex.normSq_apply] at this; nlinarith
    have hbm : m.re ^ 2 + m.im ^ 2 ≤ b.re ^ 2 + b.im ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) hb 2
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at h
      nlinarith
    have h := poly_core m.re m.im z.re z.im α β b.re b.im hzc hα hβ h1 hbm
    have eT : ((α + β) * ‖m * z - m‖) ^ 2 =
        (α + β) ^ 2 * ((m.re ^ 2 + m.im ^ 2) * ((z.re - 1) ^ 2 + z.im ^ 2)) := by
      rw [mul_pow, Complex.sq_norm (m * z - m), Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.sub_im]; ring
    have xr : (m + (α:ℂ) * (m * (starRingEnd ℂ) z - m) - b).re =
        m.re + α * ((m.re * z.re + m.im * z.im) - m.re) - b.re := by
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.sub_im]; ring
    have xi : (m + (α:ℂ) * (m * (starRingEnd ℂ) z - m) - b).im =
        m.im + α * ((m.im * z.re - m.re * z.im) - m.im) - b.im := by
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.sub_re]; ring
    have yr : (b - (m + (β:ℂ) * (m * z - m))).re =
        b.re - (m.re + β * ((m.re * z.re - m.im * z.im) - m.re)) := by
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_im]; ring
    have yi : (b - (m + (β:ℂ) * (m * z - m))).im =
        b.im - (m.im + β * ((m.im * z.re + m.re * z.im) - m.im)) := by
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_re]; ring
    have eP : ‖m + (α:ℂ) * (m * (starRingEnd ℂ) z - m) - b‖ ^ 2 =
        (m.re + α * ((m.re * z.re + m.im * z.im) - m.re) - b.re) ^ 2 +
        (m.im + α * ((m.im * z.re - m.re * z.im) - m.im) - b.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, xr, xi]; ring
    have eR : ‖b - (m + (β:ℂ) * (m * z - m))‖ ^ 2 =
        (b.re - (m.re + β * ((m.re * z.re - m.im * z.im) - m.re))) ^ 2 +
        (b.im - (m.im + β * ((m.im * z.re + m.re * z.im) - m.im))) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, yr, yi]; ring
    rw [eT, eP, eR]; exact h


namespace Aux

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/arxiv-1909.09275.R1.H1.lean#L128-L128 (via LTS Wiki)
noncomputable def V (n : ℕ) (k : ℤ) : ℂ := exp (((2 * Real.pi * k / n : ℝ) : ℂ) * I)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/arxiv-1909.09275.R1.H1.lean#L130-L131 (via LTS Wiki)
lemma V_add (n : ℕ) (a b : ℤ) : V n (a + b) = V n a * V n b := by
  unfold V; rw [← exp_add]; congr 1; push_cast; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/arxiv-1909.09275.R1.H1.lean#L133-L138 (via LTS Wiki)
lemma V_mul_n (n : ℕ) (hn : n ≠ 0) (q : ℤ) : V n (n * q) = 1 := by
  unfold V
  have : ((2 * Real.pi * ((n * q : ℤ) : ℝ) / n : ℝ) : ℂ) * I = q * (2 * Real.pi * I) := by
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    push_cast; field_simp
  rw [this]; exact Complex.exp_int_mul_two_pi_mul_I q

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/arxiv-1909.09275.R1.H1.lean#L140-L141 (via LTS Wiki)
lemma V_norm (n : ℕ) (k : ℤ) : ‖V n k‖ = 1 := by
  unfold V; exact Complex.norm_exp_ofReal_mul_I _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/arxiv-1909.09275.R1.H1.lean#L143-L144 (via LTS Wiki)
lemma V_re (n : ℕ) (k : ℤ) : (V n k).re = Real.cos (2 * Real.pi * k / n) := by
  unfold V; exact Complex.exp_ofReal_mul_I_re _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/arxiv-1909.09275.R1.H1.lean#L146-L147 (via LTS Wiki)
lemma V_im (n : ℕ) (k : ℤ) : (V n k).im = Real.sin (2 * Real.pi * k / n) := by
  unfold V; exact Complex.exp_ofReal_mul_I_im _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/arxiv-1909.09275.R1.H1.lean#L149-L160 (via LTS Wiki)
lemma V_mem (n : ℕ) (hn : n ≠ 0) (k : ℤ) : V n k ∈ poly n := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  set j := (k % (n : ℤ)).toNat with hj
  have hj0 : (0 : ℤ) ≤ k % n := Int.emod_nonneg _ (by omega)
  have hjn : j < n := by have := Int.emod_lt_of_pos k hn'; omega
  have hk : k = (j : ℤ) + n * (k / n) := by
    have := Int.emod_add_mul_ediv k n; omega
  have : V n k = vtx n j := by
    rw [hk, V_add, V_mul_n n hn, mul_one]
    unfold V vtx; congr 1; push_cast; ring
  rw [this]
  exact subset_convexHull ℝ _ ⟨⟨j, hjn⟩, rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/arxiv-1909.09275.R1.H1.lean#L291-L291 (via LTS Wiki)
noncomputable def M (n : ℕ) (k : ℤ) : ℂ := (V n k + V n (k + 1)) / 2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/arxiv-1909.09275.R1.H1.lean#L293-L293 (via LTS Wiki)
lemma V_zero (n : ℕ) : V n 0 = 1 := by unfold V; simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/arxiv-1909.09275.R1.H1.lean#L295-L296 (via LTS Wiki)
lemma M_eq (n : ℕ) (k : ℤ) : M n k = V n k * M n 0 := by
  unfold M; rw [V_add n k 1, V_zero, zero_add]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/arxiv-1909.09275.R1.H1.lean#L298-L299 (via LTS Wiki)
lemma M_succ (n : ℕ) (k : ℤ) : M n (k + 1) = M n k * V n 1 := by
  rw [M_eq, M_eq n k, V_add]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/arxiv-1909.09275.R1.H1.lean#L301-L302 (via LTS Wiki)
lemma M_sub (n : ℕ) (k : ℤ) : M n (k + 1) - M n k = V n k * (M n 1 - M n 0) := by
  rw [M_eq n (k+1), M_eq n k, M_eq n 1, V_add]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/arxiv-1909.09275.R1.H1.lean#L304-L305 (via LTS Wiki)
lemma M_periodic (n : ℕ) (hn : n ≠ 0) (k : ℤ) : M n (k + 2 * n) = M n k := by
  rw [M_eq, M_eq n k, V_add, show (2 * n : ℤ) = n * 2 by ring, V_mul_n n hn, mul_one]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/arxiv-1909.09275.R1.H1.lean#L307-L318 (via LTS Wiki)
lemma M0_eq (n : ℕ) : M n 0 = exp (((Real.pi / n : ℝ) : ℂ) * I) * (Real.cos (Real.pi / n) : ℂ) := by
  apply Complex.ext
  · simp only [M, Complex.div_re, Complex.add_re, V_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im]
    simp only [zero_add, Int.cast_zero, Int.cast_one, mul_zero, zero_div, Real.cos_zero]
    have : 2 * Real.pi * 1 / n = 2 * (Real.pi / n) := by ring
    rw [this, Real.cos_two_mul]; norm_num; ring
  · simp only [M, Complex.div_im, Complex.add_im, V_im, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im]
    simp only [zero_add, Int.cast_zero, Int.cast_one, mul_zero, zero_div, Real.sin_zero]
    have : 2 * Real.pi * 1 / n = 2 * (Real.pi / n) := by ring
    rw [this, Real.sin_two_mul]; norm_num; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/arxiv-1909.09275.R1.H1.lean#L320-L327 (via LTS Wiki)
lemma r_pos (n : ℕ) (hn : 3 ≤ n) : 0 < Real.cos (Real.pi / n) := by
  apply Real.cos_pos_of_mem_Ioo
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hπ := Real.pi_pos
  constructor
  · have : 0 < Real.pi / n := by positivity
    linarith
  · rw [div_lt_iff₀ (by linarith)]; nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/arxiv-1909.09275.R1.H1.lean#L329-L331 (via LTS Wiki)
lemma M_norm (n : ℕ) (hn : 3 ≤ n) (k : ℤ) : ‖M n k‖ = Real.cos (Real.pi / n) := by
  rw [M_eq, norm_mul, V_norm, M0_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_of_nonneg (r_pos n hn).le]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/arxiv-1909.09275.R1.H1.lean#L333-L338 (via LTS Wiki)
lemma M_mem (n : ℕ) (hn : n ≠ 0) (k : ℤ) : M n k ∈ poly n := by
  have := (convex_convexHull ℝ (Set.range fun j : Fin n => vtx n j)).add_smul_sub_mem
    (V_mem n hn k) (V_mem n hn (k + 1)) (t := 1/2) ⟨by norm_num, by norm_num⟩
  rw [show M n k = V n k + (1/2 : ℝ) • (V n (k + 1) - V n k) by
    unfold M; rw [Complex.real_smul]; push_cast; ring]
  exact this

lemma M_frontier (n : ℕ) (hn : 3 ≤ n) (k : ℤ) : M n k ∈ bdry n := by
  let j := (k % (n : ℤ)).toNat
  have hk : k = (j : ℤ) + n * (k / n) := by
    have := Int.emod_add_mul_ediv k n
    have hn' : (0 : ℤ) < n := by omega
    have := Int.emod_nonneg k hn'.ne'
    unfold j
    omega
  have hv : V n k = vtx n j := by
    rw [hk,V_add,V_mul_n n (by omega),mul_one]
    unfold V vtx
    congr 1
    push_cast
    ring
  have h1 : V n 1 = vtx n 1 := by
    unfold V vtx
    congr 1
    push_cast
    ring
  apply OMA.PolyGeo.segment_mem_bdry hn j
  rw [M,V_add,hv,h1,← OMA.PolyGeo.vtx_add]
  refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
  rw [Complex.real_smul,Complex.real_smul]
  push_cast
  ring

lemma frontier_norm (n : ℕ) (hn : 3 ≤ n) (b : ℂ) (hb : b ∈ bdry n) :
    Real.cos (Real.pi / n) ≤ ‖b‖ := by
  obtain ⟨i,_,hi⟩ := (OMA.PolyGeo.bdry_iff hn).mp hb
  have hm : b ∈ poly n := (OMA.PolyGeo.poly_closed n).closure_eq ▸ hb.1
  have he := (OMA.PolyGeo.height_eq_zero_iff hn i hm).mpr hi
  rw [OMA.PolyGeo.height, sub_eq_zero] at he
  have hr := Complex.re_le_norm ((starRingEnd ℂ) (OMA.PolyGeo.normal n i) * b)
  rw [← he, norm_mul, Complex.norm_conj, OMA.PolyGeo.norm_normal, one_mul] at hr
  exact hr

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/arxiv-1909.09275.R1.H1.lean#L375-L375 (via LTS Wiki)
noncomputable def ℓ (n : ℕ) : ℝ := ‖M n 1 - M n 0‖

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/arxiv-1909.09275.R1.H1.lean#L377-L392 (via LTS Wiki)
lemma ℓ_pos (n : ℕ) (hn : 3 ≤ n) : 0 < ℓ n := by
  unfold ℓ
  rw [show M n 1 - M n 0 = M n 0 * (V n 1 - 1) by
    rw [show (1 : ℤ) = 0 + 1 by norm_num, M_succ]; ring, norm_mul, M_norm n hn]
  apply mul_pos (r_pos n hn)
  rw [norm_pos_iff, sub_ne_zero]
  intro h
  have := congrArg Complex.re h
  rw [V_re, Complex.one_re] at this
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hπ := Real.pi_pos
  have : Real.cos (2 * Real.pi * ((1 : ℤ) : ℝ) / n) < Real.cos 0 := by
    apply Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
    · rw [div_le_iff₀ (by linarith)]; push_cast; nlinarith
    · push_cast; positivity
  rw [Real.cos_zero] at this; linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/arxiv-1909.09275.R1.H1.lean#L394-L395 (via LTS Wiki)
lemma M_dist (n : ℕ) (k : ℤ) : ‖M n (k + 1) - M n k‖ = ℓ n := by
  rw [M_sub, norm_mul, V_norm, one_mul]; rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/arxiv-1909.09275.R1.H1.lean#L397-L398 (via LTS Wiki)
noncomputable def pos (n : ℕ) (t : ℝ) : ℂ :=
  M n ⌊t / ℓ n⌋ + ((Int.fract (t / ℓ n) : ℝ) : ℂ) * (M n (⌊t / ℓ n⌋ + 1) - M n ⌊t / ℓ n⌋)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/arxiv-1909.09275.R1.H1.lean#L400-L404 (via LTS Wiki)
lemma pos_mem (n : ℕ) (hn : n ≠ 0) (t : ℝ) : pos n t ∈ poly n := by
  have := (convex_convexHull ℝ (Set.range fun j : Fin n => vtx n j)).add_smul_sub_mem
    (M_mem n hn ⌊t / ℓ n⌋) (M_mem n hn (⌊t / ℓ n⌋ + 1)) (t := Int.fract (t / ℓ n))
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  rw [Complex.real_smul] at this; exact this

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/arxiv-1909.09275.R1.H1.lean#L406-L407 (via LTS Wiki)
noncomputable def γ (n : ℕ) (hn : n ≠ 0) (t : ℝ) : Pt n :=
  (⟨pos n t, pos_mem n hn t⟩, decide (⌊t / ℓ n⌋ % 2 = 0))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/arxiv-1909.09275.R1.H1.lean#L409-L414 (via LTS Wiki)
lemma D_symm (n : ℕ) (x y : Pt n) : D n x y = D n y x := by
  unfold D
  by_cases h : x.2 = y.2
  · rw [if_pos h, if_pos h.symm, norm_sub_rev]
  · rw [if_neg h, if_neg (Ne.symm h)]
    congr 1; ext b; rw [add_comm, norm_sub_rev, norm_sub_rev (b : ℂ)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/arxiv-1909.09275.R1.H1.lean#L416-L491 (via LTS Wiki)
lemma key (n : ℕ) (hn : 3 ≤ n) (s t : ℝ) (hst : s ≤ t) (h : t - s ≤ ℓ n) :
    D n (γ n (by omega) s) (γ n (by omega) t) = t - s := by
  have hℓ := ℓ_pos n hn
  set u := s / ℓ n with hu
  set v := t / ℓ n with hv
  have huv : u ≤ v := div_le_div_of_nonneg_right hst hℓ.le
  have hvu : v ≤ u + 1 := by
    rw [hu, hv, div_add_one hℓ.ne', div_le_div_iff_of_pos_right hℓ]; linarith
  have htsv : t - s = (v - u) * ℓ n := by rw [hu, hv]; field_simp
  set k := ⌊u⌋ with hk
  set k' := ⌊v⌋ with hk'
  have hkk : k ≤ k' := Int.floor_mono huv
  have hk'k : k' < k + 2 := by
    rw [hk', Int.floor_lt]; have := Int.lt_floor_add_one u; push_cast; linarith
  have hfu : Int.fract u = u - k := rfl
  have hfv : Int.fract v = v - k' := rfl
  have hfu0 := Int.fract_nonneg u
  have hfu1 := Int.fract_lt_one u
  have hfv0 := Int.fract_nonneg v
  have hfv1 := Int.fract_lt_one v
  rcases (show k' = k ∨ k' = k + 1 by omega) with he | he
  · -- same segment
    unfold D
    have hsheet : (γ n (by omega) s).2 = (γ n (by omega) t).2 := by
      simp only [γ]; rw [← hu, ← hv, ← hk, ← hk', he]
    rw [if_pos hsheet]
    show ‖pos n s - pos n t‖ = t - s
    unfold pos
    rw [← hu, ← hv, ← hk, ← hk', he]
    rw [show M n k + ((Int.fract u : ℝ) : ℂ) * (M n (k + 1) - M n k) -
        (M n k + ((Int.fract v : ℝ) : ℂ) * (M n (k + 1) - M n k)) =
        ((Int.fract u - Int.fract v : ℝ) : ℂ) * (M n (k + 1) - M n k) by push_cast; ring]
    rw [norm_mul, M_dist, Complex.norm_real, Real.norm_eq_abs, htsv, hfu, hfv, he]
    rw [abs_of_nonpos (by linarith)]; ring
  · unfold D
    have hsheet : ¬ (γ n (by omega) s).2 = (γ n (by omega) t).2 := by
      simp only [γ]; rw [← hu, ← hv, ← hk, ← hk', he]
      simp only [decide_eq_decide]; omega
    rw [if_neg hsheet]
    set m := M n (k + 1)
    set z := V n 1
    have hz : ‖z‖ = 1 := V_norm n 1
    have hmc : m * (starRingEnd ℂ) z = M n k := by
      simp only [m, z]; rw [M_succ, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, V_norm]
      simp
    have hmz : m * z = M n (k + 1 + 1) := (M_succ n (k + 1)).symm
    set α := 1 - Int.fract u
    set β := Int.fract v
    have hx : pos n s = m + (α : ℂ) * (m * (starRingEnd ℂ) z - m) := by
      unfold pos; rw [← hu, ← hk, hmc]; simp only [α, m]; push_cast; ring
    have hy : pos n t = m + (β : ℂ) * (m * z - m) := by
      unfold pos; rw [← hv, ← hk', hmz, he]
    have hmzℓ : ‖m * z - m‖ = ℓ n := by rw [hmz]; exact M_dist n (k + 1)
    have hk'R : (k' : ℝ) = k + 1 := by rw [he]; push_cast; ring
    have hαβ : α + β = v - u := by
      show 1 - Int.fract u + β = v - u
      linarith [hfu, hfv]
    have hα : 0 ≤ α := by simp only [α]; linarith
    have hβ : 0 ≤ β := hfv0
    have hmb : m ∈ bdry n := M_frontier n hn (k + 1)
    show (⨅ b : bdry n, ‖pos n s - (b : ℂ)‖ + ‖(b : ℂ) - pos n t‖) = t - s
    rw [hx, hy]
    apply le_antisymm
    · refine (ciInf_le ⟨0, by rintro _ ⟨b, rfl⟩; positivity⟩ ⟨m, hmb⟩).trans (le_of_eq ?_)
      simp only
      rw [show m + (α : ℂ) * (m * (starRingEnd ℂ) z - m) - m = (α : ℂ) * (M n k - m) by rw [hmc]; ring,
        show m - (m + (β : ℂ) * (m * z - m)) = -((β : ℂ) * (m * z - m)) by ring, norm_neg,
        norm_mul, norm_mul, hmzℓ, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hα,
        Real.norm_of_nonneg hβ, norm_sub_rev, M_dist, htsv, ← hαβ]; ring
    · have : Nonempty (bdry n) := ⟨⟨m, hmb⟩⟩
      apply le_ciInf
      intro b
      have := core m z b α β hz hα hβ (by rw [hαβ]; linarith)
        (by rw [M_norm n hn]; exact frontier_norm n hn b b.2)
      rw [hmzℓ, hαβ, ← htsv] at this
      exact this

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/arxiv-1909.09275.R1.H1.lean#L493-L524 (via LTS Wiki)
theorem main_H1 : ∀ n : ℕ, 3 ≤ n → ∃ (γ : ℝ → Pt n) (L : ℝ), IsKGeod n (2 * n) γ L := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hℓ := ℓ_pos n hn
  refine ⟨γ n hn0, 2 * n * ℓ n, ?_, ?_, ?_⟩
  · have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    positivity
  · intro t
    have hfl : ⌊(t + 2 * n * ℓ n) / ℓ n⌋ = ⌊t / ℓ n⌋ + 2 * n := by
      rw [show (t + 2 * n * ℓ n) / ℓ n = t / ℓ n + ((2 * n : ℤ) : ℝ) by
        field_simp; push_cast; ring, Int.floor_add_intCast]
    have hfr : Int.fract ((t + 2 * n * ℓ n) / ℓ n) = Int.fract (t / ℓ n) := by
      rw [show (t + 2 * n * ℓ n) / ℓ n = t / ℓ n + ((2 * n : ℤ) : ℝ) by
        field_simp; push_cast; ring, Int.fract_add_intCast]
    unfold D
    have hsheet : (γ n hn0 (t + 2 * n * ℓ n)).2 = (γ n hn0 t).2 := by
      simp only [γ]; rw [hfl]; simp only [decide_eq_decide]; omega
    rw [if_pos hsheet]
    show ‖pos n (t + 2 * n * ℓ n) - pos n t‖ = 0
    unfold pos
    rw [hfl, hfr, M_periodic n hn0, show ⌊t / ℓ n⌋ + 2 * n + 1 = ⌊t / ℓ n⌋ + 1 + 2 * n by ring,
      M_periodic n hn0, sub_self, norm_zero]
  · intro s t hst
    have hw : 2 * n * ℓ n / ((2 * n : ℕ) : ℝ) = ℓ n := by
      have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      push_cast; field_simp
    rw [hw] at hst
    rcases le_total s t with h | h
    · rw [abs_of_nonpos (by linarith)] at hst ⊢
      rw [key n hn s t h (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith)] at hst ⊢
      rw [D_symm, key n hn t s h hst]

end Aux

end OMA.H1Aux1909

end

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_09275.main := by
  intro p hp hne
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ho : Odd p := hp.odd_of_ne_two hne
  refine ⟨⟨by omega, OMA.H1Aux1909.Aux.main_H1 p hp3⟩, ?_⟩
  rintro k ⟨hk, γ, L, h⟩
  obtain ⟨C⟩ := PrimePolygon.exists_cycle h hk
  obtain ⟨B⟩ := C.billiard hp3 hk h
  obtain ⟨T⟩ := PrimePolygon.Cycle.Billiard.transport C B hp ho hk h
  obtain ⟨F,hF⟩ := T.record hp3 hk h.1
  exact PrimePolygon.lower_bound hp ho hk h.1 T.norm (T.aug hp3) hF
