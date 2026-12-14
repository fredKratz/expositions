import OMAStatements.S_mo_376516
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Data.Nat.Prime.Basic

/-!
# The critical exponent function (MathOverflow 376516), Q2

Source: Alessandro Della Corte, [MathOverflow question 376516](https://mathoverflow.net/questions/376516/the-critical-exponent-function).
See also Corona and Della Corte, [*The critical exponent functions*](https://doi.org/10.5802/crmath.286),
Definition 43 and §6.
-/

namespace OMA.S_mo_376516

private def Ratios (b : ℕ) (x : ℝ) : Set ℝ :=
  {r | ∃ start len p : ℕ, HasPeriod (digit b x) start len p ∧
    r = (p : ℝ) / (len : ℝ)}

private theorem one_mem_ratios (b : ℕ) (x : ℝ) : 1 ∈ Ratios b x := by
  refine ⟨0, 1, 1, ⟨by decide, le_rfl, ?_⟩, by simp⟩
  intro i hi
  omega

private theorem ratios_bddBelow (b : ℕ) (x : ℝ) : BddBelow (Ratios b x) := by
  refine ⟨0, ?_⟩
  rintro r ⟨s, l, p, _, rfl⟩
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem kappaBase_le_ratio {b start len p : ℕ} {x : ℝ}
    (hp : HasPeriod (digit b x) start len p) :
    kappaBase b x ≤ (p : ℝ) / (len : ℝ) :=
  csInf_le (ratios_bddBelow b x) ⟨start, len, p, hp, rfl⟩

theorem le_kappaBase_of_ratios {b : ℕ} {x t : ℝ}
    (h : ∀ start len p : ℕ, HasPeriod (digit b x) start len p →
      t ≤ (p : ℝ) / (len : ℝ)) : t ≤ kappaBase b x := by
  apply le_csInf (s := Ratios b x) ⟨1, one_mem_ratios b x⟩
  rintro r ⟨s, l, p, hp, rfl⟩
  exact h s l p hp

theorem kappaBase_le_of_approximations {b : ℕ} {x t : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ s l p : ℕ, HasPeriod (digit b x) s l p ∧
      (p : ℝ) / (l : ℝ) < t + ε) : kappaBase b x ≤ t := by
  by_contra! hlt
  obtain ⟨s,l,p,hp,hbound⟩ := h _ (sub_pos.mpr hlt)
  rw [add_sub_cancel] at hbound
  exact (not_lt_of_ge (kappaBase_le_ratio hp)) hbound

theorem kappaBase_le_one (b : ℕ) (x : ℝ) : kappaBase b x ≤ 1 :=
  csInf_le (ratios_bddBelow b x) (one_mem_ratios b x)

theorem kappaBase_le_kappa (b : ℕ) (x : ℝ) : kappaBase (b + 2) x ≤ kappa x :=
  le_ciSup (f := fun k : ℕ => kappaBase (k + 2) x)
    ⟨1, by rintro _ ⟨k,rfl⟩; exact kappaBase_le_one _ _⟩ b

/-- Eleven consecutive equal digits give a period-one factor of length eleven. -/
theorem period_of_eleven_zeros {b s : ℕ} {x : ℝ}
    (hz : ∀ i : ℕ, i < 11 → digit b x (s + i) = 0) :
    HasPeriod (digit b x) s 11 1 := by
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  rw [hz i (by omega), Nat.add_assoc, hz (i + 1) hi]

/-- Locating a shifted real strictly inside the interval immediately after
an integer forces the next L digits to be zero, in the attachment's floor convention. -/
theorem zeros_of_shift_window {b s L : ℕ} (hb : 2 ≤ b) {x : ℝ} {q : ℤ}
    (hlo : (q : ℝ) ≤ x * (b : ℝ) ^ s)
    (hhi : x * (b : ℝ) ^ s < (q : ℝ) + 1 / (b : ℝ) ^ L) :
    ∀ i : ℕ, i < L → digit b x (s + i) = 0 := by
  intro i hi
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hb0 : (0 : ℝ) < b := lt_of_lt_of_le zero_lt_one hb1
  have hpos := pow_pos hb0 (i + 1)
  have hquot : (b : ℝ) ^ (i + 1) / (b : ℝ) ^ L ≤ 1 :=
    (div_le_one (pow_pos hb0 L)).2 (pow_le_pow_right₀ hb1 (by omega))
  have hfloor : ⌊x * (b : ℝ) ^ (s + i + 1)⌋ = q * (b : ℤ) ^ (i + 1) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    have hprod : x * (b : ℝ) ^ (s + i + 1) =
        (x * (b : ℝ) ^ s) * (b : ℝ) ^ (i + 1) := by
      rw [show s + i + 1 = s + (i + 1) by omega, pow_add _ s (i + 1), mul_assoc]
    rw [hprod]
    constructor
    · exact mul_le_mul_of_nonneg_right hlo hpos.le
    · calc
        _ < ((q : ℝ) + 1 / (b : ℝ) ^ L) * (b : ℝ) ^ (i + 1) :=
          mul_lt_mul_of_pos_right hhi hpos
        _ = (q : ℝ) * (b : ℝ) ^ (i + 1) + (b : ℝ) ^ (i + 1) / (b : ℝ) ^ L := by
          rw [add_mul, div_mul_eq_mul_div, one_mul]
        _ ≤ _ := add_le_add_right hquot _
  rw [digit, hfloor, pow_succ, ← mul_assoc, Int.mul_emod_left]

/-- Sufficient digit conditions for the exact equality in MO 376516.
The three hypotheses separate the lower bound in base 11, the upper bound
in its powers, and the upper bound in all remaining bases. -/
theorem fixed_of_digit_conditions (x : ℝ) (hx : (1 : ℝ) / 11 ≤ x)
    (hlower : ∀ s l p : ℕ, HasPeriod (digit 11 x) s l p →
      x ≤ (p : ℝ) / (l : ℝ))
    (hpowers : ∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε →
      ∃ s l p : ℕ, HasPeriod (digit (11 ^ k) x) s l p ∧
        (p : ℝ) / (l : ℝ) < x + ε)
    (hothers : ∀ b : ℕ, 2 ≤ b → (¬ ∃ k : ℕ, 0 < k ∧ b = 11 ^ k) →
      ∃ s : ℕ, ∀ i : ℕ, i < 11 → digit b x (s + i) = 0) :
    kappa x = x := by
  apply le_antisymm
  · apply ciSup_le
    intro j
    by_cases h : ∃ k : ℕ, 0 < k ∧ j + 2 = 11 ^ k
    · obtain ⟨k,hk,heq⟩ := h
      rw [heq]
      exact kappaBase_le_of_approximations (hpowers k hk)
    · obtain ⟨s,hzeros⟩ := hothers (j + 2) (by omega) h
      apply (kappaBase_le_ratio (period_of_eleven_zeros hzeros)).trans
      simpa using hx
  · exact (le_kappaBase_of_ratios hlower).trans (kappaBase_le_kappa 9 x)

theorem periodic_of_nonzero_fixed
    (h : ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ kappa x = x) : HasNonzeroPeriodicPoint := by
  obtain ⟨x, hx, hx1, hfix⟩ := h
  exact ⟨x, hx, hx1, 1, by decide, by simpa using hfix⟩

end OMA.S_mo_376516

/-! Combinatorial lemmas used to isolate the blocks of the fixed-point
construction. The period predicate is written exactly as in the question,
using core Lean so that these lemmas can also be checked independently. -/
namespace MO376516.Markers

abbrev HasPeriod {A : Type u} (w : Nat → A) (s l p : Nat) :=
  OMA.S_mo_376516.HasPeriod w s l p

/-- A marked letter anywhere in three periods occurs in an arithmetic triple. -/
theorem three_copies {A : Type u} {w : Nat → A} {a : A} {s len p i : Nat}
    (hp : HasPeriod w s len p) (hl : 3*p ≤ len) (hi : i < len)
    (ha : w (s+i) = a) :
    ∃ j, j+2*p < len ∧ w (s+j) = a ∧ w (s+j+p) = a ∧ w (s+j+2*p) = a := by
  obtain ⟨j, hj, hc⟩ : ∃ j, j+2*p < len ∧ (i = j ∨ i = j+p ∨ i = j+2*p) := by
    by_cases h₁ : 2*p ≤ i
    · exact ⟨i-2*p, by omega, Or.inr (Or.inr (by omega))⟩
    by_cases h₂ : p ≤ i
    · exact ⟨i-p, by omega, Or.inr (Or.inl (by omega))⟩
    · exact ⟨i, by omega, Or.inl rfl⟩
  have h₁ := hp.2.2 j (by omega)
  have h₂ : w (s+j+p) = w (s+j+2*p) := by
    have h := hp.2.2 (j+p) (by omega)
    simpa only [show s+(j+p) = s+j+p by omega,
      show s+j+p+p = s+j+2*p by omega] using h
  rcases hc with hc | hc | hc <;> subst i
  · exact ⟨j,hj,ha,h₁.symm.trans ha,h₂.symm.trans (h₁.symm.trans ha)⟩
  · rw [show s+(j+p) = s+j+p by omega] at ha
    exact ⟨j,hj,h₁.trans ha,ha,h₂.symm.trans ha⟩
  · rw [show s+(j+2*p) = s+j+2*p by omega] at ha
    exact ⟨j,hj,h₁.trans (h₂.trans ha),h₂.trans ha,ha⟩

/-- In the construction, any later separator index is greater than twice
any earlier one. A factor of length at least three periods avoids them all. -/
theorem avoids_separator {A : Type u} {w : Nat → A} {separator : A}
    (spaced : ∀ u v, w u = separator → w v = separator → u < v → 2*u < v)
    {s len p : Nat} (hp : HasPeriod w s len p) (hl : 3*p ≤ len) :
    ∀ i, i < len → w (s+i) ≠ separator := by
  intro i hi ha
  obtain ⟨j,_,_,hm,hr⟩ := three_copies hp hl hi ha
  have hpos := hp.1
  have := spaced (s+j+p) (s+j+2*p) hm hr (by omega)
  omega

/-- If every marked position in the periodic template is divisible by P,
then the period of any factor of at least three periods which hits the mark
is divisible by P. Indices here are relative to the beginning of the template. -/
theorem template_dvd {A : Type u} {w : Nat → A} {marker : A} {P s len p i : Nat}
    (aligned : ∀ n, w n = marker → P ∣ n)
    (hp : HasPeriod w s len p) (hl : 3*p ≤ len)
    (hi : i < len) (ha : w (s+i) = marker) : P ∣ p := by
  obtain ⟨j,_,hj,hk,_⟩ := three_copies hp hl hi ha
  have h := Nat.dvd_sub (aligned _ hk) (aligned _ hj)
  simpa only [show (s+j+p)-(s+j) = p by omega] using h

/-- At a positive index n this is the parity of the 2-adic valuation of n.
Index zero is immaterial and receives the value false. -/
def ruler : Nat → Bool
  | 0 => false
  | n+1 => if (n+1) % 2 = 1 then false else !(ruler ((n+1)/2))
termination_by n => n
decreasing_by omega

theorem ruler_odd (k : Nat) (hk : k%2 = 1) : ruler k = false := by
  cases k with
  | zero => contradiction
  | succ k => rw [ruler, if_pos hk]

theorem ruler_double (k : Nat) (hk : 0 < k) : ruler (2*k) = !(ruler k) := by
  obtain ⟨n,hn⟩ : ∃ n, 2*k = n+1 := ⟨2*k-1, by omega⟩
  rw [hn, ruler, if_neg (by omega : (n+1)%2 ≠ 1), show (n+1)/2 = k by omega]

/-- Every interval of 4p possible comparison positions has a mismatch at
distance p. The induction removes a factor of two from the proposed period. -/
theorem ruler_mismatch (p : Nat) (hp : 0 < p) (s : Nat) :
    ∃ i, 0 < i ∧ s ≤ i ∧ i < s+4*p ∧ ruler i ≠ ruler (i+p) := by
  induction p using Nat.strongRecOn generalizing s with
  | ind p ih =>
    by_cases odd : p%2 = 1
    · let k := 2*((s+1)/4)+1
      have he := ruler_double k (by dsimp [k]; omega)
      rw [ruler_odd k (by dsimp [k]; omega)] at he
      have ho := ruler_odd (2*k+p) (by omega)
      refine ⟨2*k, by dsimp [k]; omega, by dsimp [k]; omega, by dsimp [k]; omega, ?_⟩
      simp [he, ho]
    · let q := p/2
      have hq : 0 < q := by dsimp [q]; omega
      have he : p = 2*q := by dsimp [q]; omega
      obtain ⟨u, hu, hlo, hhi, hdiff⟩ := ih q (by omega) hq ((s+1)/2)
      refine ⟨2*u, by omega, by omega, by omega, ?_⟩
      rw [ruler_double u hu, show 2*u+p = 2*(u+q) by omega, ruler_double (u+q) (by omega)]
      intro h
      apply hdiff
      cases h₁ : ruler u <;> cases h₂ : ruler (u+q) <;> simp_all

/-- No factor of the background word has exponent at least five. -/
theorem ruler_no_five {s len p : Nat} (hl : 5*p ≤ len) : ¬ HasPeriod ruler s len p := by
  intro hp
  obtain ⟨i, _, hlo, hhi, hdiff⟩ := ruler_mismatch p hp.1 s
  have h := hp.2.2 (i-s) (by omega)
  apply hdiff
  simpa only [show s+(i-s) = i by omega] using h

end MO376516.Markers

/-! Regrouping a periodic factor into blocks of k symbols.
    Words and positions are indexed from zero. -/
namespace MO376516.Grouping

abbrev HasPeriod {A : Type u} (w : Nat → A) (s l p : Nat) :=
  OMA.S_mo_376516.HasPeriod w s l p

def grouped {A : Type u} (k : Nat) (w : Nat → A) (block : Nat) (j : Fin k) : A :=
  w (block * k + j.val)

/-- Every whole aligned block inside a factor inherits its period, divided by k. -/
theorem period_of_alignment {A : Type u} {w : Nat → A}
    {s L k p d a q : Nat} (hp : 0 < p) (hpq : p ≤ q)
    (h : HasPeriod w s L (p*k))
    (halign : s+d = a*k) (hfit : d+q*k ≤ L) :
    HasPeriod (grouped k w) a q p := by
  refine ⟨hp, hpq, ?_⟩
  intro i hi
  funext j
  have hmul := Nat.mul_le_mul_right k (show i + p + 1 ≤ q by omega)
  simp only [Nat.add_mul, Nat.one_mul] at hmul
  have hpos : d + i*k + j.val + p*k < L := by have := j.isLt; omega
  have hr := h.2.2 (d+i*k+j.val) hpos
  change w ((a+i)*k+j.val) = w ((a+i+p)*k+j.val)
  simp only [Nat.add_mul]
  rw [← halign]
  simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hr

/-- If a period-p*k factor is long enough, it contains an aligned factor in
    the k-grouped word. Its raw length q*k exceeds L-2*k unless truncated
    subtraction makes this zero. The strict form L < q*k + 2*k avoids
    rounding ambiguities. -/
theorem exists_grouped_period {A : Type u} {w : Nat → A}
    {s L k p : Nat} (hk : 0 < k) (h : HasPeriod w s L (p*k))
    (hroom : p*k + 2*k ≤ L) :
    ∃ a q d : Nat, s+d = a*k ∧ d ≤ k ∧ d+q*k ≤ L ∧
      L < q*k+2*k ∧ (L-2*k)/k ≤ q ∧ HasPeriod (grouped k w) a q p := by
  let d := k-s%k
  let a := s/k+1
  let q := (L-d)/k
  have hs := Nat.mod_add_div s k
  rw [Nat.mul_comm k (s/k)] at hs
  have hsm := Nat.mod_lt s hk
  have hd : d ≤ k := by dsimp [d]; omega
  have hdL : d ≤ L := by omega
  have halign : s+d = a*k := by
    dsimp [a, d]
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hR := Nat.mod_add_div (L-d) k
  rw [Nat.mul_comm k ((L-d)/k)] at hR
  change (L-d)%k+q*k = L-d at hR
  have hRlt := Nat.mod_lt (L-d) hk
  have hfit : d+q*k ≤ L := by omega
  have hcover : L < q*k+2*k := by omega
  have hp : 0 < p := by
    cases p with
    | zero => have hpos := h.1; simp at hpos
    | succ p => exact Nat.zero_lt_succ p
  have hpq : p ≤ q := (Nat.le_div_iff_mul_le hk).2 (by omega)
  have hkeep : (L-2*k)/k ≤ q := by
    apply Nat.div_le_div_right
    omega
  exact ⟨a, q, d, halign, hd, hfit, hcover, hkeep,
    period_of_alignment hp hpq h halign hfit⟩

end MO376516.Grouping

/-! Exact compatibility of the floor-based digits with base-power grouping. -/
namespace MO376516.Radix

open OMA.S_mo_376516 (digit)

noncomputable def scaled (b : ℕ) (x : ℝ) (i : ℕ) : ℤ :=
  ⌊x * (b : ℝ)^i⌋

/-- Horner evaluation of length k beginning at digit s (positions start at zero). -/
def encode (b : ℕ) (w : ℕ → ℤ) (s : ℕ) : ℕ → ℤ
  | 0 => 0
  | k+1 => encode b w s k * (b : ℤ) + w (s+k)

theorem scaled_div {b : ℕ} (hb : 0 < b) (x : ℝ) (i : ℕ) :
    scaled b x (i+1) / (b : ℤ) = scaled b x i := by
  have hreal : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  unfold scaled
  rw [← Int.floor_div_natCast, pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hreal]

theorem digit_as_difference {b : ℕ} (hb : 0 < b) (x : ℝ) (i : ℕ) :
    digit b x i = scaled b x (i+1) - scaled b x i * (b : ℤ) := by
  change scaled b x (i+1) % (b : ℤ) = _
  have hr := Int.emod_add_ediv_mul (scaled b x (i+1)) (b : ℤ)
  rw [scaled_div hb] at hr
  omega

theorem encode_difference {b : ℕ} (hb : 0 < b) (x : ℝ) (s k : ℕ) :
    encode b (digit b x) s k = scaled b x (s+k) - scaled b x s * (b : ℤ)^k := by
  induction k with
  | zero => simp [encode]
  | succ k ih =>
    rw [encode, ih, digit_as_difference hb, sub_mul, pow_succ, mul_assoc]
    simp only [Nat.add_assoc]
    omega

theorem scaled_pow_base (b k : ℕ) (x : ℝ) (i : ℕ) :
    scaled (b^k) x i = scaled b x (k*i) := by
  simp only [scaled, Nat.cast_pow, pow_mul]

/-- The digit in base b^k is exactly the integer encoded by these k base-b digits. -/
theorem digit_pow_base {b : ℕ} (hb : 0 < b) (k : ℕ) (x : ℝ) (i : ℕ) :
    digit (b^k) x i = encode b (digit b x) (i*k) k := by
  rw [digit_as_difference (pow_pos hb k), encode_difference hb,
    scaled_pow_base, scaled_pow_base]
  simp only [Nat.cast_pow, Nat.mul_succ, Nat.mul_comm k i]

theorem encode_ext (b : ℕ) (w : ℕ → ℤ) (s t k : ℕ)
    (h : ∀ j < k, w (s+j) = w (t+j)) :
    encode b w s k = encode b w t k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [encode]
    rw [ih (fun j hj => h j (by omega)), h k (by omega)]

/-- Equality of two aligned k-tuples implies equality of the two actual floor-digits. -/
theorem equal_digit_of_equal_group {b : ℕ} (hb : 0 < b) (k : ℕ) (x : ℝ) (s t : ℕ)
    (h : ∀ j < k, digit b x (s*k+j) = digit b x (t*k+j)) :
    digit (b^k) x s = digit (b^k) x t := by
  rw [digit_pow_base hb, digit_pow_base hb]
  exact encode_ext b (digit b x) (s*k) (t*k) k h

private theorem last_digit_mod (b : ℕ) (x : ℝ) (s : ℕ) (v : ℤ) :
    (v*(b : ℤ)+digit b x s)%(b : ℤ) = digit b x s := by
  rw [add_comm, Int.add_mul_emod_self_right]
  exact Int.emod_emod _ _

/-- A finite encoding recovers each of the original floor-digits. -/
theorem equal_group_of_equal_encoding {b : ℕ} (hb : 0 < b) (x : ℝ) (s t k : ℕ)
    (h : encode b (digit b x) s k = encode b (digit b x) t k) :
    ∀ j < k, digit b x (s+j) = digit b x (t+j) := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    simp only [encode] at h
    have hl := congrArg (fun z : ℤ => z % (b : ℤ)) h
    simp only [last_digit_mod] at hl
    have hprev : encode b (digit b x) s k = encode b (digit b x) t k := by
      apply Int.eq_of_mul_eq_mul_right (a := (b : ℤ)) (by omega)
      rw [hl] at h
      omega
    intro j hj
    by_cases hjk : j = k
    · simpa only [hjk] using hl
    · exact ih hprev j (by omega)

/-- Equality of power-base digits is equivalent to equality of all component digits. -/
theorem digit_pow_eq_iff {b : ℕ} (hb : 0 < b) (k : ℕ) (x : ℝ) (s t : ℕ) :
    digit (b^k) x s = digit (b^k) x t ↔
      ∀ j < k, digit b x (s*k+j) = digit b x (t*k+j) := by
  constructor
  · intro h
    rw [digit_pow_base hb, digit_pow_base hb] at h
    exact equal_group_of_equal_encoding hb x (s*k) (t*k) k h
  · exact equal_digit_of_equal_group hb k x s t

end MO376516.Radix

namespace MO376516.Radix
open OMA.S_mo_376516 (digit)

/-- Align a factor of the actual base-b digit word and transfer its period
    to the actual base-(b^k) digit word, losing fewer than 2k raw places. -/
theorem exists_power_base_period {b k s L p : ℕ} {x : ℝ}
    (hb : 0 < b) (hk : 0 < k)
    (h : MO376516.Grouping.HasPeriod (digit b x) s L (p*k))
    (hroom : p*k+2*k ≤ L) :
    ∃ a q d : ℕ, s+d = a*k ∧ d ≤ k ∧ d+q*k ≤ L ∧
      L < q*k+2*k ∧ (L-2*k)/k ≤ q ∧
      MO376516.Grouping.HasPeriod (digit (b^k) x) a q p := by
  obtain ⟨a, q, d, ha, hd, hL, hc, hq, hperiod⟩ :=
    MO376516.Grouping.exists_grouped_period hk h hroom
  refine ⟨a, q, d, ha, hd, hL, hc, hq, hperiod.1, hperiod.2.1, ?_⟩
  intro i hi
  apply equal_digit_of_equal_group hb k x (a+i) (a+i+p)
  intro j hj
  exact congrFun (hperiod.2.2 i hi) ⟨j, hj⟩

/-- In the other direction no trimming is needed: every repeated factor of
    grouped digits gives an equal-exponent repeated factor of raw digits. -/
theorem unpack_power_base_period {b k a q p : ℕ} {x : ℝ}
    (hb : 0 < b) (hk : 0 < k)
    (h : MO376516.Grouping.HasPeriod (digit (b^k) x) a q p) :
    MO376516.Grouping.HasPeriod (digit b x) (a*k) (q*k) (p*k) := by
  refine ⟨Nat.mul_pos h.1 hk, Nat.mul_le_mul_right k h.2.1, ?_⟩
  intro i hi
  have hmul : (i/k+p)*k ≤ i+p*k := by
    rw [Nat.add_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self i k) _
  have hidx : i/k+p<q := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt hmul hi)
  have heq := (digit_pow_eq_iff hb k x (a+i/k) (a+i/k+p)).mp (h.2.2 (i/k) hidx)
    (i%k) (Nat.mod_lt i hk)
  have hsplit := Nat.mod_add_div i k
  rw [Nat.mul_comm k (i/k)] at hsplit
  simp only [Nat.add_mul] at heq
  have h₁ : a*k+i/k*k+i%k = a*k+i := by omega
  have h₂ : a*k+i/k*k+p*k+i%k = a*k+i+p*k := by omega
  simpa only [h₁, h₂] using heq

end MO376516.Radix

/-! Two finite parts of the cross-base argument. In the second theorem a full
turn has D*V units and neighbouring grid points have spacing V. This integer
form applies at any fixed rational precision; the irrational rotation used
to choose the scale of the switch positions is a separate step. -/
namespace MO376516.Grid

/-- The first j switches, when adjacent switch positions are k digits apart
and A = B^k, change the scaled numerator by 1 + A + ... + A^(j-1). -/
def switchSum (A : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => 1 + A * switchSum A j

/-- Thus their total residue is exactly j mod D when A = D+1. -/
theorem switchSum_residue (D j : Nat) :
    ∃ z : Nat, switchSum (D+1) j = j + D*z := by
  induction j with
  | zero => exact ⟨0, by simp [switchSum]⟩
  | succ j ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨switchSum (D+1) j + z, ?_⟩
    rw [switchSum, Nat.add_mul, Nat.one_mul, Nat.mul_add]
    omega

/-- The choice of grid index only uses the integral part a of the initial
phase in units of the grid spacing. It aims for the second grid cell. -/
theorem choose_index (D a : Int) (hd : 0 < D) :
    ∃ j k : Int, 0 ≤ j ∧ j < D ∧ a+j = 1+k*D := by
  let j := (1-a) % D
  let k := -((1-a) / D)
  have h := Int.emod_add_mul_ediv (1-a) D
  refine ⟨j,k,Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hd,?_⟩
  dsimp [j,k]
  rw [Int.neg_mul, Int.mul_comm ((1-a)/D) D]
  omega

/-- A perturbation of less than one grid spacing, even when the error
depends on the selected index, still hits (0,3V) modulo D*V. -/
theorem perturbed_grid_hit (D V phase : Int) (hd : 3 ≤ D) (hv : 0 < V)
    (error : Int → Int)
    (hsmall : ∀ j, 0 ≤ j → j < D → -V < error j ∧ error j < V) :
    ∃ j k : Int, 0 ≤ j ∧ j < D ∧
      0 < phase + j*V + error j - k*(D*V) ∧
      phase + j*V + error j - k*(D*V) < 3*V := by
  obtain ⟨j,k,hj,hjd,hcell⟩ := choose_index D (phase / V) (by omega)
  obtain ⟨he₁,he₂⟩ := hsmall j hj hjd
  have hbase := Int.emod_add_mul_ediv phase V
  have h₀ := Int.emod_nonneg phase (by omega : V ≠ 0)
  have h₁ := Int.emod_lt_of_pos phase hv
  have hh := congrArg (fun t : Int => t*V) hcell
  simp only [Int.add_mul, Int.one_mul, Int.mul_assoc] at hh
  rw [Int.mul_comm V (phase / V)] at hbase
  exact ⟨j,k,hj,hjd,by omega,by omega⟩

end MO376516.Grid

/-! A perturbed grid on the circle. Both the initial phase and the prescribed
increments are real. The integer Z j accounts for the complete turns in the
sum of the first j digit switches. -/
namespace MO376516.GridReal

/-- If each accumulated increment differs from j/D modulo an integer by less
than 1/D, one of the perturbed grid points falls inside (0,3/D) mod 1. -/
theorem hit (D : ℤ) (hD : 0 < D) (phase : ℝ) (inc : ℤ → ℝ) (Z : ℤ → ℤ)
    (approx : ∀ j, 0 ≤ j → j < D →
      |(D : ℝ) * inc j - (D : ℝ) * (Z j : ℝ) - (j : ℝ)| < 1) :
    ∃ j N : ℤ, 0 ≤ j ∧ j < D ∧
      0 < phase + inc j - (N : ℝ) ∧ phase + inc j - (N : ℝ) < 3 / (D : ℝ) := by
  let a : ℤ := ⌊(D : ℝ) * phase⌋
  let j : ℤ := (1-a) % D
  let k : ℤ := -((1-a) / D)
  have hj : 0 ≤ j := Int.emod_nonneg _ (by omega)
  have hjD : j < D := Int.emod_lt_of_pos _ hD
  have hcell : a+j = 1+k*D := by
    have hd := Int.emod_add_mul_ediv (1-a) D
    dsimp only [j,k]
    rw [Int.neg_mul, Int.mul_comm ((1-a)/D) D]
    omega
  have toReal : (a : ℝ) + (j : ℝ) = 1 + (k : ℝ)*(D : ℝ) := by exact_mod_cast hcell
  have hlo : (a : ℝ) ≤ (D : ℝ)*phase := Int.floor_le _
  have hhi : (D : ℝ)*phase < (a : ℝ)+1 := Int.lt_floor_add_one _
  obtain ⟨hminus,hplus⟩ := abs_lt.mp (approx j hj hjD)
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  refine ⟨j, k+Z j, hj, hjD, ?_, ?_⟩
  · push_cast
    apply pos_of_mul_pos_right (a := (D : ℝ)) _ hd.le
    linarith only [hlo, hminus, toReal]
  · rw [lt_div_iff₀ hd]
    push_cast
    linarith only [hhi, hplus, toReal]

/-- Application to digit switches. Their integer sum M j has residue j mod
D. Its excess D*Z j makes full turns when the multiplier is exactly 1/D.
For a nearby multiplier the error is bounded by |D*λ-1|*|M j|. -/
theorem hit_scaled_switches (D : ℤ) (hD : 0 < D) (phase scale : ℝ)
    (M Z : ℤ → ℤ)
    (residue : ∀ j, 0 ≤ j → j < D → M j = j + D*Z j)
    (small : ∀ j, 0 ≤ j → j < D → |(D : ℝ)*scale-1| * |(M j : ℝ)| < 1) :
    ∃ j N : ℤ, 0 ≤ j ∧ j < D ∧
      0 < phase + scale*(M j : ℝ) - (N : ℝ) ∧
      phase + scale*(M j : ℝ) - (N : ℝ) < 3 / (D : ℝ) := by
  apply hit D hD phase (fun j => scale*(M j : ℝ)) Z
  intro j hj hjD
  have hr : (M j : ℝ) = (j : ℝ) + (D : ℝ)*(Z j : ℝ) := by
    exact_mod_cast residue j hj hjD
  calc
    |(D : ℝ) * (scale*(M j : ℝ)) - (D : ℝ)*(Z j : ℝ) - (j : ℝ)| =
        |((D : ℝ)*scale-1)*(M j : ℝ)| := by congr 1; linarith only [hr]
    _ = |(D : ℝ)*scale-1| * |(M j : ℝ)| := abs_mul _ _
    _ < 1 := small j hj hjD

end MO376516.GridReal

namespace MO376516.Realization

def prefixCode (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 11 * prefixCode w n + w n

noncomputable def lo (w : ℕ → ℕ) (n : ℕ) : ℝ := prefixCode w n / (11 : ℝ)^n
noncomputable def hi (w : ℕ → ℕ) (n : ℕ) : ℝ := (prefixCode w n + 1 : ℝ) / 11^n

private theorem lo_mono (w : ℕ → ℕ) : Monotone (lo w) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [lo, prefixCode, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  rw [div_le_div_iff₀ (pow_pos (by norm_num : (0:ℝ)<11) _) (mul_pos (pow_pos (by norm_num : (0:ℝ)<11) _) (by norm_num))]
  have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) (w n)) (pow_nonneg (by norm_num : (0:ℝ)≤11) n)
  linarith

private theorem hi_step (w : ℕ → ℕ) (h : ∀ i, w i ≤ 6) (n : ℕ) :
    hi w (n+1) < hi w n := by
  simp only [hi, prefixCode, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  have hpow : 0 < (11:ℝ)^n := pow_pos (by norm_num) _
  rw [div_lt_div_iff₀ (mul_pos hpow (by norm_num)) hpow]
  have hw : (w n : ℝ) < 10 := by exact_mod_cast (show w n < 10 by have := h n; omega)
  have h' := mul_lt_mul_of_pos_right hw hpow
  linarith

private theorem lo_le_hi (w : ℕ → ℕ) (n : ℕ) : lo w n ≤ hi w n := by
  apply div_le_div_of_nonneg_right _ (pow_nonneg (by norm_num) n)
  simp

/-- Every sufficiently small digit word is read back exactly by the floor convention. -/
theorem exists_floor_digits (w : ℕ → ℕ) (h : ∀ i, w i ≤ 6) :
    ∃ x : ℝ, (∀ n, lo w n ≤ x ∧ x < hi w n) ∧
      ∀ n, (⌊x * (11:ℝ) ^ (n+1)⌋ : ℤ) % 11 = w n := by
  have hm : Antitone (hi w) := antitone_nat_of_succ_le fun n => (hi_step w h n).le
  have hc (i n : ℕ) : lo w i ≤ hi w n := by
    rcases le_total i n with h' | h'
    · exact ((lo_mono w) h').trans (lo_le_hi w n)
    · exact (lo_le_hi w i).trans (hm h')
  let x := sSup (Set.range (lo w))
  have hx (n : ℕ) : lo w n ≤ x ∧ x < hi w n := by
    constructor
    · exact le_csSup ⟨hi w 0, by rintro _ ⟨i,rfl⟩; exact hc i 0⟩ ⟨n,rfl⟩
    · apply lt_of_le_of_lt _ (hi_step w h n)
      exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨i,rfl⟩; exact hc i (n+1))
  refine ⟨x,hx,fun n => ?_⟩
  have hn := hx (n+1)
  have hp : 0 < (11:ℝ) ^ (n+1) := pow_pos (by norm_num) _
  have hf : ⌊x * (11:ℝ) ^ (n+1)⌋ = (prefixCode w (n+1) : ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    exact ⟨(div_le_iff₀ hp).mp hn.1, (lt_div_iff₀ hp).mp hn.2⟩
  rw [hf, prefixCode]
  push_cast
  have hw : (w n : ℤ) < 11 := by exact_mod_cast (show w n < 11 by have := h n; omega)
  have hn0 : (0:ℤ) ≤ w n := Int.natCast_nonneg _
  omega

end MO376516.Realization

namespace MO376516.Realization
open OMA.S_mo_376516

/-- A purely symbolic construction suffices. The hypotheses speak only about
    the word, its finite prefix intervals, and their grouped symbols.
    The proof builds a real and uses exactly the digit convention in the question. -/
theorem fixed_of_word (w : ℕ → ℕ) (hhead : w 0 = 1) (hdigits : ∀ i, w i ≤ 6)
    (bounded : ∀ s l p, HasPeriod w s l p →
      ∃ e, hi w e ≤ (p : ℝ) / (l : ℝ))
    (approximates : ∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε →
      ∃ e s l p : ℕ, HasPeriod (MO376516.Grouping.grouped k w) s l p ∧
        (p : ℝ) / (l : ℝ) < lo w e + ε)
    (windows : ∀ b : ℕ, 2 ≤ b → (¬ ∃ k : ℕ, 0 < k ∧ b = 11 ^ k) →
      ∃ (e n : ℕ) (z : ℤ), (z : ℝ) ≤ lo w e * (b : ℝ)^n ∧
        hi w e * (b : ℝ)^n < z + 1 / (b : ℝ)^11) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ kappa x = x := by
  obtain ⟨x, hx, hread⟩ := exists_floor_digits w hdigits
  have hd (i : ℕ) : digit 11 x i = (w i : ℤ) := hread i
  have hfirst := hx 1
  norm_num [lo,hi,prefixCode,hhead] at hfirst
  refine ⟨x, by linarith, by linarith,
    fixed_of_digit_conditions x (by linarith) ?_ ?_ ?_⟩
  · intro s l p hp
    have hw : HasPeriod w s l p := by
      refine ⟨hp.1,hp.2.1,?_⟩
      intro i hi'
      have hh := hp.2.2 i hi'
      simp only [hd,Int.natCast_inj] at hh
      exact hh
    obtain ⟨e,he⟩ := bounded s l p hw
    exact (hx e).2.le.trans he
  · intro k hk ε hε
    obtain ⟨e,s,l,p,hp,hr⟩ := approximates k hk ε hε
    refine ⟨s,l,p,⟨hp.1,hp.2.1,?_⟩,lt_of_lt_of_le hr (by linarith [(hx e).1])⟩
    intro i hi'
    apply MO376516.Radix.equal_digit_of_equal_group (by decide) k x
    intro j hj
    rw [hd,hd]
    exact_mod_cast congrFun (hp.2.2 i hi') ⟨j,hj⟩
  · intro b hb hind
    obtain ⟨e,n,z,hl,hu⟩ := windows b hb hind
    have hpos : 0 < (b : ℝ)^n := pow_pos (by exact_mod_cast (show 0 < b by omega)) n
    refine ⟨n,zeros_of_shift_window hb (hl.trans ?_) (lt_trans ?_ hu)⟩
    · exact mul_le_mul_of_nonneg_right (hx e).1 hpos.le
    · exact mul_lt_mul_of_pos_right (hx e).2 hpos

end MO376516.Realization

namespace MO376516.Assembly
open Markers Realization
open OMA.S_mo_376516 (digit kappaBase kappa HasNonzeroPeriodicPoint le_kappaBase_of_ratios
  kappaBase_le_of_approximations kappaBase_le_kappa zeros_of_shift_window periodic_of_nonzero_fixed)

/-- The two block words used in the supplied construction. -/
def backgroundDigit (i : ℕ) : ℕ := if ruler i then 4 else 3

def template (P i : ℕ) : ℕ :=
  if i % P = 0 then 2 else backgroundDigit (i % P)

def decode (d : ℕ) : Bool := 4 ≤ d

def fillDecode (d : ℕ) : Bool := 5 ≤ d

theorem decode_background (i : ℕ) : decode (backgroundDigit i) = ruler i := by
  cases h : ruler i <;> simp [decode, backgroundDigit, h]

theorem template_period (P L : ℕ) (hP : 0 < P) (hL : P ≤ L) :
    OMA.S_mo_376516.HasPeriod (template P) 0 L P := by
  refine ⟨hP,hL,?_⟩
  intro i _
  simp [template, Nat.add_mod_right]

theorem template_high_period {P a l p : ℕ} (hP : 0 < P)
    (hp : OMA.S_mo_376516.HasPeriod (template P) a l p) (hl : 5*p ≤ l) :
    P ∣ p := by
  by_cases hmark : ∃ i < l, template P (a+i) = 2
  · obtain ⟨i,hi,hm⟩ := hmark
    apply template_dvd (w := template P) (marker := 2) (P := P) ?_ hp (by omega) hi hm
    intro n hn
    by_cases h : n % P = 0
    · exact Nat.dvd_of_mod_eq_zero h
    · exfalso
      rw [template, if_neg h] at hn
      unfold backgroundDigit at hn
      split at hn <;> omega
  · push Not at hmark
    let r := a % P
    have hr : r < P := Nat.mod_lt a hP
    have ha : 0 < r := by
      by_contra! hz
      exact hmark 0 (by have := hp.1; omega) (by simp [template, Nat.eq_zero_of_le_zero hz, r])
    have hsplit (i : ℕ) : (a+i)%P = (r+i)%P := by
      rw [Nat.add_mod, Nat.add_mod r]
      simp [r]
    have hfit : r+l ≤ P := by
      by_contra! H
      have hmod : (a + (P-r)) % P = 0 := by
        rw [hsplit, show r+(P-r) = P by omega, Nat.mod_self]
      exact hmark (P-r) (by omega) (by simp [template,hmod])
    have hproj (i : ℕ) (hi : i < l) : decode (template P (a+i)) = ruler (r+i) := by
      have hm : (a+i)%P = r+i := (hsplit i).trans (Nat.mod_eq_of_lt (by omega))
      rw [template, hm, if_neg (show r+i ≠ 0 by omega), decode_background]
    exfalso
    apply ruler_no_five hl
    refine ⟨hp.1,hp.2.1,?_⟩
    intro i hi
    have h := congrArg decode (hp.2.2 i hi)
    rw [Nat.add_assoc, hproj i (by omega), hproj (i+p) hi] at h
    simpa only [Nat.add_assoc] using h

/-- A certificate for one open block between two separators. Fill digits
project to the ruler; template digits have a single marker per period. -/
inductive Block (w : ℕ → ℕ) (a L : ℕ) (U : ℝ) : Prop
| fill (project : ∀ i < L, fillDecode (w (a+i)) = ruler (i+1))
| periodic (P : ℕ) (positive : 0 < P)
    (digits : ∀ i < L, w (a+i) = template P i)
    (bound : (L : ℝ) * U ≤ (P : ℝ))

theorem block_bound {w : ℕ → ℕ} {a L s l p : ℕ} {U : ℝ}
    (blk : Block w a L U) (ha : a ≤ s) (hend : s+l ≤ a+L)
    (hp : OMA.S_mo_376516.HasPeriod w s l p) (hl : 5*p ≤ l) (hU : 0 ≤ U) :
    U ≤ (p : ℝ) / (l : ℝ) := by
  have hl0 : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by have := hp.1; have := hp.2.1; omega)
  cases blk with
  | fill project =>
    exfalso
    apply ruler_no_five hl
    refine ⟨hp.1,hp.2.1,?_⟩
    intro i hi
    have h := congrArg fillDecode (hp.2.2 i hi)
    have h₁ := project (s-a+i) (by omega)
    have h₂ := project (s-a+i+p) (by omega)
    rw [show a+(s-a+i)=s+i by omega] at h₁
    rw [show a+(s-a+i+p)=s+i+p by omega] at h₂
    rw [h₁,h₂] at h
    simpa only [show s-a+i+1 = (s-a+1)+i by omega,
      show s-a+i+p+1 = s-a+1+i+p by omega] using h
  | periodic P hP digits bound =>
    have ht : OMA.S_mo_376516.HasPeriod (template P) (s-a) l p := by
      refine ⟨hp.1,hp.2.1,?_⟩
      intro i hi
      have h₁ := digits (s-a+i) (by omega)
      have h₂ := digits (s-a+i+p) (by omega)
      rw [show a+(s-a+i)=s+i by omega] at h₁
      rw [show a+(s-a+i+p)=s+i+p by omega] at h₂
      rw [← h₁, ← h₂]
      exact hp.2.2 i hi
    have hPp : P ≤ p := Nat.le_of_dvd hp.1 (template_high_period hP ht hl)
    apply (le_div_iff₀ hl0).2
    calc
      U * l ≤ U * L := mul_le_mul_of_nonneg_left (by exact_mod_cast (show l ≤ L by omega)) hU
      _ ≤ P := by simpa [mul_comm] using bound
      _ ≤ p := by exact_mod_cast hPp

/-- Zero-indexed separators, with the preceding prefix length equal to sep j + 1. -/
structure Layout (w : ℕ → ℕ) where
  sep : ℕ → ℕ
  first : sep 0 = 0
  growth : ∀ j, 2 * sep j < sep (j+1)
  sep_iff : ∀ i, w i = 1 ↔ ∃ j, i = sep j
  block : ∀ j, Block w (sep j+1) (sep (j+1)-(sep j+1)) (hi w (sep j+1))

theorem Layout.mono {w : ℕ → ℕ} (S : Layout w) : StrictMono S.sep :=
  strictMono_nat_of_lt_succ fun j => by have := S.growth j; omega

theorem Layout.factor_located {w : ℕ → ℕ} (S : Layout w) {s l p : ℕ}
    (hp : OMA.S_mo_376516.HasPeriod w s l p) (hl : 3*p ≤ l) :
    ∃ j, S.sep j + 1 ≤ s ∧ s+l ≤ S.sep (j+1) := by
  have spacing (u v : ℕ) (hu : w u = 1) (hv : w v = 1) (huv : u < v) : 2*u < v := by
    obtain ⟨i,rfl⟩ := (S.sep_iff u).mp hu
    obtain ⟨j,rfl⟩ := (S.sep_iff v).mp hv
    have hij := S.mono.lt_iff_lt.mp huv
    exact (S.growth i).trans_le (S.mono.monotone (by omega))
  have avoid := avoids_separator spacing hp hl
  have hN : ∀ n, n ≤ S.sep n := by
    intro n
    induction n with
    | zero => omega
    | succ n ih => have := S.growth n; omega
  have hex : ∃ n, s < S.sep n := ⟨s+1, by have := hN (s+1); omega⟩
  have hr := Nat.find_spec hex
  have hn : 0 < Nat.find hex := by
    by_contra! h
    have h0 : Nat.find hex = 0 := by omega
    rw [h0,S.first] at hr
    omega
  let j := Nat.find hex - 1
  have hj : j+1 = Nat.find hex := by dsimp [j]; omega
  have hright : s < S.sep (j+1) := hj ▸ hr
  have hleft : S.sep j ≤ s := by
    by_contra! h
    have hmin := Nat.find_min' hex h
    omega
  have hstrict : S.sep j < s := by
    by_contra! h
    have he : s = S.sep j := by omega
    exact avoid 0 (by have := hp.1; omega)
      (by simpa using (S.sep_iff s).mpr ⟨j,he⟩)
  refine ⟨j,by omega,?_⟩
  by_contra! h
  have hi : S.sep (j+1)-s < l := by omega
  exact avoid _ hi (by rw [show s+(S.sep (j+1)-s) = S.sep (j+1) by omega]
                       exact (S.sep_iff _).mpr ⟨j+1,rfl⟩)

theorem Layout.all_bounds {w : ℕ → ℕ} (S : Layout w) {x : ℝ}
    (hx : ∀ e, x ≤ hi w e) (h0 : 0 ≤ x) (hsmall : x ≤ 1/5)
    {s l p : ℕ} (hp : OMA.S_mo_376516.HasPeriod w s l p) :
    x ≤ (p : ℝ) / (l : ℝ) := by
  by_cases hl : 5*p ≤ l
  · obtain ⟨j,ha,hend⟩ := S.factor_located hp (by omega)
    refine (hx _).trans (block_bound (S.block j) ha ?_ hp hl (h0.trans (hx _)))
    have hg := S.growth j
    omega
  · apply hsmall.trans
    have hl0 : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by have := hp.1; have := hp.2.1; omega)
    apply (le_div_iff₀ hl0).2
    have h : (l : ℝ) ≤ 5 * p := by exact_mod_cast (show l ≤ 5*p by omega)
    linarith


/-- The numerical endpoint of a periodic stage can be chosen by rounding
P/U down. This structure keeps the needed one-sided inequalities explicit. -/
structure PeriodicStage (w : ℕ → ℕ) (S : Layout w) (j : ℕ) (P : ℕ) : Prop where
  positive : 0 < P
  digits : ∀ i < S.sep (j+1)-(S.sep j+1), w (S.sep j+1+i) = template P i
  rounded : (P : ℝ) ≤ hi w (S.sep j+1) * ((S.sep (j+1)-(S.sep j+1) : ℕ) + 1 : ℝ)

theorem hi_sub_lo (w : ℕ → ℕ) (e : ℕ) : hi w e - lo w e = 1 / (11:ℝ)^e := by
  simp only [hi,lo,add_div,add_sub_cancel_left]

private theorem eleven_pow_ge (e : ℕ) : (e : ℝ) + 1 ≤ (11:ℝ)^e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    push_cast
    rw [pow_succ]
    linarith [Nat.cast_nonneg (α := ℝ) e]

theorem aligned_approximations {w : ℕ → ℕ} (S : Layout w)
    (cofinal : ∀ k N : ℕ, 0 < k → ∃ j P : ℕ,
      N ≤ S.sep j + 1 ∧ N ≤ P ∧ k ∣ P ∧ PeriodicStage w S j P)
    {x : ℝ} (hx : ∀ e, lo w e ≤ x ∧ x < hi w e)
    (hsmall : x ≤ 2/11)
    (hread : ∀ i, digit 11 x i = (w i : ℤ))
    (k : ℕ) (hk : 0 < k) (ε : ℝ) (he : 0 < ε) :
    ∃ a q p : ℕ, OMA.S_mo_376516.HasPeriod (digit (11^k) x) a q p ∧
      (p : ℝ) / q < x + ε := by
  let η := min (ε/3) (1/4)
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  have hηe : η ≤ ε/3 := min_le_left _ _
  have hηc : η ≤ 1/4 := min_le_right _ _
  obtain ⟨N,hN⟩ := exists_nat_gt ((2*(k:ℝ)+1)/η + (2*k+1))
  obtain ⟨j,P,hej,hNP,hdiv,stage⟩ := cofinal k N hk
  let e := S.sep j+1
  let L := S.sep (j+1)-e
  let U := hi w e
  have hηN : 2*(k:ℝ)+1 < N * η := by
    have hh := (div_lt_iff₀ hη).1 (show (2*(k:ℝ)+1)/η < N by
      have hk0 := Nat.cast_nonneg (α := ℝ) k; linarith)
    exact hh
  have hNpos : 0 ≤ (2*(k:ℝ)+1)/η := by positivity
  have hNlarge : 2*k+1 ≤ N := by
    have hN' : 2*(k:ℝ)+1 ≤ N := by linarith
    exact_mod_cast hN'
  have hNle : (N : ℝ) ≤ e := by exact_mod_cast hej
  have hPe : (N : ℝ) ≤ P := by exact_mod_cast hNP
  have hE : 1 / (11:ℝ)^e ≤ η := by
    apply (div_le_iff₀ (by positivity)).2
    have h1 : (N : ℝ) ≤ (11:ℝ)^e := by linarith [eleven_pow_ge e]
    have h2 := mul_le_mul_of_nonneg_right h1 hη.le
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hU : U ≤ x+η := by
    have hh := hi_sub_lo w e
    linarith [(hx e).1]
  have hUhalf : U ≤ 1/2 := by linarith
  have hround : (P : ℝ) ≤ U * ((L : ℝ)+1) := stage.rounded
  have hL : P + 2*k ≤ L := by
    have h1 := mul_le_mul_of_nonneg_right hUhalf (show 0 ≤ (L:ℝ)+1 by positivity)
    have h2 : (2*k+1:ℕ) ≤ P := hNlarge.trans hNP
    have h3 : (2*(k:ℝ)+1) ≤ P := by exact_mod_cast h2
    have h4 : (P:ℝ) + 2*k ≤ L := by linarith
    exact_mod_cast h4
  have ht := template_period P L stage.positive (by omega)
  have hr : OMA.S_mo_376516.HasPeriod (digit 11 x) e L P := by
    refine ⟨ht.1,ht.2.1,?_⟩
    intro i hi
    rw [hread,hread,stage.digits _ (by omega),Nat.add_assoc,stage.digits _ hi]
    have h := ht.2.2 i hi
    simp only [Nat.zero_add] at h
    exact_mod_cast h
  obtain ⟨p,rfl⟩ := hdiv
  rw [Nat.mul_comm k p] at hr hL hround hPe
  obtain ⟨a,q,d,_,_,hfit,hloss,_,hperiod⟩ :=
    Radix.exists_power_base_period (by decide) hk hr hL
  have hqk : 0 < ((q*k:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (by have := hperiod.1; have := hperiod.2.1; omega) hk
  have hqp : p*k ≤ q*k := Nat.mul_le_mul_right k hperiod.2.1
  have hqN : (N:ℝ) ≤ ((q*k:ℕ):ℝ) := hPe.trans (by exact_mod_cast hqp)
  have hηq := mul_le_mul_of_nonneg_right hqN hη.le
  have hU0 : 0 ≤ U := by
    dsimp [U,hi]
    positivity
  have hdiff : (L:ℝ)+1 ≤ ((q*k:ℕ):ℝ) + (2*(k:ℝ)+1) := by
    have hnat : L+1 ≤ q*k+(2*k+1) := by omega
    exact_mod_cast hnat
  have hh := mul_le_mul_of_nonneg_left hdiff hU0
  have herror := mul_le_mul_of_nonneg_right (show U ≤ 1 by linarith)
    (show 0 ≤ 2*(k:ℝ)+1 by positivity)
  have hstrict : ((p*k:ℕ):ℝ) < (x+ε) * ((q*k:ℕ):ℝ) := by
    calc
      _ ≤ U * ((L:ℝ)+1) := hround
      _ ≤ U * (((q*k:ℕ):ℝ) + (2*(k:ℝ)+1)) := hh
      _ ≤ U * ((q*k:ℕ):ℝ) + (2*(k:ℝ)+1) := by linarith only [herror, mul_add U (((q*k:ℕ):ℝ)) (2*(k:ℝ)+1)]
      _ < (U+η) * ((q*k:ℕ):ℝ) := by linarith only [hηN,hηq,add_mul U η (((q*k:ℕ):ℝ)),mul_comm η (((q*k:ℕ):ℝ))]
      _ ≤ (x+ε) * ((q*k:ℕ):ℝ) := mul_le_mul_of_nonneg_right (by linarith) hqk.le
  refine ⟨a,q,p,hperiod,(div_lt_iff₀ (by exact_mod_cast (show 0<q by have := hperiod.1; have := hperiod.2.1; omega))).2 ?_⟩
  push_cast at hstrict
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  exact lt_of_mul_lt_mul_right (by simpa only [mul_assoc] using hstrict) hkr.le


def Windows (w : ℕ → ℕ) : Prop :=
  ∀ b H : ℕ, 2 ≤ b → 0 < H → (¬ ∃ k : ℕ, 0 < k ∧ b = 11^k) →
    ∃ (e n : ℕ) (z : ℤ), (z : ℝ) ≤ lo w e * (b : ℝ)^n ∧
      hi w e * (b : ℝ)^n < (z : ℝ) + 1 / (b : ℝ)^H

/-- Stronger than the platform conclusion: exact values in every base.
The remaining premises are existence and certified invariants of the word. -/
theorem exact_values_of_layout (w : ℕ → ℕ) (hdigits : ∀ i, w i ≤ 6)
    (hsecond : 0 < w 1) (S : Layout w)
    (cofinal : ∀ k N : ℕ, 0 < k → ∃ j P : ℕ,
      N ≤ S.sep j + 1 ∧ N ≤ P ∧ k ∣ P ∧ PeriodicStage w S j P)
    (windows : Windows w) :
    ∃ x : ℝ, 1/11 < x ∧ x < 2/11 ∧
      (∀ k : ℕ, 0 < k → kappaBase (11^k) x = x) ∧
      (∀ b : ℕ, 2 ≤ b → (¬ ∃ k : ℕ, 0 < k ∧ b = 11^k) → kappaBase b x = 0) ∧
      kappa x = x := by
  have hhead : w 0 = 1 := (S.sep_iff 0).mpr ⟨0,S.first.symm⟩
  obtain ⟨x,hx,hread⟩ := exists_floor_digits w hdigits
  have hhi : x < 2/11 := by simpa only [hi,prefixCode,hhead,Nat.cast_one,Nat.cast_zero, mul_zero,zero_add,pow_one,one_add_one_eq_two] using (hx 1).2
  have hlo : 1/11 < x := by
    have hl := (hx 2).1
    norm_num [lo,prefixCode,hhead] at hl
    have hd : (0:ℝ) < w 1 := by exact_mod_cast hsecond
    linarith
  have hbnd {s l p : ℕ} (hp : OMA.S_mo_376516.HasPeriod (digit 11 x) s l p) :
      x ≤ (p : ℝ) / l := by
    apply S.all_bounds (fun e => (hx e).2.le) (by linarith) (by linarith)
    refine ⟨hp.1,hp.2.1,?_⟩
    intro i hi
    have h := hp.2.2 i hi
    change (digit 11 x (s+i)) = digit 11 x (s+i+p) at h
    rw [show digit 11 x (s+i) = (w (s+i):ℤ) from hread _,
        show digit 11 x (s+i+p) = (w (s+i+p):ℤ) from hread _] at h
    exact_mod_cast h
  have hpowers (k : ℕ) (hk : 0 < k) : kappaBase (11^k) x = x := by
    refine le_antisymm (kappaBase_le_of_approximations
      (aligned_approximations S cofinal hx hhi.le hread k hk)) ?_
    apply le_kappaBase_of_ratios
    intro a q p h
    have bound := hbnd (Radix.unpack_power_base_period (by decide) hk h)
    push_cast at bound
    rwa [mul_div_mul_right _ _ (by exact_mod_cast (Nat.ne_of_gt hk))] at bound
  have hother (b : ℕ) (hb : 2 ≤ b) (hnot : ¬ ∃ k : ℕ, 0 < k ∧ b = 11^k) :
      kappaBase b x = 0 := by
    apply le_antisymm _ (le_kappaBase_of_ratios
      (fun _ _ _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    apply kappaBase_le_of_approximations
    intro ε hε
    obtain ⟨H,hH⟩ := exists_nat_gt (1/ε)
    have Hpos : 0 < H := by
      have h1 := (div_pos (by norm_num : (0:ℝ)<1) hε).trans hH
      exact_mod_cast h1
    obtain ⟨e,n,z,hz,hu⟩ := windows b H hb Hpos hnot
    have hpos : 0 < (b:ℝ)^n := pow_pos (by exact_mod_cast (show 0 < b by omega)) _
    have hs := zeros_of_shift_window hb (hz.trans (mul_le_mul_of_nonneg_right (hx e).1 hpos.le))
      ((mul_lt_mul_of_pos_right (hx e).2 hpos).trans hu)
    refine ⟨n,H,1,⟨by decide,by omega,?_⟩,?_⟩
    · intro i hi
      rw [hs i (by omega),Nat.add_assoc,hs (i+1) hi]
    · simp only [Nat.cast_one,zero_add]
      have hp : (0:ℝ) < H := by exact_mod_cast Hpos
      rw [div_lt_iff₀ hp]
      have hh := (div_lt_iff₀ hε).1 hH
      simpa only [mul_comm] using hh
  refine ⟨x,hlo,hhi,hpowers,hother,le_antisymm ?_ ?_⟩
  · apply ciSup_le
    intro b
    by_cases hb : ∃ k : ℕ, 0 < k ∧ b+2 = 11^k
    · obtain ⟨k,hk,hb⟩ := hb
      rw [hb,hpowers k hk]
    · rw [hother _ (by omega) hb]
      linarith
  · have hh := kappaBase_le_kappa 9 x
    have heq : kappaBase 11 x = x := hpowers 1 (by decide)
    change kappaBase 11 x ≤ kappa x at hh
    rwa [heq] at hh

/-- The exact platform fixed-point conclusion, with the word construction
explicitly on the premise side rather than assumed. -/
theorem fixed_and_periodic_of_layout (w : ℕ → ℕ) (hdigits : ∀ i, w i ≤ 6)
    (hsecond : 0 < w 1) (S : Layout w)
    (cofinal : ∀ k N : ℕ, 0 < k → ∃ j P : ℕ,
      N ≤ S.sep j + 1 ∧ N ≤ P ∧ k ∣ P ∧ PeriodicStage w S j P)
    (windows : Windows w) :
    (∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ kappa x = x) ∧ HasNonzeroPeriodicPoint := by
  obtain ⟨x,hl,hu,_,_,hf⟩ := exact_values_of_layout w hdigits hsecond S cofinal windows
  have h : ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ kappa x = x := ⟨x,by linarith,by linarith,hf⟩
  exact ⟨h,periodic_of_nonzero_fixed h⟩


end MO376516.Assembly

namespace MO376516.Construction
open Assembly Realization
open OMA.S_mo_376516 (kappa HasNonzeroPeriodicPoint)

structure Prefix where
  len : ℕ
  word : ℕ → ℕ
  positive : 0 < len
  digits : ∀ i < len, 0 < word i ∧ word i ≤ 6
  last : word (len-1) = 1

def init : Prefix := ⟨1,fun _ => 1,by decide,by simp, rfl⟩

def Compatible (u v : Prefix) : Prop :=
  ∀ i < u.len, u.word i = v.word i

def prefixWindow (v : Prefix) (b H : ℕ) : Prop :=
  ∃ (n : ℕ) (z : ℤ), (z : ℝ) ≤ lo v.word v.len * (b : ℝ)^n ∧
    hi v.word v.len * (b : ℝ)^n < (z : ℝ) + 1 / (b : ℝ)^H

def IsOther (b : ℕ) : Prop := 2 ≤ b ∧ ¬ ∃ k : ℕ, 0 < k ∧ b = 11^k

def base (j : ℕ) := (Nat.unpair j).1 + 2
def run (j : ℕ) := (Nat.unpair j).2 + 1

structure Step (j : ℕ) (u v : Prefix) : Prop where
  agrees : Compatible u v
  grows : 2*(u.len-1) < v.len-1
  noSep : ∀ i, u.len ≤ i → i < v.len-1 → v.word i ≠ 1
  block : Block v.word u.len (v.len-1-u.len) (hi u.word u.len)
  evenStage : j % 2 = 0 → ∃ P : ℕ, j/2+1 ≤ P ∧
    (∀ k, 0 < k → k ≤ j/2+1 → k ∣ P) ∧
    (∀ i < v.len-1-u.len, v.word (u.len+i) = template P i) ∧
    (P : ℝ) ≤ hi u.word u.len * ((v.len-1-u.len : ℕ) + 1 : ℝ)
  oddStage : j % 2 = 1 → IsOther (base (j/2)) → prefixWindow v (base (j/2)) (run (j/2))

theorem prefixCode_congr {u v : ℕ → ℕ} {e : ℕ} (he : ∀ i < e, u i = v i) :
    prefixCode u e = prefixCode v e := by
  induction e with
  | zero => rfl
  | succ n ih =>
    rw [prefixCode,prefixCode,ih (fun i hi => he i (by omega)),he n (by omega)]

theorem realize_steps (extend : ∀ j u, ∃ v, Step j u v) :
    ∃ x : ℝ, 1/11 < x ∧ x < 2/11 ∧
      (∀ k : ℕ, 0 < k → OMA.S_mo_376516.kappaBase (11^k) x = x) ∧
      (∀ b : ℕ, IsOther b → OMA.S_mo_376516.kappaBase b x = 0) ∧ kappa x = x := by
  classical
  let f : ℕ → Prefix := Nat.rec init (fun j u => Classical.choose (extend j u))
  have hstep (j : ℕ) : Step j (f j) (f (j+1)) := Classical.choose_spec (extend j (f j))
  have hg (j : ℕ) : 2*((f j).len-1) < (f (j+1)).len-1 := (hstep j).grows
  have hlen : StrictMono (fun j => (f j).len) :=
    strictMono_nat_of_lt_succ fun j => by
      have := hg j
      have := (f j).positive
      omega
  have hlarge (j : ℕ) : j+1 ≤ (f j).len := by
    induction j with
    | zero => rfl
    | succ j ih => have := hlen (Nat.lt_succ_self j); dsimp at this; omega
  have hag {j k : ℕ} (hjk : j ≤ k) : Compatible (f j) (f k) := by
    induction k, hjk using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ k h ih =>
      intro i hi
      exact (ih i hi).trans ((hstep k).agrees i
        (hi.trans_le (hlen.monotone h)))
  let w : ℕ → ℕ := fun i => (f i).word i
  have hw (j i : ℕ) (hi : i < (f j).len) : w i = (f j).word i := by
    rcases le_total i j with hij | hji
    · exact hag hij i (by have := hlarge i; omega)
    · exact (hag hji i hi).symm
  have hd (i : ℕ) : 0 < w i ∧ w i ≤ 6 := (f i).digits i (by have := hlarge i; omega)
  have hcode (j : ℕ) : prefixCode w (f j).len = prefixCode (f j).word (f j).len :=
    prefixCode_congr (hw j)
  have hh (j : ℕ) : hi w (f j).len = hi (f j).word (f j).len := by simp [hi,hcode j]
  have hl (j : ℕ) : lo w (f j).len = lo (f j).word (f j).len := by simp [lo,hcode j]
  let s : ℕ → ℕ := fun j => (f j).len-1
  have hs (j : ℕ) : s j+1 = (f j).len := by dsimp [s]; have := (f j).positive; omega
  have hmono : StrictMono s := strictMono_nat_of_lt_succ fun j => by have := hg j; dsimp [s]; omega
  have hsep (i : ℕ) : w i = 1 ↔ ∃ j, i = s j := by
    constructor
    · intro hw1
      have hfind : ∃ j, i ≤ s j := ⟨i,by have := hlarge i; dsimp [s]; omega⟩
      let k := Nat.find hfind
      have hk : i ≤ s k := Nat.find_spec hfind
      by_cases heq : i = s k
      · exact ⟨k,heq⟩
      · have hk0 : k ≠ 0 := by
          intro hh
          rw [hh] at hk heq
          change i ≤ 0 at hk
          change i ≠ 0 at heq
          omega
        let j := k-1
        have hj : j+1 = k := by dsimp [j]; omega
        have hleft : s j < i := by
          by_contra! hbad
          have hmin := Nat.find_min' hfind hbad
          change k ≤ j at hmin
          omega
        have hright : i < (f (j+1)).len-1 := by
          rw [← hj] at hk heq
          change i ≤ (f (j+1)).len-1 at hk
          change i ≠ (f (j+1)).len-1 at heq
          omega
        have hno := (hstep j).noSep i (by rw [← hs j]; omega) hright
        exact False.elim (hno ((hw (j+1) i (by omega)).symm.trans hw1))
    · rintro ⟨j,rfl⟩
      exact (hw j _ (by dsimp [s]; have := (f j).positive; omega)).trans (f j).last
  let S : Layout w := {
    sep := s
    first := rfl
    growth := hg
    sep_iff := hsep
    block := by
      intro j
      dsimp only [s]
      rw [hs j] -- the separator plus one is the prefix length
      rw [hh j]
      have B := (hstep j).block
      cases B with
      | fill hfill =>
        apply Block.fill
        intro i hi
        rw [hw (j+1) _ (by omega)]
        exact hfill i hi
      | periodic P hp hword hbound =>
        refine Block.periodic P hp ?_ hbound
        intro i hi
        rw [hw (j+1) _ (by omega)]
        exact hword i hi
  }
  have cofinal (k N : ℕ) (hk : 0 < k) : ∃ j P : ℕ,
      N ≤ S.sep j+1 ∧ N ≤ P ∧ k ∣ P ∧ PeriodicStage w S j P := by
    let j := 2*(k+N)
    have even : j%2 = 0 := by dsimp [j]; omega
    obtain ⟨P,hP,dP,ht,hround⟩ := (hstep j).evenStage even
    refine ⟨j,P,?_,by dsimp [j] at hP; omega,dP k hk (by dsimp [j]; omega),?_⟩
    · change N ≤ s j+1
      rw [hs j]
      exact (show N ≤ j+1 by dsimp [j]; omega).trans (hlarge j)
    · refine ⟨by omega,?_,?_⟩
      · change ∀ i < s (j+1)-(s j+1), w (s j+1+i) = template P i
        rw [hs j]
        intro i hi
        rw [hw (j+1) _ (by dsimp [s] at hi; omega)]
        exact ht i hi
      · change (P:ℝ) ≤ hi w (s j+1) * ((s (j+1)-(s j+1) : ℕ) + 1 : ℝ)
        rw [hs j,hh j]
        exact hround
  have win : Windows w := by
    intro b H hb hH hnot
    let a := Nat.pair (b-2) (H-1)
    let j := 2*a+1
    have hj : j/2=a := by dsimp [j]; omega
    have hbase : base a = b := by
      dsimp [base,a]
      rw [Nat.unpair_pair]
      omega
    have hrun : run a = H := by
      dsimp [run,a]
      rw [Nat.unpair_pair]
      omega
    have h := (hstep j).oddStage (by dsimp [j]; omega)
    rw [hj,hbase,hrun] at h
    obtain ⟨n,z,hz,hu⟩ := h ⟨hb,hnot⟩
    refine ⟨(f (j+1)).len,n,z,?_,?_⟩
    · rwa [hl (j+1)]
    · rwa [hh (j+1)]
  obtain ⟨x,h₁,h₂,h₃,h₄,h₅⟩ := exact_values_of_layout w (fun i => (hd i).2) (hd 1).1 S cofinal win
  exact ⟨x,h₁,h₂,h₃,fun b h => h₄ b h.1 h.2,h₅⟩



private theorem append_word_lt {w : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, w i ≤ 6) :
    prefixCode w n < 11^n := by
  induction n with
  | zero => simp [prefixCode]
  | succ n ih =>
    have h' := ih (fun i hi => h i (by omega))
    have hmod := h n (by omega)
    rw [prefixCode,pow_succ]
    omega

theorem prefix_top (u : Prefix) : 0 < hi u.word u.len ∧ hi u.word u.len ≤ 1 := by
  constructor
  · unfold hi
    positivity
  · apply (div_le_one (by positivity)).2
    have h := append_word_lt (fun i hi => (u.digits i hi).2)
    have h' : prefixCode u.word u.len + 1 ≤ 11^u.len := by omega
    exact_mod_cast h'

def appendedWord (u : Prefix) (L : ℕ) (block : ℕ → ℕ) (i : ℕ) :=
  if i < u.len then u.word i else if i < u.len+L then block (i-u.len) else 1

def appendBlock (u : Prefix) (L : ℕ) (block : ℕ → ℕ)
    (h : ∀ i < L, 1 < block i ∧ block i ≤ 6) : Prefix where
  len := u.len+L+1
  word := appendedWord u L block
  positive := by omega
  digits := by
    intro i hi
    unfold appendedWord
    split
    · exact u.digits i ‹_›
    split
    · obtain ⟨h1,h2⟩ := h (i-u.len) (by omega)
      omega
    · decide
  last := by simp [appendedWord, show ¬u.len+L < u.len by omega]

theorem append_agrees (u : Prefix) (L : ℕ) (w : ℕ → ℕ) (h) :
    Compatible u (appendBlock u L w h) := by
  intro i hi
  simp [appendBlock,appendedWord,hi]

theorem append_digit (u : Prefix) (L : ℕ) (w : ℕ → ℕ) (h) (i : ℕ) (hi : i < L) :
    (appendBlock u L w h).word (u.len+i) = w i := by
  simp [appendBlock, appendedWord, show ¬u.len+i < u.len by omega,
    show u.len+i < u.len+L by omega]

theorem template_range (p i : ℕ) : 1 < template p i ∧ template p i ≤ 6 := by
  unfold template backgroundDigit
  split
  · decide
  · split <;> decide

theorem periodic_step (j : ℕ) (u : Prefix) (hj : j%2 = 0) :
    ∃ v, Step j u v := by
  let P := (j/2+1).factorial * (u.len+j+1)
  let U := hi u.word u.len
  let L := ⌊(P:ℝ)/U⌋₊
  have hU := prefix_top u
  have hpaux : u.len+j+1 ≤ P := by
    apply Nat.le_mul_of_pos_left
    exact Nat.factorial_pos _
  have hP : 0 < P := by omega
  have hnonneg : 0 ≤ (P:ℝ)/U := div_nonneg (Nat.cast_nonneg _) hU.1.le
  have hPL : P ≤ L := by
    apply (Nat.le_floor_iff hnonneg).2
    apply (le_div_iff₀ hU.1).2
    simpa using mul_le_mul_of_nonneg_left hU.2 (Nat.cast_nonneg (α := ℝ) P)
  let h := fun i (_ : i < L) => template_range P i
  let v := appendBlock u L (template P) h
  have hd (i : ℕ) (hi : i < L) : v.word (u.len+i) = template P i := append_digit _ _ _ _ _ hi
  have hlen : v.len-1-u.len = L := by dsimp [v,appendBlock]; omega
  refine ⟨v,append_agrees _ _ _ _,?_,?_,?_,?_,?_⟩
  · dsimp [v,appendBlock]
    have := u.positive
    omega
  · intro i hi hu
    rw [show i = u.len + (i-u.len) by omega,hd _ (by dsimp [v,appendBlock] at hu; omega)]
    have hh := (template_range P (i-u.len)).1
    omega
  · rw [hlen]
    refine Block.periodic P hP hd ?_
    exact (le_div_iff₀ hU.1).mp (Nat.floor_le hnonneg)
  · intro _
    refine ⟨P,by omega,?_,by simpa only [hlen] using hd,?_⟩
    · intro k hk hk'
      exact (Nat.dvd_factorial hk hk').trans (dvd_mul_right _ _)
    · rw [hlen]
      have h' : (P:ℝ)/U < (L:ℝ)+1 := Nat.lt_floor_add_one _
      exact (by simpa [mul_comm] using ((div_lt_iff₀ hU.1).mp h').le)
  · omega

def filler (i : ℕ) : ℕ := if Markers.ruler (i+1) then 5 else 3

theorem filler_range (i : ℕ) : 1 < filler i ∧ filler i ≤ 6 := by
  unfold filler
  split <;> decide

/-- The sole remaining analytic/constructive input: append a finite ruler
filler and separator, with the required prefix window in an independent base. -/
def CrossBaseExtension : Prop :=
  ∀ (u : Prefix) (b H : ℕ), IsOther b → 0 < H →
    ∃ (L : ℕ) (w : ℕ → ℕ) (h : ∀ i < L, 1 < w i ∧ w i ≤ 6),
      u.len ≤ L ∧ (∀ i < L, fillDecode (w i) = Markers.ruler (i+1)) ∧
      prefixWindow (appendBlock u L w h) b H

theorem fill_step (Hfill : CrossBaseExtension) (j : ℕ) (u : Prefix) (hj : j%2 = 1) :
    ∃ v, Step j u v := by
  have H :
      ∃ (L : ℕ) (w : ℕ → ℕ) (h : ∀ i < L, 1 < w i ∧ w i ≤ 6),
        u.len ≤ L ∧ (∀ i < L, fillDecode (w i) = Markers.ruler (i+1)) ∧
        (IsOther (base (j/2)) → prefixWindow (appendBlock u L w h) (base (j/2)) (run (j/2))) := by
    by_cases hb : IsOther (base (j/2))
    · obtain ⟨L,w,h,hL,hw,hwin⟩ := Hfill u (base (j/2)) (run (j/2)) hb (Nat.succ_pos _)
      exact ⟨L,w,h,hL,hw,fun _ => hwin⟩
    · refine ⟨u.len,filler,fun i _ => filler_range i,le_rfl,?_,fun hh => (hb hh).elim⟩
      intro i _
      unfold filler
      split <;> simp_all [fillDecode]
  obtain ⟨L,w,h,hL,hw,hwin⟩ := H
  let v := appendBlock u L w h
  have hlen : v.len-1-u.len = L := by dsimp [v,appendBlock]; omega
  refine ⟨v,append_agrees _ _ _ _,?_,?_,?_,?_,fun _ => hwin⟩
  · dsimp [v,appendBlock]
    have := u.positive
    omega
  · intro i hl hr
    have hi : i-u.len < L := by dsimp [v,appendBlock] at hr; omega
    have hd := append_digit u L w h (i-u.len) hi
    rw [show u.len+(i-u.len) = i by omega] at hd
    change v.word i = w (i-u.len) at hd
    rw [hd]
    have := (h _ hi).1
    omega
  · rw [hlen]
    apply Block.fill
    intro i hi
    rw [append_digit _ _ _ _ _ hi]
    exact hw i hi
  · omega

theorem exact_values_of_extension (extend : CrossBaseExtension) :
    ∃ x : ℝ, 1/11 < x ∧ x < 2/11 ∧
      (∀ k : ℕ, 0 < k → OMA.S_mo_376516.kappaBase (11^k) x = x) ∧
      (∀ b : ℕ, IsOther b → OMA.S_mo_376516.kappaBase b x = 0) ∧ kappa x = x := by
  apply realize_steps
  intro j u
  by_cases h : j%2 = 0
  · exact periodic_step j u h
  · exact fill_step extend j u (by omega)

theorem fixed_and_periodic_of_extension (extend : CrossBaseExtension) :
    (∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ kappa x = x) ∧ HasNonzeroPeriodicPoint := by
  obtain ⟨x,h₁,h₂,_,_,h₅⟩ := exact_values_of_extension extend
  have hx : ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ kappa x = x := ⟨x,by linarith,by linarith,h₅⟩
  exact ⟨hx,OMA.S_mo_376516.periodic_of_nonzero_fixed hx⟩


end MO376516.Construction

namespace MO376516.Scale
open Construction

/-- A rational ratio of logarithms forces the integer base to be a power
of 11. Primality of 11 is essential to this version. -/
theorem irrational_log_ratio {b : ℕ} (hb : IsOther b) :
    Irrational (Real.log (b:ℝ) / Real.log 11) := by
  rintro ⟨r, hr⟩
  have hlog : 0 < Real.log 11 := Real.log_pos (by norm_num)
  have hb1 : (1:ℝ) < b := by exact_mod_cast (show 1 < b by have := hb.1; omega)
  have hb0 : (0:ℝ) < b := by linarith
  have hden : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  rw [Rat.cast_def] at hr
  have hnum' : 0 < (r.num:ℝ) := by
    have h := div_pos (Real.log_pos hb1) hlog
    rw [← hr] at h
    exact (div_pos_iff_of_pos_right hden).mp h
  let p := r.num.toNat
  have hp : (p:ℝ) = (r.num:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast hnum'.le)
  have hcross : (r.den:ℝ) * Real.log (b:ℝ) = (p:ℝ) * Real.log 11 := by
    rw [hp]
    have h := ((div_eq_div_iff hden.ne' hlog.ne').mp hr).symm
    (convert h using 1; ring)
  have he : b^r.den = 11^p := by
    have h := congrArg Real.exp hcross
    rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hb0,
      Real.exp_log (by norm_num : (0:ℝ) < 11)] at h
    exact_mod_cast h
  have hdiv : b ∣ 11^p := he ▸ dvd_pow_self _ (by have := r.den_pos; omega)
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 11)).mp hdiv
  apply hb.2
  refine ⟨k,?_,hk⟩
  by_contra! h
  have hz : k = 0 := by omega
  have h₂ := hb.1
  simp [hz] at hk
  omega

private theorem dense_signed {a b t ε : ℝ} (hir : Irrational (a/b)) (he : 0 < ε) :
    ∃ n m : ℤ, |(n:ℝ)*a + (m:ℝ)*b - t| < ε := by
  have hd := dense_addSubgroupClosure_pair_iff.mpr hir
  obtain ⟨z,hG,hz⟩ := hd.exists_mem_open (U := Set.Ioo (t-ε) (t+ε)) isOpen_Ioo
    ⟨t,by constructor <;> linarith⟩
  obtain ⟨n,m,rfl⟩ := AddSubgroup.mem_closure_pair.mp hG
  refine ⟨n,m,abs_lt.mpr ?_⟩
  change t-ε < _ ∧ _ < t+ε at hz
  simp only [zsmul_eq_mul] at hz
  constructor <;> linarith [hz.1,hz.2]

/-- Arbitrarily accurate logarithmic approximations with both exponents
arbitrarily large. The small correction moves a signed approximation
into the required quadrant. -/
theorem logarithmic_approx {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hir : Irrational (a/b)) (t ε : ℝ) (he : 0 < ε) (N K : ℕ) :
    ∃ n k : ℕ, N ≤ n ∧ K ≤ k ∧ |(n:ℝ)*a-(k:ℝ)*b-t| < ε := by
  obtain ⟨n₀,m₀,h₀⟩ := dense_signed (t:=t) hir (show 0 < ε/2 by linarith)
  let L : ℕ := N+K+n₀.natAbs+m₀.natAbs+1
  have hL : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by dsimp [L]; omega)
  let d := min (min a b) (ε/(2*(L:ℝ)))
  have hd : 0 < d := lt_min (lt_min ha hb) (div_pos he (by positivity))
  obtain ⟨n₁,m₁,h₁⟩ := dense_signed (t:=d/2) hir (show 0 < d/2 by linarith)
  obtain ⟨hlo,hhi⟩ := abs_lt.mp h₁
  have hp : 0 < (n₁:ℝ)*a+(m₁:ℝ)*b := by linarith
  have hq : (n₁:ℝ)*a+(m₁:ℝ)*b < d := by linarith
  have hda : d ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hdb : d ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have hsign : ∃ n m : ℤ, 1 ≤ n ∧ m ≤ -1 ∧ |(n:ℝ)*a+(m:ℝ)*b| < d := by
    by_cases hn : 1 ≤ n₁
    · have hnr : (1:ℝ) ≤ n₁ := by exact_mod_cast hn
      have hm : m₁ ≤ -1 := by
        by_contra! hh
        have hh' : 0 ≤ (m₁:ℝ) := by exact_mod_cast (show 0 ≤ m₁ by omega)
        have hna := mul_le_mul_of_nonneg_right hnr ha.le
        have hmb := mul_nonneg hh' hb.le
        linarith
      exact ⟨n₁,m₁,hn,hm,by rwa [abs_of_pos hp]⟩
    · have hnr : (n₁:ℝ) ≤ 0 := by exact_mod_cast (show n₁ ≤ 0 by omega)
      have hm : 1 ≤ m₁ := by
        by_contra! hh
        have hh' : (m₁:ℝ) ≤ 0 := by exact_mod_cast (show m₁ ≤ 0 by omega)
        have hna := mul_nonpos_of_nonpos_of_nonneg hnr ha.le
        have hmb := mul_nonpos_of_nonpos_of_nonneg hh' hb.le
        linarith
      have hnn : n₁ ≤ -1 := by
        by_contra! hh
        have hz : n₁ = 0 := by omega
        have hmb := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ m₁ by exact_mod_cast hm) hb.le
        rw [hz] at hq
        push_cast at hq
        linarith
      refine ⟨-n₁,-m₁,by omega,by omega,?_⟩
      push_cast
      have h : (- (n₁:ℝ))*a+(- (m₁:ℝ))*b = -((n₁:ℝ)*a+(m₁:ℝ)*b) := by ring
      rwa [h,abs_neg,abs_of_pos hp]
  obtain ⟨n,m,hn,hm,hsmall⟩ := hsign
  let u : ℤ := n₀+L*n
  let v : ℤ := -(m₀+L*m)
  have hNL : (N:ℤ) ≤ u := by
    have h := mul_le_mul_of_nonneg_left hn (Int.natCast_nonneg L)
    have h' : - (n₀.natAbs:ℤ) ≤ n₀ := by have h : -n₀ ≤ ((-n₀).natAbs:ℤ) := Int.le_natAbs; simpa using (neg_le_neg h)
    dsimp [u] at ⊢
    have h'' : (L:ℤ) = N+K+n₀.natAbs+m₀.natAbs+1 := by simp only [L,Nat.cast_add,Nat.cast_one]
    omega
  have hKL : (K:ℤ) ≤ v := by
    have h := mul_le_mul_of_nonneg_left hm (Int.natCast_nonneg L)
    have h' : m₀ ≤ (m₀.natAbs:ℤ) := Int.le_natAbs
    dsimp [v] at ⊢
    have h'' : (L:ℤ) = N+K+n₀.natAbs+m₀.natAbs+1 := by simp only [L,Nat.cast_add,Nat.cast_one]
    omega
  have hu : (u.toNat:ℝ) = (u:ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
  have hv : (v.toNat:ℝ) = (v:ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
  refine ⟨u.toNat,v.toNat,by omega,by omega,?_⟩
  rw [hu,hv]
  have heq : (u:ℝ)*a-(v:ℝ)*b-t =
      ((n₀:ℝ)*a+(m₀:ℝ)*b-t)+(L:ℝ)*((n:ℝ)*a+(m:ℝ)*b) := by
    simp only [u,v,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_neg]
    ring
  have hh : (L:ℝ)*|(n:ℝ)*a+(m:ℝ)*b| < ε/2 := by
    have hd' := hsmall.trans_le (min_le_right (min a b) (ε/(2*(L:ℝ))))
    have h := (lt_div_iff₀ (show 0 < 2*(L:ℝ) by positivity)).mp hd'
    linarith
  rw [heq]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul,abs_of_pos hL]
  linarith

/-- The multiplicative scale input to the digit-switch argument, proved from
Mathlib's irrational subgroup density. -/
theorem scale_approx {b : ℕ} (hb : IsOther b) (target δ : ℝ)
    (ht : 0 < target) (hδ : 0 < δ) (N K : ℕ) :
    ∃ n k : ℕ, N ≤ n ∧ K ≤ k ∧ |(b:ℝ)^n/(11:ℝ)^k-target| < δ := by
  have h1 : (1:ℝ) < b := by exact_mod_cast (show 1 < b by have := hb.1; omega)
  have hc := Real.continuous_exp.continuousAt (x:=Real.log target)
  obtain ⟨ε,hε,hnear⟩ := Metric.continuousAt_iff.mp hc δ hδ
  obtain ⟨n,k,hn,hk,h⟩ := logarithmic_approx (Real.log_pos h1)
    (Real.log_pos (by norm_num)) (irrational_log_ratio hb) (Real.log target) ε hε N K
  refine ⟨n,k,hn,hk,?_⟩
  have ht' := hnear (show dist ((n:ℝ)*Real.log b-(k:ℝ)*Real.log 11) (Real.log target) < ε by
    rwa [Real.dist_eq])
  rwa [Real.dist_eq,Real.exp_sub,Real.exp_nat_mul,Real.exp_nat_mul,
    Real.exp_log (by linarith : (0:ℝ)<b),Real.exp_log (by norm_num : (0:ℝ)<11),
    Real.exp_log ht] at ht'

end MO376516.Scale

namespace MO376516.Filling
open Assembly Construction Realization

def unitWord (i x : ℕ) : ℕ := if x=i then 1 else 0

def switches (t k : ℕ) : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | j+1 => fun x => switches t k j x + unitWord (k-(j*t+1)) x

theorem switches_pos {t k j x : ℕ} (h : 0 < switches t k j x) :
    ∃ m < j, x = k-(m*t+1) := by
  induction j with
  | zero => simp [switches] at h
  | succ j ih =>
    by_cases hx : x = k-(j*t+1)
    · exact ⟨j,by omega,hx⟩
    · obtain ⟨m,hm,he⟩ := ih (by simpa [switches,unitWord,hx] using h)
      exact ⟨m,by omega,he⟩

theorem switches_le_one {t k j x : ℕ} (ht : 0 < t) (hk : j*t < k) :
    switches t k j x ≤ 1 := by
  induction j with
  | zero => simp [switches]
  | succ j ih =>
    rw [Nat.succ_mul] at hk
    specialize ih (by omega)
    by_cases hx : x = k-(j*t+1)
    · have hz : switches t k j x = 0 := by
        by_contra! hn
        obtain ⟨m,hm,he⟩ := switches_pos (show 0 < switches t k j x by omega)
        have hmt := Nat.mul_lt_mul_of_pos_right hm ht
        omega
      simp only [switches,hz,unitWord,if_pos hx,Nat.zero_add,le_refl]
    · simpa [switches,unitWord,hx] using ih

theorem prefix_add (u v : ℕ → ℕ) (n : ℕ) :
    prefixCode (fun i => u i + v i) n = prefixCode u n + prefixCode v n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [prefixCode,ih,Nat.mul_add]; omega

theorem prefix_unit (i n : ℕ) (hi : i < n) :
    prefixCode (unitWord i) n = 11^(n-i-1) := by
  have ze (m : ℕ) (hm : m ≤ i) : prefixCode (unitWord i) m = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => simp [prefixCode,ih (by omega),unitWord,show m ≠ i by omega]
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i=n
    · subst i; simp [prefixCode, ze n le_rfl, unitWord]
    · have hn : i<n := by omega
      rw [prefixCode,ih hn,show n+1-i-1=(n-i-1)+1 by omega,pow_succ]
      simp [unitWord,show n ≠ i by omega,Nat.mul_comm]

theorem switchSum_step (A j : ℕ) :
    Grid.switchSum A (j+1) = Grid.switchSum A j + A^j := by
  induction j with
  | zero => simp [Grid.switchSum]
  | succ j ih =>
    conv_lhs => rw [Grid.switchSum,ih,Nat.mul_add]
    rw [show Grid.switchSum A (j+1) = 1+A*Grid.switchSum A j by rfl, pow_succ']
    omega

theorem prefix_switches {t k j n : ℕ} (hK : j*t < k) (hn : k ≤ n) :
    prefixCode (switches t k j) n = Grid.switchSum (11^t) j * 11^(n-k) := by
  induction j with
  | zero =>
    simp [switches, Grid.switchSum]
    clear hn
    induction n with
    | zero => rfl
    | succ n ih => simp [prefixCode,ih]
  | succ j ih =>
    rw [Nat.succ_mul] at hK
    change prefixCode (fun i => switches t k j i + unitWord (k-(j*t+1)) i) n = _
    rw [prefix_add,ih (by omega), prefix_unit _ _ (by omega),switchSum_step,Nat.add_mul,
      ← pow_mul, ← pow_add]
    have hh : n-(k-(j*t+1))-1 = t*j+(n-k) := by rw [Nat.mul_comm t j]; omega
    rw [hh]

private theorem pow11_ge (n : ℕ) : (n:ℝ)+1 ≤ (11:ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    push_cast
    rw [pow_succ]
    linarith [Nat.cast_nonneg (α := ℝ) n]

theorem exists_small_width (δ : ℝ) (hδ : 0 < δ) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 1/(11:ℝ)^n < δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/δ)
  refine ⟨n+N,by omega,?_⟩
  apply (div_lt_iff₀ (by positivity)).2
  rw [mul_comm]
  apply (div_lt_iff₀ hδ).1
  exact hn.trans_le (by
    have hp := pow11_ge (n+N)
    push_cast at hp
    linarith [hp,Nat.cast_nonneg (α := ℝ) N])

/-- Finite digit switches add exactly the prescribed geometric sum. -/
theorem shifted_prefixes (u : ℕ → ℕ) {x : ℝ}
    (hx : ∀ e, lo u e ≤ x ∧ x < hi u e)
    {t k j : ℕ} (hk : j*t < k) :
    let v := fun i => u i + switches t k j i
    let y := x + (Grid.switchSum (11^t) j : ℝ)/(11:ℝ)^k
    ∀ e, k ≤ e → lo v e ≤ y ∧ y < hi v e := by
  intro v y e he
  have h := prefix_add u (switches t k j) e
  rw [prefix_switches hk he] at h
  have hp : (11:ℝ)^e = 11^(e-k)*11^k := by
    rw [← pow_add,show e-k+k=e by omega]
  have ht : ((Grid.switchSum (11^t) j * 11^(e-k) : ℕ):ℝ) / (11:ℝ)^e =
      (Grid.switchSum (11^t) j:ℝ)/(11:ℝ)^k := by
    push_cast
    conv_lhs => rw [hp]
    field_simp
  have hl : lo v e = lo u e + (Grid.switchSum (11^t) j:ℝ)/(11:ℝ)^k := by
    simp only [lo,v,h,Nat.cast_add,add_div,ht]
  have hu : hi v e = hi u e + (Grid.switchSum (11^t) j:ℝ)/(11:ℝ)^k := by
    simp only [hi,v,h,Nat.cast_add,add_div,ht]
    ring
  rw [hl,hu]
  dsimp [y]
  constructor <;> linarith [(hx e).1,(hx e).2]


theorem prefix_window_at_large {v : ℕ → ℕ} {y lo₀ hi₀ : ℝ}
    (hy₁ : lo₀ < y) (hy₂ : y < hi₀) (N : ℕ)
    (hy : ∀ e, N ≤ e → lo v e ≤ y ∧ y < hi v e) :
    ∃ e, N ≤ e ∧ lo₀ < lo v e ∧ hi v e < hi₀ := by
  obtain ⟨e,he,hw⟩ := exists_small_width _ (lt_min (sub_pos.mpr hy₁) (sub_pos.mpr hy₂)) N
  have hw₁ := hw.trans_le (min_le_left (y-lo₀) (hi₀-y))
  have hw₂ := hw.trans_le (min_le_right (y-lo₀) (hi₀-y))
  have hh := hi_sub_lo v e
  have hy' := hy e he
  exact ⟨e,he,by linarith [hy'.2],by linarith [hy'.1]⟩

theorem switchSum_le_pow (A j : ℕ) : Grid.switchSum A j ≤ (A+1)^j := by
  induction j with
  | zero => simp [Grid.switchSum]
  | succ j ih =>
    have hh := Nat.mul_le_mul_left A ih
    have hpos : 0 < (A+1)^j := by positivity
    rw [Grid.switchSum,pow_succ',Nat.add_mul,Nat.one_mul]
    omega

theorem cross_base_extension : CrossBaseExtension := by
  classical
  intro u b H hb hH
  let t := 3*b^H+1
  let D := 11^t - 1
  have ht : 0 < t := by dsimp [t]; omega
  have hA : 1 ≤ 11^t := Nat.succ_le_of_lt (by positivity)
  have hDrel : D+1 = 11^t := by dsimp [D]; omega
  have hDr : (D:ℝ) > 3*(b:ℝ)^H := by
    have h := pow11_ge t
    have h' : (D:ℝ)+1 = (11:ℝ)^t := by exact_mod_cast hDrel
    have h'' : (t:ℝ) = 3*(b:ℝ)^H+1 := by exact_mod_cast (show t = 3*b^H+1 from rfl)
    linarith
  have hB : 0 < (b:ℝ)^H := by
    have h0 : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by have := hb.1; omega)
    positivity
  have hD : 0 < D := by exact_mod_cast (show 0 < (D:ℝ) by linarith)
  have hDpos : 0 < (D:ℝ) := by exact_mod_cast hD
  let T := ((11^t+1:ℕ)^D:ℝ)
  have hT : 0 < T := by dsimp [T]; positivity
  let δ := 1 / ((D:ℝ)*T)
  have hδ : 0 < δ := div_pos (by norm_num) (mul_pos hDpos hT)
  obtain ⟨n,k,_,hk,happrox⟩ := Scale.scale_approx hb (1/(D:ℝ)) δ
    (div_pos (by norm_num) hDpos) hδ 1 (u.len+D*t+1)
  let scale := (b:ℝ)^n/(11:ℝ)^k
  let w₀ : ℕ → ℕ := fun i => if i < u.len then u.word i else filler (i-u.len)
  have hd₀ (i : ℕ) : w₀ i ≤ 6 := by
    unfold w₀
    split
    · exact (u.digits i ‹_›).2
    · exact (filler_range _).2
  obtain ⟨x₀,hx₀,_⟩ := exists_floor_digits w₀ hd₀
  let M : ℤ → ℤ := fun j => (Grid.switchSum (11^t) j.toNat : ℤ)
  have res (j : ℤ) (hj : 0 ≤ j) (_ : j < (D:ℤ)) : ∃ z : ℤ, M j = j + (D:ℤ)*z := by
    obtain ⟨z,hz⟩ := Grid.switchSum_residue D j.toNat
    rw [hDrel] at hz
    exact ⟨z,by exact_mod_cast (show (Grid.switchSum (11^t) j.toNat:ℤ) = j + (D:ℤ)*z by
      have h := congrArg (fun n : ℕ => (n:ℤ)) hz
      simpa [Int.toNat_of_nonneg hj] using h)⟩
  let Z (j : ℤ) : ℤ := if h : 0 ≤ j ∧ j < (D:ℤ) then
    Classical.choose (res j h.1 h.2) else 0
  have residue (j : ℤ) (hj : 0 ≤ j) (hjD : j < (D:ℤ)) :
      M j = j + (D:ℤ)*Z j := by
    dsimp only [Z]
    rw [dif_pos (show 0 ≤ j ∧ j < (D:ℤ) from ⟨hj,hjD⟩)]
    exact Classical.choose_spec (res j hj hjD)
  have err : |(D:ℝ)*scale - 1| < 1/T := by
    have heq : (D:ℝ)*scale - 1 = D*(scale - 1/D) := by
      field_simp [hDpos.ne']
    rw [heq,abs_mul,abs_of_pos hDpos]
    have ht' := mul_lt_mul_of_pos_left happrox hDpos
    have heq' : (D:ℝ)*δ = 1/T := by
      dsimp [δ]
      field_simp [hDpos.ne',hT.ne']
    rwa [heq'] at ht'
  have small (j : ℤ) (hj : 0 ≤ j) (hjD : j < (D:ℤ)) :
      |(D:ℝ)*scale - 1| * |(M j:ℝ)| < 1 := by
    have hnat : j.toNat ≤ D := by omega
    have hMp : 0 ≤ (M j:ℝ) := by dsimp [M]; positivity
    have hMb : (M j:ℝ) ≤ T := by
      dsimp [M,T]
      push_cast
      exact_mod_cast (switchSum_le_pow (11^t) j.toNat).trans (Nat.pow_le_pow_right (by positivity) hnat)
    rw [abs_of_nonneg hMp]
    calc
      _ ≤ |(D:ℝ)*scale-1| * T := mul_le_mul_of_nonneg_left hMb (abs_nonneg _)
      _ < (1/T)*T := mul_lt_mul_of_pos_right err hT
      _ = 1 := by field_simp
  obtain ⟨j,z,hj,hjD,hp,hq⟩ :=
    GridReal.hit_scaled_switches (D:ℤ) (by exact_mod_cast hD) (x₀*(b:ℝ)^n) scale M Z residue small
  let y := x₀ + (Grid.switchSum (11^t) j.toNat : ℝ)/(11:ℝ)^k
  let v : ℕ → ℕ := fun i => w₀ i + switches t k j.toNat i
  have hjd : j.toNat ≤ D := by omega
  have hjt := Nat.mul_le_mul_right t hjd
  have hk' : j.toNat*t < k := by omega
  have hpow : 0 < (b:ℝ)^n := by
    have h0 : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by have := hb.1; omega)
    positivity
  have hphase : y*(b:ℝ)^n = x₀*(b:ℝ)^n + scale*(M j:ℝ) := by
    dsimp [y,scale,M]
    push_cast
    ring
  have hlo : (z:ℝ)/(b:ℝ)^n < y := by
    apply (div_lt_iff₀ hpow).2
    linarith only [hphase,hp]
  have hhi : y < ((z:ℝ)+1/(b:ℝ)^H)/(b:ℝ)^n := by
    apply (lt_div_iff₀ hpow).2
    have H' : 3/(D:ℝ) < 1/(b:ℝ)^H := by
      apply (div_lt_div_iff₀ hDpos hB).2
      simpa only [one_mul] using hDr
    push_cast at hq
    linarith only [hphase,hq,H']
  obtain ⟨e,he,hle,hue⟩ := prefix_window_at_large hlo hhi (max k (2*u.len))
    (fun m hm => shifted_prefixes w₀ hx₀ hk' m ((le_max_left _ _).trans hm))
  let L := e-u.len
  have heq : u.len+L=e := by have := (le_max_right k (2*u.len)).trans he; dsimp [L]; omega
  have hL : u.len ≤ L := by have := (le_max_right k (2*u.len)).trans he; dsimp [L]; omega
  let w (i : ℕ) := v (u.len+i)
  have hw (i : ℕ) : 1 < w i ∧ w i ≤ 6 ∧ fillDecode (w i) = Markers.ruler (i+1) := by
    have hv := switches_le_one (x:=u.len+i) ht hk'
    dsimp [w,v,w₀]
    rw [if_neg (by omega : ¬u.len+i < u.len),Nat.add_sub_cancel_left]
    let s := switches t k j.toNat (u.len+i)
    change s ≤ 1 at hv
    change 1 < filler i+s ∧ filler i+s ≤ 6 ∧ fillDecode (filler i+s) = Markers.ruler (i+1)
    cases hval : Markers.ruler (i+1)
    · have f3 : filler i = 3 := by simp [filler,hval]
      rw [f3]
      refine ⟨by omega,by omega,?_⟩
      unfold fillDecode
      rw [decide_eq_false_iff_not]
      omega
    · have f5 : filler i = 5 := by simp [filler,hval]
      rw [f5]
      refine ⟨by omega,by omega,?_⟩
      unfold fillDecode
      rw [decide_eq_true_eq]
      omega
  let h (i : ℕ) (_ : i<L) : 1 < w i ∧ w i ≤ 6 := ⟨(hw i).1,(hw i).2.1⟩
  let a := appendBlock u L w h
  have ha (i : ℕ) (hi : i < e) : a.word i = v i := by
    by_cases h₁ : i < u.len
    · have hnot : switches t k j.toNat i = 0 := by
        by_contra! hz
        obtain ⟨j',hj',rfl⟩ := switches_pos (show 0 < switches t k j.toNat i by omega)
        have hjt' := Nat.mul_le_mul_right t (show j' ≤ D by omega)
        omega
      simp [a,appendBlock,appendedWord,v,w₀,h₁,hnot]
    · simp [a,appendBlock,appendedWord,h₁,heq,hi,w,show u.len+(i-u.len)=i by omega]
  have hcode := prefixCode_congr ha
  have hlen : a.len = e+1 := by dsimp [a,appendBlock]; rw [heq]
  have hlast : a.word e = 1 := by simpa [hlen] using a.last
  have hLo : lo v e ≤ lo a.word a.len := by
    simp only [lo,hlen,prefixCode,hcode,hlast,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
      pow_succ]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    push_cast
    nlinarith only [show 0 < (11:ℝ)^e by positivity]
  have hHi : hi a.word a.len ≤ hi v e := by
    simp only [hi,hlen,prefixCode,hcode,hlast,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
      pow_succ]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    push_cast
    nlinarith only [show 0 < (11:ℝ)^e by positivity]
  exact ⟨L,w,h,hL,fun i _ => (hw i).2.2,n,z,
    ((div_lt_iff₀ hpow).mp (hle.trans_le hLo)).le,
    (lt_div_iff₀ hpow).mp (hHi.trans_lt hue)⟩

theorem exact_values :
    ∃ x : ℝ, 1/11 < x ∧ x < 2/11 ∧
      (∀ k : ℕ, 0 < k → OMA.S_mo_376516.kappaBase (11^k) x = x) ∧
      (∀ b : ℕ, IsOther b → OMA.S_mo_376516.kappaBase b x = 0) ∧
      OMA.S_mo_376516.kappa x = x :=
  exact_values_of_extension cross_base_extension

end MO376516.Filling

/-- MathOverflow 376516 Q2: the all-base critical-exponent map has a nonzero fixed point. -/
theorem OMA.solution : type_of% @OMA.S_mo_376516.main :=
  (MO376516.Construction.fixed_and_periodic_of_extension
    MO376516.Filling.cross_base_extension).1
