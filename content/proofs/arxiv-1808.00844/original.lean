import OMAStatements.S_arxiv_1808_00844

-- Problem: Weighted sum formula for multiple harmonic sums modulo primes
-- Upstream: formal-conjectures statements/arxiv-1808.00844.lean:0 (declaration OMA.S_arxiv_1808_00844.main)
-- Credit: @oddscope11 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
namespace HMS
open PowerSeries Finset

section gen
variable {A : Type*} [CommRing A]

/-- coefficientwise multiplication -/
noncomputable def mu (φ : ℕ → A) (f : PowerSeries A) : PowerSeries A :=
  PowerSeries.mk fun n => φ n * coeff n f

@[simp] lemma coeff_mu (φ : ℕ → A) (f : PowerSeries A) (n : ℕ) :
    coeff n (mu φ f) = φ n * coeff n f := by simp [mu]

lemma mu_add (φ : ℕ → A) (f g : PowerSeries A) : mu φ (f + g) = mu φ f + mu φ g := by
  ext n; simp [mul_add]

lemma mu_sub (φ : ℕ → A) (f g : PowerSeries A) : mu φ (f - g) = mu φ f - mu φ g := by
  ext n; simp [mul_sub]

lemma mu_sum {ι : Type*} (φ : ℕ → A) (s : Finset ι) (f : ι → PowerSeries A) :
    mu φ (∑ i ∈ s, f i) = ∑ i ∈ s, mu φ (f i) := by
  ext n; simp [mul_sum]

lemma mu_C (φ : ℕ → A) (c : A) (f : PowerSeries A) : mu φ (C c * f) = C c * mu φ f := by
  ext n; simp [mul_left_comm]

lemma mu_mu (φ ψ : ℕ → A) (f : PowerSeries A) : mu φ (mu ψ f) = mu (fun n => φ n * ψ n) f := by
  ext n; simp [mul_assoc]

/-- `q d/dq - μ` -/
noncomputable def th (c : A) (f : PowerSeries A) : PowerSeries A := mu (fun n => (n : A) - c) f

lemma th_mul (c d : A) (f g : PowerSeries A) :
    th (c + d) (f * g) = th c f * g + f * th d g := by
  ext n
  simp only [th, coeff_mu, map_add, coeff_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  rw [← hx]; push_cast; ring

lemma th_add (c : A) (f g : PowerSeries A) : th c (f + g) = th c f + th c g := mu_add _ _ _
lemma th_sub (c : A) (f g : PowerSeries A) : th c (f - g) = th c f - th c g := mu_sub _ _ _
lemma th_sum {ι : Type*} (c : A) (s : Finset ι) (f : ι → PowerSeries A) :
    th c (∑ i ∈ s, f i) = ∑ i ∈ s, th c (f i) := mu_sum _ _ _
lemma th_C (c d : A) (f : PowerSeries A) : th c (C d * f) = C d * th c f := mu_C _ _ _
lemma th_mu (c : A) (φ : ℕ → A) (f : PowerSeries A) :
    th c (mu φ f) = mu (fun n => ((n : A) - c) * φ n) f := mu_mu _ _ _

lemma th_pow (c : A) (L Q : PowerSeries A) (hL : th c L = Q) (i : ℕ) :
    th (i * c) (L ^ i) = C (i : A) * (L ^ (i - 1) * Q) := by
  induction i with
  | zero => ext n; by_cases h : n = 0 <;> simp [th, coeff_one, h]
  | succ i ih =>
    have h : ((i + 1 : ℕ) : A) * c = i * c + c := by push_cast; ring
    rw [pow_succ, h, th_mul, ih, hL]
    rcases i with _ | i
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]
      push_cast
      simp only [map_add, map_natCast, map_one]
      ring

/-- the twisted binomial sum -/
noncomputable def G (L Q : PowerSeries A) (φ : ℕ → ℕ → A) (r : ℕ) : PowerSeries A :=
  ∑ j ∈ range (r + 1), C ((-1) ^ j * (r.choose j : A)) * (L ^ (r - j) * mu (φ j) (L ^ j * Q))

lemma G_th (L Q : PowerSeries A) (a b : A) (hL : th b L = Q) (φ : ℕ → ℕ → A) (r : ℕ) :
    th (a + r * b) (G L Q φ r) =
      G L Q (fun j n => ((n : A) - (a + j * b)) * φ j n) r + C (r : A) * (Q * G L Q φ (r - 1)) := by
  have key : ∀ j ∈ range (r + 1), th (a + r * b) (C ((-1) ^ j * (r.choose j : A)) *
      (L ^ (r - j) * mu (φ j) (L ^ j * Q))) =
      C ((-1) ^ j * (r.choose j : A)) * (L ^ (r - j) *
        mu (fun n => ((n : A) - (a + j * b)) * φ j n) (L ^ j * Q)) +
      C ((-1) ^ j * (r.choose j : A)) * (C ((r - j : ℕ) : A) * (L ^ (r - j - 1) * Q) *
        mu (φ j) (L ^ j * Q)) := by
    intro j hj
    have hj' : j ≤ r := by simp at hj; omega
    have h : a + r * b = ((r - j : ℕ) : A) * b + (a + j * b) := by
      rw [Nat.cast_sub hj']; ring
    rw [th_C, h, th_mul, th_pow b L Q hL, th_mu]
    ring
  rw [G, th_sum, sum_congr rfl key, sum_add_distrib]
  congr 1
  rcases r with _ | r
  · simp
  · rw [sum_range_succ]
    simp only [Nat.add_sub_cancel, G, mul_sum, Nat.sub_self, Nat.cast_zero, map_zero, zero_mul,
      mul_zero, add_zero]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ r := by simp at hj; omega
    have h1 : r + 1 - j - 1 = r - j := by omega
    have h2 : ((r + 1).choose j : A) * ((r + 1 - j : ℕ) : A) = ((r + 1 : ℕ) : A) * (r.choose j : A) := by
      have h3 := Nat.choose_mul_succ_eq r j
      rw [← Nat.cast_mul, ← Nat.cast_mul, ← h3, mul_comm]
    rw [h1]
    have h4 : C ((-1) ^ j * ((r + 1).choose j : A)) * C ((r + 1 - j : ℕ) : A) =
        C ((r + 1 : ℕ) : A) * C ((-1) ^ j * (r.choose j : A)) := by
      rw [← map_mul, ← map_mul, mul_assoc, h2]; congr 1; ring
    linear_combination (L ^ (r - j) * Q * mu (φ j) (L ^ j * Q)) * h4

lemma alt_sum (r : ℕ) (hr : r ≠ 0) : ∑ j ∈ range (r + 1), ((-1) ^ j * (r.choose j : A)) = 0 := by
  have := Int.alternating_sum_range_choose_of_ne hr
  have h2 := congrArg (Int.cast : ℤ → A) this
  push_cast at h2
  exact h2

lemma alt_sum_mul (r : ℕ) (hr : r ≠ 1) :
    ∑ j ∈ range (r + 1), ((-1) ^ j * (r.choose j : A)) * j = 0 := by
  rcases r with _ | r
  · simp
  · rw [sum_range_succ']
    have hr' : r ≠ 0 := by omega
    have : ∀ j ∈ range (r + 1), ((-1) ^ (j + 1) * ((r + 1).choose (j + 1) : A)) * ((j + 1 : ℕ) : A) =
        -((r + 1 : ℕ) : A) * ((-1) ^ j * (r.choose j : A)) := by
      intro j _
      have h := Nat.add_one_mul_choose_eq r j
      have h' : ((r + 1 : ℕ) : A) * (r.choose j : A) = ((r + 1).choose (j + 1) : A) * ((j + 1 : ℕ) : A) := by
        rw [← Nat.cast_mul, h, Nat.cast_mul]
      rw [pow_succ]
      linear_combination ((-1) ^ j) * h'
    rw [sum_congr rfl this, ← mul_sum, alt_sum r hr']
    simp

lemma G_const (L Q : PowerSeries A) (u v : A) (r : ℕ) :
    G L Q (fun j _ => u + j * v) r =
      if r = 0 then C u * Q else if r = 1 then - (C v * (L * Q)) else 0 := by
  have h : ∀ j ∈ range (r + 1), C ((-1) ^ j * (r.choose j : A)) * (L ^ (r - j) *
      mu (fun _ => u + j * v) (L ^ j * Q)) =
      C ((-1) ^ j * (r.choose j : A) * (u + j * v)) * (L ^ r * Q) := by
    intro j hj
    have hj' : j ≤ r := by simp at hj; omega
    have e : mu (fun _ => u + j * v) (L ^ j * Q) = C (u + j * v) * (L ^ j * Q) := by
      ext n; rw [coeff_mu, coeff_C_mul]
    rw [e, map_mul C ((-1) ^ j * (r.choose j : A))]
    have : L ^ r = L ^ (r - j) * L ^ j := by rw [← pow_add]; congr 1; omega
    rw [this]; ring
  rw [G, sum_congr rfl h, ← sum_mul, ← map_sum]
  have e2 : ∑ j ∈ range (r + 1), (-1) ^ j * (r.choose j : A) * (u + j * v) =
      (∑ j ∈ range (r + 1), (-1) ^ j * (r.choose j : A)) * u +
      (∑ j ∈ range (r + 1), (-1) ^ j * (r.choose j : A) * j) * v := by
    rw [sum_mul, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [e2]
  split_ifs with h0 h1
  · subst h0; simp
  · subst h1; rw [alt_sum 1 (by omega)]; simp [sum_range_succ]
  · rw [alt_sum r h0, alt_sum_mul r h1]; simp

end gen
end HMS

namespace HMS
open PowerSeries Finset

section eqv
variable {A : Type*} [CommRing A]

def Eqv (N : ℕ) (f g : PowerSeries A) : Prop := ∀ n < N, coeff n f = coeff n g

lemma Eqv.refl (N : ℕ) (f : PowerSeries A) : Eqv N f f := fun _ _ => rfl
lemma Eqv.symm {N : ℕ} {f g : PowerSeries A} (h : Eqv N f g) : Eqv N g f := fun n hn => (h n hn).symm
lemma Eqv.trans {N : ℕ} {f g k : PowerSeries A} (h : Eqv N f g) (h' : Eqv N g k) : Eqv N f k :=
  fun n hn => (h n hn).trans (h' n hn)
lemma Eqv.of_eq {N : ℕ} {f g : PowerSeries A} (h : f = g) : Eqv N f g := h ▸ Eqv.refl N f
lemma Eqv.add {N : ℕ} {f g f' g' : PowerSeries A} (h : Eqv N f g) (h' : Eqv N f' g') :
    Eqv N (f + f') (g + g') := fun n hn => by simp [h n hn, h' n hn]
lemma Eqv.sub {N : ℕ} {f g f' g' : PowerSeries A} (h : Eqv N f g) (h' : Eqv N f' g') :
    Eqv N (f - f') (g - g') := fun n hn => by simp [h n hn, h' n hn]
lemma Eqv.neg {N : ℕ} {f g : PowerSeries A} (h : Eqv N f g) :
    Eqv N (-f) (-g) := fun n hn => by simp [h n hn]
lemma Eqv.mul {N : ℕ} {f g f' g' : PowerSeries A} (h : Eqv N f g) (h' : Eqv N f' g') :
    Eqv N (f * f') (g * g') := fun n hn => by
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  rw [h _ (by omega), h' _ (by omega)]
lemma Eqv.mul_left {N : ℕ} {f g : PowerSeries A} (k : PowerSeries A) (h : Eqv N f g) :
    Eqv N (k * f) (k * g) := (Eqv.refl N k).mul h
lemma Eqv.sum {ι : Type*} {N : ℕ} (s : Finset ι) {f g : ι → PowerSeries A}
    (h : ∀ i ∈ s, Eqv N (f i) (g i)) : Eqv N (∑ i ∈ s, f i) (∑ i ∈ s, g i) := fun n hn => by
  rw [map_sum, map_sum]; exact sum_congr rfl fun i hi => h i hi n hn
lemma Eqv.mu {N : ℕ} {f g : PowerSeries A} (φ : ℕ → A) (h : Eqv N f g) :
    Eqv N (mu φ f) (mu φ g) := fun n hn => by simp [h n hn]
lemma Eqv.th {N : ℕ} {f g : PowerSeries A} (c : A) (h : Eqv N f g) :
    Eqv N (th c f) (th c g) := Eqv.mu _ h

/-- sum of the first `N` coefficients -/
noncomputable def T (N : ℕ) (f : PowerSeries A) : A := ∑ n ∈ range N, coeff n f

lemma Eqv.T {N : ℕ} {f g : PowerSeries A} (h : Eqv N f g) : T N f = T N g :=
  sum_congr rfl fun n hn => h n (by simpa using hn)
lemma T_add (N : ℕ) (f g : PowerSeries A) : T N (f + g) = T N f + T N g := by
  simp [T, sum_add_distrib]
lemma T_sub (N : ℕ) (f g : PowerSeries A) : T N (f - g) = T N f - T N g := by
  simp [T, sum_sub_distrib]
lemma T_neg (N : ℕ) (f : PowerSeries A) : T N (-f) = - T N f := by
  simp [T, sum_neg_distrib]
lemma T_C (N : ℕ) (c : A) (f : PowerSeries A) : T N (C c * f) = c * T N f := by
  simp [T, mul_sum]
lemma T_sum {ι : Type*} (N : ℕ) (s : Finset ι) (f : ι → PowerSeries A) :
    T N (∑ i ∈ s, f i) = ∑ i ∈ s, T N (f i) := by
  simp only [T, map_sum]; exact sum_comm

/-- `q/(1-q)` -/
noncomputable def q1 (A : Type*) [CommRing A] : PowerSeries A := PowerSeries.mk fun n => if n = 0 then 0 else 1

lemma q1_add_one : q1 A + 1 = PowerSeries.mk 1 := by
  ext n; by_cases h : n = 0 <;> simp [q1, coeff_one, h]

lemma q1_eq : q1 A = X * PowerSeries.mk 1 := by
  ext n; rcases n with _ | n
  · simp [q1]
  · simp [q1, coeff_succ_X_mul]

lemma th_q1 : th 0 (q1 A) = q1 A * (q1 A + 1) := by
  have h : (PowerSeries.mk 1 : PowerSeries A) ^ 2 = PowerSeries.mk fun n => ((n + 1 : ℕ) : A) := by
    have := mk_one_pow_eq_mk_choose_add (S := A) 1
    rw [this]; ext n; simp; ring
  rw [q1_add_one, q1_eq, mul_assoc, ← pow_two, h]
  ext n; rcases n with _ | n
  · simp [th]
  · simp [th, coeff_succ_X_mul]

lemma T_q1_pow (m i : ℕ) : T (m + 1) (q1 A ^ i) = (m.choose i : A) := by
  have h1 : T (m + 1) (q1 A ^ i) = coeff m (q1 A ^ i * PowerSeries.mk 1) := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, T]
    simp
  rw [h1, q1_eq, mul_pow, mul_assoc, ← pow_succ, mk_one_pow_eq_mk_choose_add, coeff_X_pow_mul']
  split_ifs with h
  · simp; congr 2; omega
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma th_eval₂ (a : Polynomial A) : th 0 (a.eval₂ C (q1 A)) =
    (Polynomial.X * (Polynomial.X + 1) * Polynomial.derivative a).eval₂ C (q1 A) := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb =>
    simp only [Polynomial.eval₂_add, th_add, ha, hb, map_add, mul_add]
  | monomial i c =>
    rw [Polynomial.eval₂_monomial, th_C, Polynomial.derivative_monomial]
    have := th_pow (0 : A) (q1 A) _ th_q1 i
    rw [mul_zero] at this
    rw [this]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_one,
      Polynomial.eval₂_monomial, map_mul]
    ring

end eqv

lemma choose_pred {p : ℕ} [hp : Fact p.Prime] (i : ℕ) (hi : i < p) :
    ((p - 1).choose i : ZMod p) = (-1) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 : (p.choose (i + 1) : ZMod p) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact hp.out.dvd_choose_self (by omega) hi
    have h2 : p.choose (i + 1) = (p - 1).choose i + (p - 1).choose (i + 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.out.pos; omega⟩
      exact Nat.choose_succ_succ m i
    rw [h2] at h1
    push_cast at h1
    rw [ih (by omega)] at h1
    rw [pow_succ]
    linear_combination h1

section good
variable {p : ℕ} [hp : Fact p.Prime]

abbrev Rp (p : ℕ) := PowerSeries (ZMod p)

/-- `1/(n - w x)` -/
noncomputable def iota (w : ZMod p) (n : ℕ) : Rp p :=
  PowerSeries.mk fun k => w ^ k * ((n : ZMod p)⁻¹) ^ (k + 1)

lemma iota_mul (w : ZMod p) (n : ℕ) : ((n : Rp p) - C w * X) * iota w n =
    if (n : ZMod p) = 0 then 0 else 1 := by
  have e : (n : Rp p) = C (n : ZMod p) := by simp
  rw [e, sub_mul]
  split_ifs with h
  · have : iota w n = 0 := by ext k; simp [iota, h]
    simp [this]
  · ext k
    rcases k with _ | k
    · simp [iota, mul_assoc, h]
    · rw [map_sub, coeff_C_mul, mul_assoc, coeff_C_mul, coeff_succ_X_mul]
      simp only [iota, coeff_mk, coeff_one]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
      have hn : (n : ZMod p) * (n : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h
      rw [pow_succ _ (k + 1)]
      linear_combination (w ^ (k + 1) * (n : ZMod p)⁻¹ ^ (k + 1)) * hn

noncomputable def Q (p : ℕ) : PowerSeries (Rp p) :=
  PowerSeries.mk fun n => if (n : ZMod p) = 0 then 0 else 1

noncomputable def L (b : ZMod p) : PowerSeries (Rp p) := PowerSeries.mk (iota b)

lemma th_L (b : ZMod p) : th (C b * X) (L b) = Q p := by
  ext1 n; simp only [th, coeff_mu, L, Q, coeff_mk]; exact iota_mul b n

lemma cast_ne {n : ℕ} (h0 : n ≠ 0) (hn : n < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)

lemma Q_eqv : Eqv p (Q p) (q1 (Rp p)) := by
  intro n hn
  simp only [Q, q1, coeff_mk]
  by_cases h : n = 0
  · simp [h]
  · simp [h, cast_ne h hn]

def Good (D : ℕ) (f : PowerSeries (Rp p)) (e : Rp p) : Prop :=
  ∃ a : Polynomial (Rp p), (∀ i k, D < i + k → coeff k (a.coeff i) = 0) ∧
    Eqv p f (a.eval₂ C (q1 (Rp p))) ∧ a.eval (-1) = e

lemma Good.mono {D D' : ℕ} {f : PowerSeries (Rp p)} {e : Rp p} (h : Good D f e) (hD : D ≤ D') :
    Good D' f e := by
  obtain ⟨a, h1, h2, h3⟩ := h
  exact ⟨a, fun i k hk => h1 i k (by omega), h2, h3⟩

lemma Good.congr {D : ℕ} {f g : PowerSeries (Rp p)} {e : Rp p} (h : Good D f e) (hg : Eqv p g f) :
    Good D g e := by
  obtain ⟨a, h1, h2, h3⟩ := h
  exact ⟨a, h1, hg.trans h2, h3⟩

lemma Good.zero (D : ℕ) : Good (p := p) D 0 0 := ⟨0, by simp, by simp; exact Eqv.refl _ _, by simp⟩

lemma Good.Q : Good 1 (HMS.Q p) (-1) := by
  refine ⟨Polynomial.X, ?_, ?_, by simp⟩
  · intro i k h
    rw [Polynomial.coeff_X]
    split_ifs with h1
    · subst h1; rw [coeff_one, if_neg (by omega)]
    · simp
  · simpa using Q_eqv

lemma Good.add {D : ℕ} {f g : PowerSeries (Rp p)} {e e' : Rp p} (h : Good D f e) (h' : Good D g e') :
    Good D (f + g) (e + e') := by
  obtain ⟨a, h1, h2, h3⟩ := h
  obtain ⟨b, k1, k2, k3⟩ := h'
  exact ⟨a + b, fun i k hk => by simp [h1 i k hk, k1 i k hk], by rw [Polynomial.eval₂_add]; exact h2.add k2,
    by simp [h3, k3]⟩

lemma Good.smul {D : ℕ} {f : PowerSeries (Rp p)} {e : Rp p} (c : ZMod p) (h : Good D f e) :
    Good D (C (C c) * f) (C c * e) := by
  obtain ⟨a, h1, h2, h3⟩ := h
  exact ⟨Polynomial.C (C c) * a, fun i k hk => by simp [h1 i k hk],
    by rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]; exact h2.mul_left _,
    by simp [h3]⟩

lemma Good.xmul {D : ℕ} {f : PowerSeries (Rp p)} {e : Rp p} (h : Good D f e) :
    Good (D + 1) (C (X : Rp p) * f) (X * e) := by
  obtain ⟨a, h1, h2, h3⟩ := h
  refine ⟨Polynomial.C X * a, fun i k hk => ?_,
    by rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]; exact h2.mul_left _,
    by simp [h3]⟩
  rw [Polynomial.coeff_C_mul]
  rcases k with _ | k
  · simp
  · rw [coeff_succ_X_mul]; exact h1 i k (by omega)

lemma Good.Qmul {D : ℕ} {f : PowerSeries (Rp p)} {e : Rp p} (h : Good D f e) :
    Good (D + 1) (HMS.Q p * f) (-e) := by
  obtain ⟨a, h1, h2, h3⟩ := h
  refine ⟨Polynomial.X * a, fun i k hk => ?_,
    by rw [Polynomial.eval₂_mul, Polynomial.eval₂_X]; exact Q_eqv.mul h2,
    by simp [h3]⟩
  rcases i with _ | i
  · simp
  · rw [Polynomial.coeff_X_mul]; exact h1 i k (by omega)

lemma Good.th0 {D : ℕ} {f : PowerSeries (Rp p)} {e : Rp p} (h : Good D f e) :
    Good (D + 1) (th 0 f) 0 := by
  obtain ⟨a, h1, h2, h3⟩ := h
  refine ⟨Polynomial.X * (Polynomial.X + 1) * Polynomial.derivative a, fun i k hk => ?_,
    by rw [← th_eval₂]; exact h2.th 0, by simp⟩
  have e1 : Polynomial.X * (Polynomial.X + 1) * Polynomial.derivative a =
    Polynomial.X * Polynomial.derivative a + Polynomial.X * (Polynomial.X * Polynomial.derivative a) := by ring
  have e2 : ∀ i : ℕ, (Polynomial.X * Polynomial.derivative a).coeff i = (C (i : ZMod p)) * a.coeff i := by
    intro i
    rcases i with _ | i
    · simp
    · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, mul_comm]; simp
  rw [e1, Polynomial.coeff_add, map_add, e2, coeff_C_mul, h1 i k (by omega)]
  rcases i with _ | i
  · simp
  · rw [Polynomial.coeff_X_mul, e2, coeff_C_mul, h1 i k (by omega)]; simp

lemma Good.th {D : ℕ} {f : PowerSeries (Rp p)} {e : Rp p} (w : ZMod p) (h : Good D f e) :
    Good (D + 1) (th (C w * X) f) (-(C w * X * e)) := by
  have h1 := h.th0.add (h.xmul.smul (-w))
  have e1 : HMS.th (C w * X) f = HMS.th 0 f + C (C (-w)) * (C (X : Rp p) * f) := by
    ext1 n
    simp [HMS.th]; ring
  rw [e1]
  convert h1 using 1
  simp; ring

lemma Good.T {f : PowerSeries (Rp p)} {e : Rp p} (h : Good p f e) (k : ℕ) (hk : 1 ≤ k) :
    coeff k (HMS.T p f) = coeff k e := by
  obtain ⟨a, h1, h2, h3⟩ := h
  rw [h2.T, ← h3, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range, T_sum, map_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_le
  have e1 : HMS.T p (q1 (Rp p) ^ i) = C ((p - 1).choose i : ZMod p) := by
    have := T_q1_pow (A := Rp p) (p - 1) i
    rw [hp1] at this; rw [this]; simp
  rw [T_C, e1, coeff_mul_C]
  have e2 : ((-1 : Rp p)) ^ i = C ((-1) ^ i) := by simp
  rw [e2, coeff_mul_C]
  by_cases hi : i < p
  · rw [choose_pred i hi]
  · rw [h1 i k (by omega)]; simp

end good
end HMS

namespace HMS
open PowerSeries Finset

section Glin
variable {A : Type*} [CommRing A]

lemma G_smul (L Q : PowerSeries A) (c : A) (φ : ℕ → ℕ → A) (r : ℕ) :
    C c * G L Q φ r = G L Q (fun j n => c * φ j n) r := by
  rw [G, G, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have : mu (fun n => c * φ j n) (L ^ j * Q) = C c * mu (φ j) (L ^ j * Q) := by
    ext1 n; simp [mul_assoc]
  rw [this]; ring

lemma G_sub (L Q : PowerSeries A) (φ ψ : ℕ → ℕ → A) (r : ℕ) :
    G L Q (fun j n => φ j n - ψ j n) r = G L Q φ r - G L Q ψ r := by
  rw [G, G, G, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have : mu (fun n => φ j n - ψ j n) (L ^ j * Q) = mu (φ j) (L ^ j * Q) - mu (ψ j) (L ^ j * Q) := by
    ext1 n; simp [sub_mul]
  rw [this]; ring

lemma mu_congr {N : ℕ} {f : PowerSeries A} (h0 : coeff 0 f = 0) {φ ψ : ℕ → A}
    (h : ∀ n, 0 < n → n < N → φ n = ψ n) : Eqv N (mu φ f) (mu ψ f) := by
  intro n hn
  rw [coeff_mu, coeff_mu]
  rcases Nat.eq_zero_or_pos n with rfl | h1
  · simp [h0]
  · rw [h n h1 hn]

lemma G_congr {N : ℕ} {L Q : PowerSeries A} (h0 : coeff 0 Q = 0) {φ ψ : ℕ → ℕ → A}
    (h : ∀ j n, 0 < n → n < N → φ j n = ψ j n) (r : ℕ) : Eqv N (G L Q φ r) (G L Q ψ r) := by
  refine Eqv.sum _ fun j _ => Eqv.mul_left _ (Eqv.mul_left _ (mu_congr ?_ (h j)))
  simp only [coeff_zero_eq_constantCoeff, map_mul] at h0 ⊢
  rw [h0, mul_zero]

/-- iterated sums -/
noncomputable def ch (u : ℕ → ℕ → A) : ℕ → ℕ → A
  | 0, _ => 1
  | d + 1, M => ∑ m ∈ range M, u d m * ch u d m

end Glin

section main3
variable {p : ℕ} [hp : Fact p.Prime]

lemma coeff0Q : coeff 0 (Q p) = 0 := by simp [Q]

instance : CharP (Rp p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (Rp p)).injective p

lemma lin_pow (w : ZMod p) (n : ℕ) : ((n : Rp p) - C w * X) ^ p = (n : Rp p) - C w * X ^ p := by
  have e : (n : Rp p) = C (n : ZMod p) := by simp
  rw [sub_pow_char, mul_pow, e, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card]

lemma scalar (w : ZMod p) (n : ℕ) (h0 : 0 < n) (hn : n < p) :
    (X * (X ^ (p - 1) - 1)) * (C w * iota w n) = 1 - ((n : Rp p) - C w * X) ^ (p - 1) := by
  have h1 := iota_mul w n
  rw [if_neg (cast_ne h0.ne' hn)] at h1
  have h2 := lin_pow w n
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_le
  have h3 : ((n : Rp p) - C w * X) ^ p = ((n : Rp p) - C w * X) ^ (p - 1) * ((n : Rp p) - C w * X) := by
    rw [← pow_succ, hp1]
  have h4 : (X : Rp p) ^ p = X ^ (p - 1) * X := by rw [← pow_succ, hp1]
  rw [h3, h4] at h2
  linear_combination (iota w n) * h2 + (1 - ((n : Rp p) - C w * X) ^ (p - 1)) * h1

lemma wt (a b : ZMod p) (r : ℕ) : (C a * X + (r : Rp p) * (C b * X)) = C (a + (r : ZMod p) * b) * X := by
  simp; ring

noncomputable def W (a b : ZMod p) (m r : ℕ) : PowerSeries (Rp p) :=
  G (L b) (Q p) (fun j n => ((n : Rp p) - (C a * X + (j : Rp p) * (C b * X))) ^ m) r

lemma W_zero (a b : ZMod p) (r : ℕ) : W a b 0 r = if r = 0 then Q p else 0 := by
  have := G_const (L b) (Q p) 1 0 r
  simp only [mul_zero, add_zero, map_one, one_mul, map_zero, zero_mul, neg_zero, ite_self] at this
  simp only [W, pow_zero, this]

lemma W_succ (a b : ZMod p) (m r : ℕ) : W a b (m + 1) r =
    th (C (a + (r : ZMod p) * b) * X) (W a b m r) - C (r : Rp p) * (Q p * W a b m (r - 1)) := by
  have := G_th (L b) (Q p) (C a * X) (C b * X) (th_L b)
    (fun j n => ((n : Rp p) - (C a * X + (j : Rp p) * (C b * X))) ^ m) r
  rw [wt] at this
  rw [W, W, W, this]
  simp only [pow_succ']
  ring

lemma W_good (a b : ZMod p) (m : ℕ) : ∀ r, ∃ c : ZMod p, Good (m + 1) (W a b m r) (C c * X ^ (m - r)) ∧
    (m < r → c = 0) := by
  induction m with
  | zero =>
    intro r
    rw [W_zero]
    split_ifs with h
    · refine ⟨-1, ?_, by omega⟩
      have := Good.Q (p := p)
      simpa using this
    · exact ⟨0, by simpa using Good.zero 1, fun _ => rfl⟩
  | succ m ih =>
    intro r
    obtain ⟨c, hc, hc0⟩ := ih r
    have h1 := hc.th (a + (r : ZMod p) * b)
    rw [W_succ]
    rcases r with _ | r
    · refine ⟨-(a * c), ?_, by omega⟩
      simp only [Nat.cast_zero, map_zero, zero_mul, sub_zero, add_zero] at h1 ⊢
      convert h1 using 1
      rw [Nat.sub_zero, pow_succ]; simp; ring
    · obtain ⟨c', hc', hc0'⟩ := ih r
      have h2 := (hc'.Qmul).smul (-((r + 1 : ℕ) : ZMod p))
      have h3 := h1.add h2
      refine ⟨-((a + ((r + 1 : ℕ) : ZMod p) * b) * c) + (r + 1 : ℕ) * c', ?_, ?_⟩
      · rw [Nat.add_sub_cancel, sub_eq_add_neg]
        have e : -(C ((r + 1 : ℕ) : Rp p) * (Q p * W a b m r)) =
          C (C (-((r + 1 : ℕ) : ZMod p))) * (Q p * W a b m r) := by simp; ring
        rw [e]
        convert h3 using 1
        have e1 : m + 1 - (r + 1) = m - r := by omega
        rw [e1]
        by_cases h : m < r + 1
        · rw [hc0 h]; simp; ring
        · have e2 : m - r = (m - (r + 1)) + 1 := by omega
          rw [e2, pow_succ]; simp; ring
      · intro h
        rw [hc0 (by omega), hc0' (by omega)]; simp

noncomputable def f (a b : ZMod p) (r : ℕ) : PowerSeries (Rp p) :=
  G (L b) (Q p) (fun j n => C (a + (j : ZMod p) * b) * iota (a + (j : ZMod p) * b) n) r

lemma f_W (a b : ZMod p) (r : ℕ) : Eqv p (C (X * (X ^ (p - 1) - 1)) * f a b r)
    (W a b 0 r - W a b (p - 1) r) := by
  rw [f, G_smul, W, W, ← G_sub]
  refine G_congr coeff0Q (fun j n h0 hn => ?_) r
  rw [scalar _ n h0 hn, wt]; simp

lemma T_f (a b : ZMod p) (r : ℕ) : X ^ (p - 2 - r) ∣ T p (f a b r) := by
  rw [X_pow_dvd_iff]
  intro k hk
  have h1 := (f_W a b r).T
  rw [T_C, T_sub] at h1
  have h2 := congrArg (coeff (k + 1)) h1
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_le
  obtain ⟨c, hc, -⟩ := W_good a b (p - 1) r
  rw [hp1] at hc
  rw [map_sub, hc.T (k + 1) (by omega)] at h2
  have h3 : coeff (k + 1) (T p (W a b 0 r)) = 0 := by
    rw [W_zero]
    split_ifs with h
    · rw [(Good.Q.mono hp.out.one_le).T (k + 1) (by omega)]; simp [coeff_one]
    · simp [T]
  rw [h3, coeff_C_mul, coeff_X_pow, if_neg (by omega)] at h2
  rw [mul_assoc, coeff_succ_X_mul, sub_mul, one_mul, map_sub, coeff_X_pow_mul', if_neg (by omega)] at h2
  simpa using h2

lemma coeff_Q_mul (g : PowerSeries (Rp p)) (n : ℕ) (hn : n < p) :
    coeff n (Q p * g) = ∑ m ∈ range n, coeff m g := by
  rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]
  simp only [Nat.sub_self, coeff0Q, mul_zero, add_zero]
  refine sum_congr rfl fun m hm => ?_
  have hm' : m < n := by simpa using hm
  have : coeff (n - m) (Q p) = 1 := by
    rw [Q, coeff_mk, if_neg (cast_ne (by omega) (by omega))]
  rw [this, mul_one]

lemma coeff0f (a b : ZMod p) (r : ℕ) : coeff 0 (f a b r) = 0 := by
  rw [f, G, map_sum]
  refine sum_eq_zero fun j _ => ?_
  have h0 : coeff 0 (mu (fun n => C (a + (j : ZMod p) * b) * iota (a + (j : ZMod p) * b) n) (L b ^ j * Q p)) = 0 := by
    have := coeff0Q (p := p)
    simp only [coeff_mu, coeff_zero_eq_constantCoeff, map_mul] at this ⊢
    rw [this]; simp
  simp only [coeff_zero_eq_constantCoeff, map_mul] at h0 ⊢
  rw [h0]; simp

/-- solve a first order equation -/
lemma solve (w : ZMod p) {g h : PowerSeries (Rp p)} (h0 : coeff 0 g = 0)
    (hg : Eqv p (th (C w * X) g) h) : Eqv p g (mu (iota w) h) := by
  intro n hn
  have h1 := hg n hn
  rw [coeff_mu]
  rcases Nat.eq_zero_or_pos n with rfl | h2
  · rw [h0]; have : iota w 0 = 0 := by ext k; simp [iota]
    simp [this]
  · rw [← h1, th, coeff_mu, ← mul_assoc, mul_comm (iota w n), iota_mul, if_neg (cast_ne h2.ne' hn), one_mul]

lemma f_rec (a b : ZMod p) (r : ℕ) : Eqv p (f a b r) (mu (iota (a + (r : ZMod p) * b))
    ((if r = 0 then C (C a) * Q p else if r = 1 then -(C (C b) * (L b * Q p)) else 0) +
      C (r : Rp p) * (Q p * f a b (r - 1)))) := by
  refine solve _ (coeff0f a b r) ?_
  have h1 := G_th (L b) (Q p) (C a * X) (C b * X) (th_L b)
    (fun j n => C (a + (j : ZMod p) * b) * iota (a + (j : ZMod p) * b) n) r
  rw [wt] at h1
  rw [f, h1]
  refine Eqv.add ?_ (Eqv.refl _ _)
  rw [← G_const]
  refine G_congr coeff0Q (fun j n h0 hn => ?_) r
  have h2 := iota_mul (a + (j : ZMod p) * b) n
  rw [if_neg (cast_ne h0.ne' hn)] at h2
  rw [wt]
  simp only [map_add, map_mul, map_natCast] at h2 ⊢
  linear_combination (C a + (j : Rp p) * C b) * h2

/-- weights of the first kind -/
noncomputable def uw (w : ℕ → ZMod p) (i n : ℕ) : Rp p := X * (C (w i) * iota (w i) n)

def wA (a b : ZMod p) (i : ℕ) : ZMod p := a + (i : ZMod p) * b
def wB (a b : ZMod p) (i : ℕ) : ZMod p := if i = 0 then b else a + (i : ZMod p) * b

lemma hAB (a b : ZMod p) (r : ℕ) (hr : 1 ≤ r) : ∀ n < p,
    (r.factorial : Rp p) * (uw (wA a b) r n * ch (uw (wA a b)) r n - uw (wB a b) r n * ch (uw (wB a b)) r n) =
      X ^ (r + 1) * C (∏ i ∈ range r, (a + ((i + 1 : ℕ) : ZMod p) * b)) * coeff n (f a b r) := by
  induction r, hr using Nat.le_induction with
  | base =>
    intro n hn
    have h1 := f_rec a b 1 n hn
    rw [coeff_mu] at h1
    simp only [one_ne_zero, if_false, if_true, Nat.sub_self, map_add, map_neg, coeff_C_mul] at h1
    rw [mul_comm (L b), coeff_Q_mul _ n hn, coeff_Q_mul _ n hn] at h1
    have h2 : ∀ m ∈ range n, coeff m (f a b 0) = C a * iota a m := by
      intro m hm
      have hm' : m < p := lt_trans (by simpa using hm) hn
      have h3 := f_rec a b 0 m hm'
      rw [h3, coeff_mu]
      simp only [if_true, Nat.cast_zero, map_zero, zero_mul, add_zero, coeff_C_mul]
      rcases Nat.eq_zero_or_pos m with rfl | h4
      · have : iota a 0 = 0 := by ext k; simp [iota]
        simp [this]
      · rw [Q, coeff_mk, if_neg (cast_ne h4.ne' hm')]; ring
    rw [sum_congr rfl h2] at h1
    simp only [ch, uw, wA, wB, L, coeff_mk] at h1 ⊢
    rw [h1]
    simp only [Nat.factorial_one, Nat.cast_one, one_mul, one_ne_zero, if_false, if_true, Nat.cast_zero,
      zero_mul, add_zero, mul_one, range_one, prod_singleton, zero_add, ← mul_sum]
    simp
    ring
  | succ r hr ih =>
    intro n hn
    have h1 := f_rec a b (r + 1) n hn
    rw [coeff_mu] at h1
    rw [if_neg (by omega), if_neg (by omega), zero_add, coeff_C_mul, Nat.add_sub_cancel,
      coeff_Q_mul _ n hn] at h1
    have h2 : ∀ m ∈ range n, _ := fun m hm => ih m (lt_trans (by simpa using hm) hn)
    have h3 := sum_congr rfl h2
    rw [← mul_sum, ← mul_sum, sum_sub_distrib] at h3
    have e1 : uw (wA a b) (r + 1) n = X * (C (a + ((r + 1 : ℕ) : ZMod p) * b) * iota (a + ((r + 1 : ℕ) : ZMod p) * b) n) := rfl
    have e2 : uw (wB a b) (r + 1) n = X * (C (a + ((r + 1 : ℕ) : ZMod p) * b) * iota (a + ((r + 1 : ℕ) : ZMod p) * b) n) := by
      simp [uw, wB]
    rw [e1, e2, ch, ch, h1, Nat.factorial_succ, prod_range_succ, map_mul]
    push_cast at h3 ⊢
    linear_combination (((r : Rp p) + 1) * X * C (a + ((r : ZMod p) + 1) * b) * iota (a + ((r : ZMod p) + 1) * b) n) * h3

end main3
end HMS

namespace HMS
open PowerSeries Finset

section main4
variable {p : ℕ} [hp : Fact p.Prime]

lemma unit_fact {r : ℕ} (hr : r < p) : IsUnit (r.factorial : Rp p) := by
  have h : (r.factorial : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hp.out.dvd_factorial]; omega
  have e : (r.factorial : Rp p) = C (r.factorial : ZMod p) := by simp
  rw [e]
  exact (isUnit_iff_ne_zero.mpr h).map C

lemma ch_congr {A : Type*} [CommRing A] {u v : ℕ → ℕ → A} {d : ℕ} (h : ∀ i < d, u i = v i) :
    ∀ M, ch u d M = ch v d M := by
  induction d with
  | zero => intro M; rfl
  | succ d ih =>
    intro M
    rw [ch, ch]
    refine sum_congr rfl fun m _ => ?_
    rw [h d (by omega), ih (fun i hi => h i (by omega))]

lemma ch_zero {A : Type*} [CommRing A] {u : ℕ → ℕ → A} (h : u 0 = 0) (d : ℕ) (hd : 1 ≤ d) :
    ∀ M, ch u d M = 0 := by
  induction d, hd using Nat.le_induction with
  | base => intro M; simp [ch, h]
  | succ d _ ih => intro M; simp [ch, ih]

lemma ch_one (w : ℕ → ZMod p) : X ^ (p - 2) ∣ ch (uw w) 1 p := by
  have h1 : ch (uw w) 1 p = X * T p (f (w 0) 0 0) := by
    rw [ch, T, mul_sum]
    refine sum_congr rfl fun m hm => ?_
    have hm' : m < p := by simpa using hm
    rw [f_rec (w 0) 0 0 m hm']
    simp only [ch, uw, coeff_mu]
    simp only [if_true, Nat.cast_zero, map_zero, zero_mul, add_zero, coeff_C_mul]
    rcases Nat.eq_zero_or_pos m with rfl | h4
    · have : iota (w 0) 0 = 0 := by ext k; simp [iota]
      simp [this]
    · rw [Q, coeff_mk, if_neg (cast_ne h4.ne' hm')]; ring
  rw [h1]
  exact Dvd.dvd.mul_left (by simpa using T_f (w 0) 0 0) X

lemma chAB (a b : ZMod p) (r : ℕ) (hr : r < p) :
    X ^ (p - 2 - r) ∣ ch (uw (wA a b)) (r + 1) p - ch (uw (wB a b)) (r + 1) p := by
  rcases Nat.eq_zero_or_pos r with rfl | h0
  · exact dvd_sub (ch_one _) (ch_one _)
  · rw [← (unit_fact hr).dvd_mul_left]
    have : (r.factorial : Rp p) * (ch (uw (wA a b)) (r + 1) p - ch (uw (wB a b)) (r + 1) p) =
        X ^ (r + 1) * C (∏ i ∈ range r, (a + ((i + 1 : ℕ) : ZMod p) * b)) * T p (f a b r) := by
      rw [ch, ch, T, ← sum_sub_distrib, mul_sum, mul_sum]
      exact sum_congr rfl fun m hm => hAB a b r h0 m (by simpa using hm)
    rw [this]
    exact Dvd.dvd.mul_left (T_f a b r) _

/-- iterated theta -/
noncomputable def thp (w : ZMod p) (k : ℕ) (f : PowerSeries (Rp p)) : PowerSeries (Rp p) :=
  mu (fun n => ((n : Rp p) - C w * X) ^ k) f

lemma thp_succ (w : ZMod p) (k : ℕ) (f : PowerSeries (Rp p)) :
    thp w (k + 1) f = th (C w * X) (thp w k f) := by
  rw [thp, thp, th_mu]; simp only [pow_succ']

lemma thp_zero (w : ZMod p) (f : PowerSeries (Rp p)) : thp w 0 f = f := by
  ext1 n; simp [thp]

lemma thp_good (w : ZMod p) {D : ℕ} {f : PowerSeries (Rp p)} {e : Rp p} (h : Good D f e) (k : ℕ) :
    Good (D + k) (thp w k f) (C ((-w) ^ k) * X ^ k * e) := by
  induction k with
  | zero => simpa [thp_zero] using h
  | succ k ih =>
    rw [thp_succ]
    have e1 : C ((-w) ^ (k + 1)) * X ^ (k + 1) * e = -(C w * X * (C ((-w) ^ k) * X ^ k * e)) := by
      rw [pow_succ, pow_succ, map_mul, map_neg]; ring
    rw [e1]
    exact ih.th w

noncomputable def Fm (p : ℕ) [Fact p.Prime] (m : ℕ) : PowerSeries (Rp p) :=
  mu (iota (m : ZMod p)) (L 1 ^ m * Q p)

noncomputable def Gd (p : ℕ) [Fact p.Prime] (m n : ℕ) : PowerSeries (Rp p) :=
  mu (iota ((m + n : ℕ) : ZMod p)) (Fm p m * (L 1 ^ n * Q p))

lemma coeff0LQ (m : ℕ) : coeff 0 (L 1 ^ m * Q p) = 0 := by
  have := coeff0Q (p := p)
  simp only [coeff_zero_eq_constantCoeff, map_mul] at this ⊢
  rw [this, mul_zero]

lemma coeff0F (m : ℕ) : coeff 0 (Fm p m) = 0 := by rw [Fm, coeff_mu, coeff0LQ, mul_zero]

lemma th_F (m : ℕ) : Eqv p (th (C (m : ZMod p) * X) (Fm p m)) (L 1 ^ m * Q p) := by
  rw [Fm, th_mu]
  intro n hn
  rw [coeff_mu, iota_mul]
  split_ifs with h
  · rcases Nat.eq_zero_or_pos n with rfl | h1
    · rw [coeff0LQ, mul_zero]
    · exact absurd h (cast_ne h1.ne' hn)
  · rw [one_mul]

lemma addX (m n : ℕ) : C ((m + n : ℕ) : ZMod p) * X = C (m : ZMod p) * X + C (n : ZMod p) * X := by
  push_cast; rw [map_add]; ring

lemma FF (m n : ℕ) : Eqv p (Fm p m * Fm p n) (Gd p m n + Gd p n m) := by
  have h0 : coeff 0 (Fm p m * Fm p n) = 0 := by
    have := coeff0F (p := p) m
    simp only [coeff_zero_eq_constantCoeff, map_mul] at this ⊢
    rw [this, zero_mul]
  have h1 : Eqv p (th (C ((m + n : ℕ) : ZMod p) * X) (Fm p m * Fm p n))
      ((L 1 ^ m * Q p) * Fm p n + Fm p m * (L 1 ^ n * Q p)) := by
    rw [addX, th_mul]
    exact ((th_F m).mul (Eqv.refl _ _)).add ((th_F n).mul_left _)
  have h2 := solve _ h0 h1
  rw [mu_add] at h2
  have e1 : mu (iota ((m + n : ℕ) : ZMod p)) (L 1 ^ m * Q p * Fm p n) = Gd p n m := by
    rw [Gd, add_comm n m, mul_comm (Fm p n)]
  rw [e1, add_comm] at h2
  exact h2

lemma thp_F (m n k : ℕ) (Z : PowerSeries (Rp p)) :
    Eqv p (thp ((m + n : ℕ) : ZMod p) k (Fm p m * Z))
      (Fm p m * thp (n : ZMod p) k Z + ∑ i ∈ range k, thp ((m + n : ℕ) : ZMod p) i
        ((L 1 ^ m * Q p) * thp (n : ZMod p) (k - 1 - i) Z)) := by
  induction k with
  | zero => simp only [thp_zero, range_zero, sum_empty, add_zero]; exact Eqv.refl _ _
  | succ k ih =>
    rw [thp_succ]
    refine (ih.th _).trans ?_
    rw [th_add, th_sum, sum_range_succ', thp_succ]
    rw [addX, th_mul, ← addX]
    simp only [thp_zero, ← thp_succ]
    have h1 := ((th_F (p := p) m).mul (Eqv.refl p (thp (n : ZMod p) k Z)))
    have h2 := (h1.add (Eqv.refl p (Fm p m * thp (n : ZMod p) (k + 1) Z))).add
      (Eqv.refl p (∑ i ∈ range k, thp ((m + n : ℕ) : ZMod p) (i + 1)
        ((L 1 ^ m * Q p) * thp (n : ZMod p) (k - 1 - i) Z)))
    refine h2.trans (Eqv.of_eq ?_)
    have e : ∀ i, k + 1 - 1 - (i + 1) = k - 1 - i := fun i => by omega
    simp only [e]
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    ring

lemma key10 (m n : ℕ) : Eqv p (C (X * (X ^ (p - 1) - 1)) * (C (C ((m + n : ℕ) : ZMod p)) * Gd p m n -
      C (C (n : ZMod p)) * (Fm p m * Fm p n)))
    (- ∑ i ∈ range (p - 1), thp ((m + n : ℕ) : ZMod p) i
        (Q p * (L 1 ^ m * thp (n : ZMod p) (p - 2 - i) (L 1 ^ n * Q p)))) := by
  have h1 : Eqv p (C (X * (X ^ (p - 1) - 1)) * (C (C ((m + n : ℕ) : ZMod p)) * Gd p m n))
      (Fm p m * (L 1 ^ n * Q p) - thp ((m + n : ℕ) : ZMod p) (p - 1) (Fm p m * (L 1 ^ n * Q p))) := by
    intro k hk
    rw [coeff_C_mul, coeff_C_mul, Gd, coeff_mu, map_sub, thp, coeff_mu]
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · have : coeff 0 (Fm p m * (L 1 ^ n * Q p)) = 0 := by
        have := coeff0F (p := p) m
        simp only [coeff_zero_eq_constantCoeff, map_mul] at this ⊢
        rw [this, zero_mul]
      rw [this]; simp
    · linear_combination (coeff k (Fm p m * (L 1 ^ n * Q p))) * scalar ((m + n : ℕ) : ZMod p) k h0 hk
  have h2 : Eqv p (C (X * (X ^ (p - 1) - 1)) * (C (C (n : ZMod p)) * Fm p n))
      (L 1 ^ n * Q p - thp (n : ZMod p) (p - 1) (L 1 ^ n * Q p)) := by
    intro k hk
    rw [coeff_C_mul, coeff_C_mul, Fm, coeff_mu, map_sub, thp, coeff_mu]
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · rw [coeff0LQ]; simp
    · linear_combination (coeff k (L 1 ^ n * Q p)) * scalar (n : ZMod p) k h0 hk
  have h3 := (h1.sub (h2.mul_left (Fm p m))).trans ((Eqv.refl p (Fm p m * (L 1 ^ n * Q p))).sub
    (thp_F m n (p - 1) (L 1 ^ n * Q p)) |>.sub (Eqv.refl p (Fm p m * (L 1 ^ n * Q p -
      thp (n : ZMod p) (p - 1) (L 1 ^ n * Q p)))))
  have e0 : ∀ i, p - 1 - 1 - i = p - 2 - i := fun i => by omega
  have e1 : ∀ Z : PowerSeries (Rp p), L 1 ^ m * Q p * Z = Q p * (L 1 ^ m * Z) := fun Z => by ring
  simp only [e0, e1] at h3
  refine ((Eqv.of_eq ?_).trans h3).trans (Eqv.of_eq ?_)
  · ring
  · ring

/-- binomial coefficient with sign -/
noncomputable def bs (p r m : ℕ) : Rp p := (-1) ^ m * (r.choose m : Rp p)

lemma bs_symm (r m : ℕ) (hm : m ≤ r) : bs p r (r - m) = (-1) ^ r * bs p r m := by
  rw [bs, bs, Nat.choose_symm hm]
  have : (-1 : Rp p) ^ r = (-1) ^ (r - m) * (-1) ^ m := by rw [← pow_add]; congr 1; omega
  have h2 : (-1 : Rp p) ^ m * (-1) ^ m = 1 := by rw [← mul_pow]; simp
  rw [this]
  linear_combination (-(-1 : Rp p) ^ (r - m) * (r.choose m : Rp p)) * h2

lemma W01 (j r : ℕ) : ∑ m ∈ range (r + 1), C (bs p r m) * (L 1 ^ m *
    thp ((r - m : ℕ) : ZMod p) j (L 1 ^ (r - m) * Q p)) = C ((-1) ^ r) * W 0 1 j r := by
  rw [← sum_range_reflect, W, G, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hm' : m ≤ r := by simp at hm; omega
  have e : r + 1 - 1 - m = r - m := by omega
  have e2 : r - (r - m) = m := by omega
  rw [e, e2, bs_symm r m hm', map_mul, thp, bs, mul_assoc]
  congr 3
  have e3 : ∀ n : ℕ, ((n : Rp p) - (C 0 * X + (m : Rp p) * (C 1 * X))) = (n : Rp p) - C (m : ZMod p) * X := by
    intro n; simp
  simp only [e3]

noncomputable def Lam (p : ℕ) [Fact p.Prime] (r : ℕ) : PowerSeries (Rp p) :=
  ∑ m ∈ range (r + 1), C (bs p r m) * (C (C (r : ZMod p)) * Gd p m (r - m) -
      C (C ((r - m : ℕ) : ZMod p)) * (Fm p m * Fm p (r - m)))

lemma thp_sum {ι : Type*} (w : ZMod p) (k : ℕ) (s : Finset ι) (f : ι → PowerSeries (Rp p)) :
    thp w k (∑ i ∈ s, f i) = ∑ i ∈ s, thp w k (f i) := mu_sum _ _ _

lemma thp_C (w : ZMod p) (k : ℕ) (c : Rp p) (f : PowerSeries (Rp p)) :
    thp w k (C c * f) = C c * thp w k f := mu_C _ _ _

lemma Lam_eqv (r : ℕ) : Eqv p (C (X * (X ^ (p - 1) - 1)) * Lam p r)
    (- ∑ i ∈ range (p - 1), C ((-1) ^ r) * thp (r : ZMod p) i (Q p * W 0 1 (p - 2 - i) r)) := by
  have h1 : Eqv p (C (X * (X ^ (p - 1) - 1)) * Lam p r) (∑ m ∈ range (r + 1), C (bs p r m) *
      (- ∑ i ∈ range (p - 1), thp (r : ZMod p) i
        (Q p * (L 1 ^ m * thp ((r - m : ℕ) : ZMod p) (p - 2 - i) (L 1 ^ (r - m) * Q p))))) := by
    rw [Lam, mul_sum]
    refine Eqv.sum _ fun m hm => ?_
    have hm' : m ≤ r := by simp at hm; omega
    have h := key10 (p := p) m (r - m)
    have e : m + (r - m) = r := by omega
    rw [e] at h
    refine (Eqv.of_eq ?_).trans (h.mul_left (C (bs p r m)))
    ring
  refine h1.trans (Eqv.of_eq ?_)
  simp only [mul_neg, sum_neg_distrib, mul_sum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← thp_C, mul_left_comm, ← W01, mul_sum, thp_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [← thp_C]
  congr 1
  ring

lemma T_Lam (r : ℕ) : X ^ (p - 3 - r) ∣ T p (Lam p r) := by
  rw [X_pow_dvd_iff]
  intro k hk
  have h1 := (Lam_eqv (p := p) r).T
  rw [T_C, T_neg, T_sum] at h1
  have h2 := congrArg (coeff (k + 1)) h1
  rw [mul_assoc, coeff_succ_X_mul, sub_mul, one_mul, map_sub, coeff_X_pow_mul', if_neg (by omega), zero_sub,
    map_neg, neg_inj, map_sum] at h2
  rw [h2]
  refine sum_eq_zero fun i hi => ?_
  have hi' : i < p - 1 := by simpa using hi
  rw [T_C]
  have e : ((-1 : Rp p) ^ r) = C ((-1) ^ r) := by simp
  rw [e, coeff_C_mul]
  obtain ⟨c, hc, hc0⟩ := W_good (p := p) 0 1 (p - 2 - i) r
  have h3 := thp_good (r : ZMod p) hc.Qmul i
  have h4 : p - 2 - i + 1 + 1 + i = p := by omega
  rw [h4] at h3
  rw [h3.T (k + 1) (by omega)]
  by_cases h : p - 2 - i < r
  · rw [hc0 h]; simp
  · have e1 : C ((-(r : ZMod p)) ^ i) * X ^ i * -(C c * X ^ (p - 2 - i - r)) =
        C (-((-(r : ZMod p)) ^ i * c)) * X ^ (p - 2 - r) := by
      have : p - 2 - r = i + (p - 2 - i - r) := by omega
      rw [this, pow_add]; simp; ring
    rw [e1, coeff_C_mul, coeff_X_pow, if_neg (by omega)]; simp

lemma H_term (m : ℕ) : mu (fun n => C ((0 : ZMod p) + (m : ZMod p) * 1) * iota ((0 : ZMod p) + (m : ZMod p) * 1) n)
      (L 1 ^ m * Q p) = C (C (m : ZMod p)) * Fm p m := by
  rw [Fm, ← mu_C]
  ext1 n
  rw [coeff_mu, coeff_mu, coeff_C_mul, zero_add, mul_one]
  ring

lemma H_eq (r : ℕ) : ∑ m ∈ range (r + 1), C (bs p r m) * (C (C (m : ZMod p)) * Gd p m (r - m)) =
    mu (iota (r : ZMod p)) (Q p * f 0 1 r) := by
  rw [f, G, mul_sum, mu_sum]
  refine sum_congr rfl fun m hm => ?_
  have hm' : m ≤ r := by simp at hm; omega
  rw [H_term, Gd, Nat.add_sub_cancel' hm', ← mu_C, ← mu_C, bs]
  refine congrArg _ ?_
  ring

lemma Lam1 (r : ℕ) : Eqv p (Lam p r) (∑ m ∈ range (r + 1), C (bs p r m) * (C (C (m : ZMod p)) * Gd p m (r - m)) -
      ∑ m ∈ range (r + 1), C (bs p r m) * (C (C ((r - m : ℕ) : ZMod p)) * Gd p (r - m) m)) := by
  rw [Lam, ← sum_sub_distrib]
  refine Eqv.sum _ fun m hm => ?_
  have hm' : m ≤ r := by simp at hm; omega
  rw [← mul_sub]
  refine Eqv.mul_left _ ?_
  refine ((Eqv.refl _ _).sub ((FF m (r - m)).mul_left _)).trans (Eqv.of_eq ?_)
  have : (r : ZMod p) = (m : ZMod p) + ((r - m : ℕ) : ZMod p) := by rw [Nat.cast_sub hm']; ring
  rw [this, map_add, map_add]; ring

lemma Lam2 (r : ℕ) (hr : Odd r) :
    ∑ m ∈ range (r + 1), C (bs p r m) * (C (C ((r - m : ℕ) : ZMod p)) * Gd p (r - m) m) =
      - ∑ m ∈ range (r + 1), C (bs p r m) * (C (C (m : ZMod p)) * Gd p m (r - m)) := by
  rw [← sum_range_reflect, ← sum_neg_distrib]
  refine sum_congr rfl fun m hm => ?_
  have hm' : m ≤ r := by simp at hm; omega
  have e : r + 1 - 1 - m = r - m := by omega
  have e2 : r - (r - m) = m := by omega
  rw [e, e2, bs_symm r m hm', hr.neg_one_pow, neg_one_mul, map_neg, neg_mul]

lemma Lam_odd (r : ℕ) (hr : Odd r) : Eqv p (Lam p r) (C 2 * mu (iota (r : ZMod p)) (Q p * f 0 1 r)) := by
  refine (Lam1 r).trans (Eqv.of_eq ?_)
  have e2 : (C (2 : Rp p) : PowerSeries (Rp p)) = 2 := map_ofNat C 2
  rw [Lam2 r hr, sub_neg_eq_add, H_eq, e2, two_mul]

def w10 (p r i : ℕ) : ZMod p := if i = 0 then 1 else if i = r + 1 then (r : ZMod p) else (i : ZMod p)

lemma ch10 (r : ℕ) (hr : Odd r) (hrp : r < p) (hp2 : 2 < p) :
    X ^ (p - 3 - r) ∣ ch (uw (w10 p r)) (r + 2) p := by
  have hr1 : 1 ≤ r := hr.pos
  have hu2 : IsUnit (2 : Rp p) := by
    have := unit_fact (p := p) hp2
    simpa using this
  have h1 : X ^ (p - 3 - r) ∣ T p (mu (iota (r : ZMod p)) (Q p * f 0 1 r)) := by
    have h := T_Lam (p := p) r
    rw [(Lam_odd r hr).T, T_C, hu2.dvd_mul_left] at h
    exact h
  rw [← (unit_fact hrp).dvd_mul_left]
  have hcong : ∀ M, ch (uw (w10 p r)) (r + 1) M = ch (uw (wB 0 1)) (r + 1) M := by
    intro M
    refine ch_congr (fun i hi => ?_) M
    funext n
    have : w10 p r i = wB 0 1 i := by
      unfold w10 wB
      split_ifs with h0 h1
      · rfl
      · omega
      · simp
    simp only [uw, this]
  have h2 : (r.factorial : Rp p) * ch (uw (w10 p r)) (r + 2) p =
      -(X ^ (r + 2) * C ((r : ZMod p) * ∏ i ∈ range r, (0 + ((i + 1 : ℕ) : ZMod p) * 1)) *
        T p (mu (iota (r : ZMod p)) (Q p * f 0 1 r))) := by
    rw [ch, T, mul_sum, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun n hn => ?_
    have hn' : n < p := by simpa using hn
    rw [hcong, coeff_mu, coeff_Q_mul _ n hn', ch]
    have e1 : uw (w10 p r) (r + 1) n = X * (C (r : ZMod p) * iota (r : ZMod p) n) := by
      simp [uw, w10]
    rw [e1]
    have h3 : ∀ m ∈ range n, (r.factorial : Rp p) * (uw (wB 0 1) r m * ch (uw (wB 0 1)) r m) =
        -(X ^ (r + 1) * C (∏ i ∈ range r, (0 + ((i + 1 : ℕ) : ZMod p) * 1)) * coeff m (f 0 1 r)) := by
      intro m hm
      have hm' : m < p := lt_trans (by simpa using hm) hn'
      rw [← hAB 0 1 r hr1 m hm']
      have h0 : uw (wA (0 : ZMod p) 1) 0 = 0 := by funext n; simp [uw, wA]
      rw [ch_zero h0 r hr1]
      ring
    have h4 := sum_congr rfl h3
    rw [← mul_sum, sum_neg_distrib, ← mul_sum] at h4
    rw [map_mul]
    linear_combination (X * (C (r : ZMod p) * iota (r : ZMod p) n)) * h4
  rw [h2]
  exact (Dvd.dvd.mul_left h1 _).neg_right

end main4
end HMS

namespace HMS
open PowerSeries Finset

section star
variable {A : Type*} [CommRing A]

noncomputable def chs (u : ℕ → ℕ → A) : ℕ → ℕ → A
  | 0, _ => 1
  | d + 1, M => ∑ m ∈ range M, u d m * chs u d (m + 1)

lemma ch_succ (u : ℕ → ℕ → A) (d M : ℕ) : ch u (d + 1) (M + 1) = ch u (d + 1) M + u d M * ch u d M := by
  rw [ch, sum_range_succ, ← ch]

lemma chs_succ (u : ℕ → ℕ → A) (d M : ℕ) :
    chs u (d + 1) (M + 1) = chs u (d + 1) M + u d M * chs u d (M + 1) := by
  rw [chs, sum_range_succ, ← chs]

lemma chs_congr {u v : ℕ → ℕ → A} {d : ℕ} (h : ∀ i < d, u i = v i) :
    ∀ M, chs u d M = chs v d M := by
  induction d with
  | zero => intro M; rfl
  | succ d ih =>
    intro M
    rw [chs, chs]
    refine sum_congr rfl fun m _ => ?_
    rw [h d (by omega), ih (fun i hi => h i (by omega))]

lemma antipode (u : ℕ → ℕ → A) (d : ℕ) (M : ℕ) :
    ∑ j ∈ range (d + 2), (-1) ^ j * (ch u j M * chs (fun i => u (d - i)) (d + 1 - j) M) = 0 := by
  induction M with
  | zero =>
    rw [sum_range_succ']
    simp [ch, chs]
  | succ M ih =>
    rw [← ih]
    set v := fun i => u (d - i) with hv
    rw [sum_range_succ', sum_range_succ' (fun j => (-1) ^ j * (ch u j M * chs v (d + 1 - j) M))]
    have e : ∀ j, d + 1 - (j + 1) = d - j := fun j => by omega
    simp only [e]
    have h1 : ∀ j ∈ range (d + 1), (-1) ^ (j + 1) * (ch u (j + 1) (M + 1) * chs v (d - j) (M + 1)) =
        (-1) ^ (j + 1) * (ch u (j + 1) M * chs v (d - j) (M + 1)) -
        (-1) ^ j * (u j M * ch u j M * chs v (d - j) (M + 1)) := by
      intro j _; rw [ch_succ, pow_succ]; ring
    rw [sum_congr rfl h1, sum_sub_distrib]
    have h2 : ∀ j ∈ range (d + 1), (-1) ^ j * (u j M * ch u j M * chs v (d - j) (M + 1)) =
        (-1) ^ j * (ch u j M * (chs v (d + 1 - j) (M + 1) - chs v (d + 1 - j) M)) := by
      intro j hj
      have hj' : j ≤ d := by simp at hj; omega
      have e1 : d + 1 - j = (d - j) + 1 := by omega
      have e2 : v (d - j) = u j := by simp only [hv]; congr 1; omega
      rw [e1, chs_succ, e2]; ring
    rw [sum_congr rfl h2]
    have h3 : ∑ j ∈ range (d + 1), (-1) ^ (j + 1) * (ch u (j + 1) M * chs v (d - j) (M + 1)) +
        (-1) ^ 0 * (ch u 0 M * chs v (d + 1 - 0) (M + 1)) =
        ∑ j ∈ range (d + 1), (-1) ^ j * (ch u j M * chs v (d + 1 - j) (M + 1)) +
        (-1) ^ (d + 1) * (ch u (d + 1) M * chs v (d + 1 - (d + 1)) (M + 1)) := by
      rw [← sum_range_succ (fun j => (-1) ^ j * (ch u j M * chs v (d + 1 - j) (M + 1))),
        sum_range_succ' (fun j => (-1) ^ j * (ch u j M * chs v (d + 1 - j) (M + 1)))]
      simp only [e]
    have h4 : ∑ j ∈ range (d + 1), (-1) ^ (j + 1) * (ch u (j + 1) M * chs v (d - j) M) +
        (-1) ^ 0 * (ch u 0 M * chs v (d + 1 - 0) M) =
        ∑ j ∈ range (d + 1), (-1) ^ j * (ch u j M * chs v (d + 1 - j) M) +
        (-1) ^ (d + 1) * (ch u (d + 1) M * chs v (d + 1 - (d + 1)) M) := by
      rw [← sum_range_succ (fun j => (-1) ^ j * (ch u j M * chs v (d + 1 - j) M)),
        sum_range_succ' (fun j => (-1) ^ j * (ch u j M * chs v (d + 1 - j) M))]
      simp only [e]
    have h5 : chs v (d + 1 - (d + 1)) (M + 1) = chs v (d + 1 - (d + 1)) M := by
      rw [Nat.sub_self]; rfl
    have h6 : ch u 0 (M + 1) = ch u 0 M := rfl
    rw [h5] at h3
    have h7 : ∑ j ∈ range (d + 1), (-1) ^ j * (ch u j M * (chs v (d + 1 - j) (M + 1) - chs v (d + 1 - j) M)) =
      ∑ j ∈ range (d + 1), (-1) ^ j * (ch u j M * chs v (d + 1 - j) (M + 1)) -
      ∑ j ∈ range (d + 1), (-1) ^ j * (ch u j M * chs v (d + 1 - j) M) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
    rw [h7, h6]
    linear_combination h3 - h4

lemma star_dvd (u u' : ℕ → ℕ → A) (t : A) (d M : ℕ) (hu : ∀ i, 1 ≤ i → u i = u' i)
    (h : ∀ j, 1 ≤ j → j ≤ d + 1 → t ∣ ch u j M - ch u' j M) :
    t ∣ chs (fun i => u (d - i)) (d + 1) M - chs (fun i => u' (d - i)) (d + 1) M := by
  have h1 := antipode u d M
  have h2 := antipode u' d M
  rw [sum_range_succ'] at h1 h2
  have e : ∀ j, d + 1 - (j + 1) = d - j := fun j => by omega
  simp only [e, ch, pow_zero, one_mul, Nat.sub_zero] at h1 h2
  have h3 : chs (fun i => u (d - i)) (d + 1) M - chs (fun i => u' (d - i)) (d + 1) M =
      - ∑ j ∈ range (d + 1), (-1) ^ (j + 1) *
        ((ch u (j + 1) M - ch u' (j + 1) M) * chs (fun i => u (d - i)) (d - j) M) := by
    have h4 : ∀ j ∈ range (d + 1), (-1) ^ (j + 1) *
        ((ch u (j + 1) M - ch u' (j + 1) M) * chs (fun i => u (d - i)) (d - j) M) =
        (-1) ^ (j + 1) * (ch u (j + 1) M * chs (fun i => u (d - i)) (d - j) M) -
        (-1) ^ (j + 1) * (ch u' (j + 1) M * chs (fun i => u' (d - i)) (d - j) M) := by
      intro j hj
      have : chs (fun i => u (d - i)) (d - j) M = chs (fun i => u' (d - i)) (d - j) M :=
        chs_congr (fun i hi => hu _ (by omega)) M
      rw [this]; ring
    rw [sum_congr rfl h4, sum_sub_distrib]
    simp only [ch] at h1 h2 ⊢
    linear_combination h1 - h2
  rw [h3]
  refine (dvd_sum fun j hj => ?_).neg_right
  have hj' : j < d + 1 := by simpa using hj
  exact ((h (j + 1) (by omega) (by omega)).mul_right _).mul_left _

lemma star_dvd0 (u : ℕ → ℕ → A) (t : A) (d M : ℕ)
    (h : ∀ j, 1 ≤ j → j ≤ d + 1 → t ∣ ch u j M) :
    t ∣ chs (fun i => u (d - i)) (d + 1) M := by
  have h1 := star_dvd u (fun i => if i = 0 then 0 else u i) t d M
    (fun i hi => by rw [if_neg (by omega)]) (fun j h1 h2 => by
      rw [ch_zero (u := fun i => if i = 0 then 0 else u i) (by simp) j h1, sub_zero]; exact h j h1 h2)
  have h2 : chs (fun i => (fun i => if i = 0 then 0 else u i) (d - i)) (d + 1) M = 0 := by
    rw [chs]; simp
  rw [h2, sub_zero] at h1
  exact h1

end star

section sums
variable {A : Type*} [CommRing A]

open Classical in
lemma snoc_sum {p d : ℕ} (F : (Fin (d + 1) → Fin p) → A) :
    ∑ n : Fin (d + 1) → Fin p, F n = ∑ m : Fin p, ∑ n : Fin d → Fin p, F (Fin.snoc (α := fun _ => Fin p) n m) := by
  rw [← Fintype.sum_prod_type']
  rw [← (Fin.snocEquiv (fun _ : Fin (d + 1) => Fin p)).sum_comp]
  rfl

lemma strict_snoc {p d : ℕ} (n : Fin d → Fin p) (m : Fin p) :
    StrictMono (Fin.snoc (α := fun _ => Fin p) n m) ↔ StrictMono n ∧ ∀ i, n i < m := by
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · have := h (show i.castSucc < j.castSucc from hij)
      simpa using this
    · have := h (Fin.castSucc_lt_last i)
      simpa using this
  · rintro ⟨h1, h2⟩ i j hij
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (lt_irrefl _)
      | cast i => simpa using h2 i
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_lt.mpr (Fin.le_last _))
      | cast i => simpa using h1 (show i < j from hij)

lemma mono_snoc {p d : ℕ} (n : Fin d → Fin p) (m : Fin p) :
    Monotone (Fin.snoc (α := fun _ => Fin p) n m) ↔ Monotone n ∧ ∀ i, n i ≤ m := by
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · have := h (show i.castSucc ≤ j.castSucc from hij)
      simpa using this
    · have := h (Fin.castSucc_lt_last i).le
      simpa using this
  · rintro ⟨h1, h2⟩ i j hij
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact le_refl _
      | cast i => simpa using h2 i
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact absurd (Fin.castSucc_lt_last j) (not_lt.mpr hij)
      | cast i => simpa using h1 (show i ≤ j from hij)

lemma range_fin {p M : ℕ} (hM : M ≤ p) (g : ℕ → A) :
    ∑ m ∈ range M, g m = ∑ m : Fin p, if m.val < M then g m.val else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun m => if m < M then g m else 0), ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext m; simp; omega

open Classical in
lemma ch_eq {p : ℕ} (u : ℕ → ℕ → A) (d : ℕ) : ∀ M ≤ p, ch u d M =
    ∑ n : Fin d → Fin p, if StrictMono n ∧ ∀ i, (n i).val < M then ∏ i, u i.val (n i).val else 0 := by
  induction d with
  | zero =>
    intro M _
    rw [Fintype.sum_unique]
    rw [if_pos ⟨fun i => i.elim0, fun i => i.elim0⟩]; simp [ch]
  | succ d ih =>
    intro M hM
    rw [ch, range_fin hM, snoc_sum]
    refine sum_congr rfl fun m _ => ?_
    split_ifs with hm
    · rw [ih m.val (by omega), mul_sum]
      refine sum_congr rfl fun n _ => ?_
      have hiff : (StrictMono (Fin.snoc (α := fun _ => Fin p) n m) ∧
          ∀ i, (Fin.snoc (α := fun _ => Fin p) n m i).val < M) ↔ (StrictMono n ∧ ∀ i, (n i).val < m.val) := by
        rw [strict_snoc, Fin.forall_fin_succ']
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.lt_def]
        constructor
        · rintro ⟨h, -⟩; exact h
        · intro h; exact ⟨h, fun i => lt_trans (h.2 i) hm, hm⟩
      rw [if_congr hiff rfl rfl, mul_ite, mul_zero, Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
      rw [mul_comm]
    · symm
      refine sum_eq_zero fun n _ => ?_
      rw [if_neg]
      rintro ⟨-, h⟩
      have := h (Fin.last d)
      rw [Fin.snoc_last] at this
      exact hm this

open Classical in
lemma chs_eq {p : ℕ} (u : ℕ → ℕ → A) (d : ℕ) : ∀ M ≤ p, chs u d M =
    ∑ n : Fin d → Fin p, if Monotone n ∧ ∀ i, (n i).val < M then ∏ i, u i.val (n i).val else 0 := by
  induction d with
  | zero =>
    intro M _
    rw [Fintype.sum_unique]
    rw [if_pos ⟨fun i => i.elim0, fun i => i.elim0⟩]; simp [chs]
  | succ d ih =>
    intro M hM
    rw [chs, range_fin hM, snoc_sum]
    refine sum_congr rfl fun m _ => ?_
    split_ifs with hm
    · rw [ih (m.val + 1) (by omega), mul_sum]
      refine sum_congr rfl fun n _ => ?_
      have hiff : (Monotone (Fin.snoc (α := fun _ => Fin p) n m) ∧
          ∀ i, (Fin.snoc (α := fun _ => Fin p) n m i).val < M) ↔ (Monotone n ∧ ∀ i, (n i).val < m.val + 1) := by
        rw [mono_snoc, Fin.forall_fin_succ']
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.le_def, Nat.lt_succ_iff]
        constructor
        · rintro ⟨h, -⟩; exact h
        · intro h; exact ⟨h, fun i => lt_of_le_of_lt (h.2 i) hm, hm⟩
      rw [if_congr hiff rfl rfl, mul_ite, mul_zero, Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
      rw [mul_comm]
    · symm
      refine sum_eq_zero fun n _ => ?_
      rw [if_neg]
      rintro ⟨-, h⟩
      have := h (Fin.last d)
      rw [Fin.snoc_last] at this
      exact hm this

end sums
end HMS

namespace HMS
open PowerSeries Finset OMA.S_arxiv_1808_00844

section conn
variable {p : ℕ} [hp : Fact p.Prime]

lemma coeff_uw (w : ℕ → ZMod p) (i n k : ℕ) :
    coeff k (uw w i n) = if k = 0 then 0 else (w i * (n : ZMod p)⁻¹) ^ k := by
  rcases k with _ | k
  · simp [uw]
  · rw [uw, coeff_succ_X_mul, coeff_C_mul, iota, coeff_mk, if_neg (by omega), mul_pow, pow_succ (w i)]
    ring

lemma uw_zero (w : ℕ → ZMod p) (i : ℕ) : uw w i 0 = 0 := by
  ext k; rw [coeff_uw]; split_ifs with h <;> simp [h]

lemma coeff_prod_geom {d : ℕ} (F : Fin d → Rp p) (t : Fin d → ZMod p)
    (hF : ∀ i k, coeff k (F i) = if k = 0 then 0 else t i ^ k) (k : ℕ) :
    coeff k (∏ i, F i) = ∑ ks ∈ (Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 k)).filter
      (fun ks => ∑ i, ks i = k), ∏ i, t i ^ ks i := by
  classical
  rw [coeff_prod]
  simp only [hF]
  have h1 : ∑ l ∈ finsuppAntidiag univ k, ∏ i : Fin d, (if l i = 0 then 0 else t i ^ l i) =
      ∑ l ∈ (finsuppAntidiag univ k).filter (fun l => ∀ i : Fin d, l i ≠ 0), ∏ i : Fin d, t i ^ l i := by
    rw [sum_filter]
    refine sum_congr rfl fun l _ => ?_
    split_ifs with h
    · exact prod_congr rfl fun i _ => by rw [if_neg (h i)]
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact prod_eq_zero (mem_univ i) (by rw [if_pos hi])
  rw [h1]
  refine sum_nbij' (fun l => ⇑l) (fun ks => Finsupp.equivFunOnFinite.symm ks) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    simp only [mem_filter, mem_finsuppAntidiag, Fintype.mem_piFinset, mem_Icc] at hl ⊢
    refine ⟨fun i => ⟨Nat.one_le_iff_ne_zero.mpr (hl.2 i), ?_⟩, hl.1.1⟩
    rw [← hl.1.1]
    exact single_le_sum (f := fun i => l i) (fun _ _ => Nat.zero_le _) (mem_univ i)
  · intro ks hks
    simp only [mem_filter, mem_finsuppAntidiag, Fintype.mem_piFinset, mem_Icc] at hks ⊢
    refine ⟨⟨?_, subset_univ _⟩, fun i => ?_⟩
    · simpa using hks.2
    · have := (hks.1 i).1
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
      omega
  · intro l _; ext i; simp
  · intro ks _; ext i; simp
  · intro l _; rfl

open Classical in
lemma conn {d : ℕ} (P : (Fin d → Fin p) → Prop) (w : ℕ → ZMod p) (k : ℕ) :
    coeff k (∑ n : Fin d → Fin p, if P n ∧ ∀ i, (n i).val < p then ∏ i, uw w i.val (n i).val else 0) =
    ∑ ks ∈ (Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 k)).filter (fun ks => ∑ i, ks i = k),
      (∏ i : Fin d, w i.val ^ ks i) * ∑ n ∈ (univ : Finset (Fin d → Fin p)).filter
        (fun n => P n ∧ ∀ i, 0 < (n i).val), ∏ i, ((((n i).val : ℕ) : ZMod p)⁻¹) ^ ks i := by
  simp only [mul_sum]
  rw [sum_comm, map_sum, sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases hP : P n
  · rw [if_pos ⟨hP, fun i => (n i).isLt⟩,
      coeff_prod_geom _ (fun i => w i.val * ((n i).val : ZMod p)⁻¹) (fun i k => coeff_uw w _ _ k)]
    split_ifs with h
    · refine sum_congr rfl fun ks _ => ?_
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun i _ => mul_pow _ _ _
    · have : ∃ i, (n i).val = 0 := by
        by_contra hc
        push Not at hc
        exact h ⟨hP, fun i => Nat.pos_of_ne_zero (hc i)⟩
      obtain ⟨i, hi⟩ := this
      refine sum_eq_zero fun ks hks => ?_
      simp only [mem_filter, Fintype.mem_piFinset, mem_Icc] at hks
      refine prod_eq_zero (mem_univ i) ?_
      rw [hi]
      have := (hks.1 i).1
      simp; omega
  · rw [if_neg (fun h => hP h.1), if_neg (fun h => hP h.1), map_zero]

lemma wsum_eq {d : ℕ} (w : Fin d → ℚ) (W : ℕ → ZMod p) (hW : ∀ i : Fin d, W i.val = ratMod p (w i)) (k : ℕ) :
    wsum p k w = coeff k (ch (uw W) d p) := by
  classical
  rw [ch_eq _ d p le_rfl]
  have := conn (p := p) (fun n : Fin d → Fin p => StrictMono n) W k
  rw [wsum]
  simp only [harm, ← hW]
  refine Eq.trans ?_ (Eq.trans this.symm ?_) <;> congr!

lemma wsumStar_eq {d : ℕ} (w : Fin d → ℚ) (W : ℕ → ZMod p) (hW : ∀ i : Fin d, W i.val = ratMod p (w i)) (k : ℕ) :
    wsumStar p k w = coeff k (chs (uw W) d p) := by
  classical
  rw [chs_eq _ d p le_rfl]
  have := conn (p := p) (fun n : Fin d → Fin p => Monotone n) W k
  rw [wsumStar]
  simp only [harmStar, ← hW]
  refine Eq.trans ?_ (Eq.trans this.symm ?_) <;> congr!

lemma uw_refl (w : ℕ → ZMod p) (i m : ℕ) (hm : m ≤ p) :
    uw w i m = rescale (-1 : ZMod p) (uw w i (p - m)) := by
  ext k
  rw [coeff_rescale, coeff_uw, coeff_uw]
  split_ifs with h
  · simp
  · rw [Nat.cast_sub hm, ← mul_pow]
    congr 1
    simp [inv_neg]

lemma chs_rev (w : ℕ → ZMod p) (d : ℕ) :
    chs (fun i => uw w (d - i)) (d + 1) p = rescale (-1 : ZMod p) (chs (uw w) (d + 1) p) := by
  classical
  rw [chs_eq _ _ p le_rfl, chs_eq _ _ p le_rfl, map_sum]
  have hpos : ∀ v : ℕ → ℕ → Rp p, (∀ i, v i 0 = 0) →
      ∑ n : Fin (d + 1) → Fin p, (if Monotone n ∧ ∀ i, (n i).val < p then ∏ i, v i.val (n i).val else 0) =
      ∑ n ∈ (univ : Finset (Fin (d + 1) → Fin p)).filter (fun n => Monotone n ∧ ∀ i, 0 < (n i).val),
        ∏ i, v i.val (n i).val := by
    intro v hv
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases hM : Monotone n
    · rw [if_pos ⟨hM, fun i => (n i).isLt⟩]
      split_ifs with h
      · rfl
      · have : ∃ i, (n i).val = 0 := by
          by_contra hc
          push Not at hc
          exact h ⟨hM, fun i => Nat.pos_of_ne_zero (hc i)⟩
        obtain ⟨i, hi⟩ := this
        exact prod_eq_zero (mem_univ i) (by rw [hi, hv])
    · rw [if_neg (fun h => hM h.1), if_neg (fun h => hM h.1)]
  rw [← map_sum, hpos (fun i => uw w (d - i)) (fun i => uw_zero w _), hpos (uw w) (fun i => uw_zero w _), map_sum]
  have hp0 : 0 < p := hp.out.pos
  have hmem : ∀ n ∈ (univ : Finset (Fin (d + 1) → Fin p)).filter (fun n => Monotone n ∧ ∀ i, 0 < (n i).val),
      ∀ j, (p - (n (Fin.rev j)).val) % p = p - (n (Fin.rev j)).val := by
    intro n hn j
    simp only [mem_filter, mem_univ, true_and] at hn
    have := hn.2 (Fin.rev j)
    exact Nat.mod_eq_of_lt (by omega)
  have hto : ∀ n ∈ (univ : Finset (Fin (d + 1) → Fin p)).filter (fun n => Monotone n ∧ ∀ i, 0 < (n i).val),
      (fun j => (⟨(p - (n (Fin.rev j)).val) % p, Nat.mod_lt _ hp0⟩ : Fin p)) ∈
      (univ : Finset (Fin (d + 1) → Fin p)).filter (fun n => Monotone n ∧ ∀ i, 0 < (n i).val) := by
    intro n hn
    have h1 := hmem n hn
    simp only [mem_filter, mem_univ, true_and] at hn ⊢
    constructor
    · intro i j hij
      rw [Fin.le_def]
      simp only [h1]
      have := hn.1 (Fin.rev_le_rev.mpr hij)
      rw [Fin.le_def] at this
      omega
    · intro i
      simp only [h1]
      have := (n (Fin.rev i)).isLt
      omega
  have hinv : ∀ n ∈ (univ : Finset (Fin (d + 1) → Fin p)).filter (fun n => Monotone n ∧ ∀ i, 0 < (n i).val),
      (fun j => (⟨(p - ((fun j => (⟨(p - (n (Fin.rev j)).val) % p, Nat.mod_lt _ hp0⟩ : Fin p)) (Fin.rev j)).val) % p,
        Nat.mod_lt _ hp0⟩ : Fin p)) = n := by
    intro n hn
    have h1 := hmem n hn
    funext j
    apply Fin.ext
    have h4 := h1 (Fin.rev j)
    show (p - (p - (n (Fin.rev (Fin.rev j))).val) % p) % p = (n j).val
    rw [h4, Fin.rev_rev]
    have h5 := (n j).isLt
    have h6 : p - (p - (n j).val) = (n j).val := by omega
    rw [h6, Nat.mod_eq_of_lt h5]
  refine sum_nbij' (fun n j => (⟨(p - (n (Fin.rev j)).val) % p, Nat.mod_lt _ hp0⟩ : Fin p))
    (fun n j => (⟨(p - (n (Fin.rev j)).val) % p, Nat.mod_lt _ hp0⟩ : Fin p)) hto hto hinv hinv ?_
  intro n hn
  have h1 := hmem n hn
  rw [map_prod, ← Equiv.prod_comp Fin.revPerm]
  refine prod_congr rfl fun j _ => ?_
  simp only [h1, Fin.revPerm_apply, Fin.val_rev]
  have e : d - (d + 1 - (j.val + 1)) = j.val := by have := j.isLt; omega
  rw [e]
  exact uw_refl w _ _ (n (Fin.rev j)).isLt.le

lemma coeff_of_dvd {K k : ℕ} (hk : k < K) {f : Rp p} (h : X ^ K ∣ f) : coeff k f = 0 :=
  X_pow_dvd_iff.mp h k hk

lemma coeff_rescale_zero {k : ℕ} {f : Rp p} (h : coeff k (rescale (-1 : ZMod p) f) = 0) : coeff k f = 0 := by
  rw [coeff_rescale] at h
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  · exact h

lemma ch_final (a b : ZMod p) (r k : ℕ) (hk : k + r + 2 < p) :
    coeff k (ch (uw (wA a b)) (r + 1) p) = coeff k (ch (uw (wB a b)) (r + 1) p) := by
  have := coeff_of_dvd (p := p) (k := k) (by omega) (chAB a b r (by omega))
  rw [map_sub, sub_eq_zero] at this
  exact this

lemma chs_final (a b : ZMod p) (r k : ℕ) (hk : k + r + 2 < p) :
    coeff k (chs (uw (wA a b)) (r + 1) p) = coeff k (chs (uw (wB a b)) (r + 1) p) := by
  have h1 := star_dvd (uw (wA a b)) (uw (wB a b)) (X ^ (p - 2 - r)) r p (fun i hi => by
    funext n; simp [uw, wA, wB, Nat.ne_of_gt hi]) (fun j h1 h2 => by
      obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      exact (pow_dvd_pow X (by omega)).trans (chAB a b j (by omega)))
  rw [chs_rev, chs_rev, ← map_sub] at h1
  have h2 := coeff_rescale_zero (coeff_of_dvd (p := p) (k := k) (by omega) h1)
  rw [map_sub, sub_eq_zero] at h2
  exact h2

lemma chB_dvd (j : ℕ) (hj : j < p) : X ^ (p - 2 - j) ∣ ch (uw (wB (0 : ZMod p) 1)) (j + 1) p := by
  have h1 := chAB (p := p) 0 1 j hj
  have h0 : uw (wA (0 : ZMod p) 1) 0 = 0 := by funext n; simp [uw, wA]
  rw [ch_zero h0 (j + 1) (by omega), zero_sub, dvd_neg] at h1
  exact h1

lemma chs10_final (r k : ℕ) (hr : Odd r) (hk : k + r + 3 < p) :
    coeff k (chs (uw (w10 p r)) (r + 2) p) = 0 := by
  have h1 := star_dvd0 (uw (w10 p r)) (X ^ (p - 3 - r)) (r + 1) p (fun j h1 h2 => by
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    by_cases hj : j = r + 1
    · subst hj; exact ch10 r hr (by omega) (by omega)
    · have hcong : ch (uw (w10 p r)) (j + 1) p = ch (uw (wB 0 1)) (j + 1) p := by
        refine ch_congr (fun i hi => ?_) p
        funext n
        have : w10 p r i = wB 0 1 i := by
          unfold w10 wB
          split_ifs with h0 h1
          · rfl
          · omega
          · simp
        simp only [uw, this]
      rw [hcong]
      exact (pow_dvd_pow X (by omega)).trans (chB_dvd j (by omega)))
  rw [chs_rev] at h1
  exact coeff_rescale_zero (coeff_of_dvd (p := p) (k := k) (by omega) h1)

lemma ch10_final (r k : ℕ) (hr : Odd r) (hk : k + r + 3 < p) :
    coeff k (ch (uw (w10 p r)) (r + 2) p) = 0 :=
  coeff_of_dvd (by omega) (ch10 r hr (by omega) (by omega))

lemma ratMod_cast (q : ℚ) : ratMod p q = (q : ZMod p) := by
  rw [ratMod, Rat.cast_def, div_eq_mul_inv]

lemma ratMod_lin (a b : ℚ) (i : ℕ) (ha : a.den < p) (hb : b.den < p) :
    ratMod p (a + (i : ℚ) * b) = ratMod p a + (i : ZMod p) * ratMod p b := by
  have ha' : ((a.den : ℕ) : ZMod p) ≠ 0 := cast_ne a.den_ne_zero ha
  have hb' : ((b.den : ℕ) : ZMod p) ≠ 0 := cast_ne b.den_ne_zero hb
  simp only [ratMod_cast]
  have h1 : (((i : ℚ) * b : ℚ) : ZMod p) = (i : ZMod p) * (b : ZMod p) := by
    rw [Rat.cast_mul_of_ne_zero (by simp) hb', Rat.cast_natCast]
  have h2 : ((((i : ℚ) * b).den : ℕ) : ZMod p) ≠ 0 := by
    intro h
    have h3 := Rat.mul_den_dvd (i : ℚ) b
    rw [Rat.den_natCast, one_mul] at h3
    obtain ⟨c, hc⟩ := h3
    apply hb'
    rw [hc, Nat.cast_mul, h, zero_mul]
  rw [Rat.cast_add_of_ne_zero ha' h2, h1]

end conn

theorem final : ∀ (k r : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r),
    (∃ P : ℕ, ∀ p : ℕ, p.Prime → P < p →
        wsum p k (seq9 r) = 0 ∧ wsumStar p k (seq9 r) = 0) ∧
    (Odd r → ∃ P : ℕ, ∀ p : ℕ, p.Prime → P < p →
        wsum p k (seq10 r) = 0 ∧ wsumStar p k (seq10 r) = 0) ∧
    (∀ a b : ℚ, ∃ P : ℕ, ∀ p : ℕ, p.Prime → P < p →
        wsum p k (seqA a b r) = wsum p k (seqB a b r) ∧
        wsumStar p k (seqA a b r) = wsumStar p k (seqB a b r)) := by
  intro k r hk hr
  refine ⟨⟨k + r + 2, ?_⟩, fun hodd => ⟨k + r + 3, ?_⟩, fun a b => ⟨k + r + 2 + a.den + b.den, ?_⟩⟩
  · intro p hp hP
    haveI : Fact p.Prime := ⟨hp⟩
    have hW : ∀ i : Fin (r + 1), wB (0 : ZMod p) 1 i.val = ratMod p (seq9 r i) := by
      intro i
      unfold wB seq9
      split_ifs <;> simp [ratMod]
    have h0 : uw (wA (0 : ZMod p) 1) 0 = 0 := by funext n; simp [uw, wA]
    constructor
    · rw [wsum_eq _ _ hW, ← ch_final 0 1 r k (by omega), ch_zero h0 _ (by omega), map_zero]
    · rw [wsumStar_eq _ _ hW, ← chs_final 0 1 r k (by omega)]
      apply coeff_rescale_zero
      rw [← chs_rev, chs]
      simp [h0]
  · intro p hp hP
    haveI : Fact p.Prime := ⟨hp⟩
    have hW : ∀ i : Fin (r + 2), w10 p r i.val = ratMod p (seq10 r i) := by
      intro i
      unfold w10 seq10
      split_ifs <;> simp [ratMod]
    exact ⟨by rw [wsum_eq _ _ hW, ch10_final r k hodd hP], by rw [wsumStar_eq _ _ hW, chs10_final r k hodd hP]⟩
  · intro p hp hP
    haveI : Fact p.Prime := ⟨hp⟩
    have hA : ∀ i : Fin (r + 1), wA (ratMod p a) (ratMod p b) i.val = ratMod p (seqA a b r i) := by
      intro i
      rw [seqA, ratMod_lin a b _ (by omega) (by omega)]; rfl
    have hB : ∀ i : Fin (r + 1), wB (ratMod p a) (ratMod p b) i.val = ratMod p (seqB a b r i) := by
      intro i
      unfold wB seqB
      split_ifs
      · rfl
      · rw [ratMod_lin a b _ (by omega) (by omega)]
    exact ⟨by rw [wsum_eq _ _ hA, wsum_eq _ _ hB, ch_final _ _ r k (by omega)],
      by rw [wsumStar_eq _ _ hA, wsumStar_eq _ _ hB, chs_final _ _ r k (by omega)]⟩

end HMS

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_00844.main := HMS.final
