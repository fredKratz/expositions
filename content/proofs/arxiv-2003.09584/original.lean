import OMAStatements.S_arxiv_2003_09584

/-
Crux. For every natural N and m with 1 ≤ m < 2*N, and every real δ with
0 ≤ δ ≤ 1, put r = m/(2*N). On binary samples of length 2*N, let μδ
be the product over adjacent disjoint pairs of the law that gives each
equal pair mass (1+δ)/4 and each unequal pair mass (1-δ)/4.
For the alternating word w of length m, starting with 0, the μδ-expectation
of occurrences w divided by choose (2*N) m * (1/2)^m is at most
(2*N+1) * (1-δ*r^2)^N.
-/

open Filter ProbabilityTheory MeasureTheory Polynomial
open scoped Topology BigOperators

namespace AlternatingCounterexample

private noncomputable def occurrences {q m n : ℕ}
    (pattern : Fin m → Fin q) (sample : Fin n → Fin q) : ℕ :=
  {pos : Fin m ↪o Fin n | ∀ j, sample (pos j) = pattern j}.ncard

private noncomputable def wordProbability {q n : ℕ}
    (p : Fin q → ℝ) (word : Fin n → Fin q) : ℝ :=
  ∏ i, p (word i)

private noncomputable def meanOccurrences {q m : ℕ}
    (p : Fin q → ℝ) (n : ℕ) (pattern : Fin m → Fin q) : ℝ :=
  (n.choose m : ℝ) * wordProbability p pattern

private noncomputable def firstProjection {q m n : ℕ}
    (p : Fin q → ℝ) (pattern : Fin m → Fin q) (i : Fin n) (a : Fin q) : ℝ := by
  classical
  exact ∑ j : Fin m,
    ((i.val.choose j.val * (n - 1 - i.val).choose (m - 1 - j.val) : ℕ) : ℝ) *
      ((if a = pattern j then (p (pattern j))⁻¹ else 0) - 1)

private noncomputable def relativeVariance {q m : ℕ}
    (p : Fin q → ℝ) (n : ℕ) (pattern : Fin m → Fin q) : ℝ :=
  (∑ i : Fin n, ∑ a : Fin q, p a * (firstProjection p pattern i a) ^ 2) /
    (n.choose m : ℝ) ^ 2

private noncomputable def probability {q n : ℕ}
    (p : Fin q → ℝ) (event : (Fin n → Fin q) → Prop) : ℝ := by
  classical
  exact ∑ sample ∈ (Finset.univ : Finset (Fin n → Fin q)).filter event,
    wordProbability p sample

private noncomputable def normalCDF (x : ℝ) : ℝ :=
  (gaussianReal 0 1 (Set.Iic x)).toReal

private noncomputable def fair (_ : Fin 2) : ℝ := 1/2

private def alt {m : ℕ} (j : Fin m) : Fin 2 := ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩

private def size (k : ℕ) : ℕ := k^12 * 2

private def width (k : ℕ) : ℕ := k^10 * 2

private theorem size_mono : StrictMono size := by
  intro x y h
  unfold size
  gcongr

private noncomputable def lengths : ℕ → ℕ :=
  Function.extend size width (fun _ => 1)

private theorem lengths_size (k : ℕ) : lengths (size k) = width k :=
  size_mono.injective.extend_apply _ _ _

private theorem lengths_outside {n : ℕ} (hn : n ∉ Set.range size) : lengths n = 1 := by
  classical
  unfold lengths Function.extend
  rw [dif_neg (show ¬ ∃ a, size a = n from hn)]

private theorem width_le_size (k : ℕ) : width k ≤ size k := by
  cases k with
  | zero => decide
  | succ k =>
    unfold width size
    rw [show (12 : ℕ) = 10+2 by decide, pow_add]
    have h : 1 ≤ (k+1)^2 := by exact Nat.one_le_pow _ _ (by omega)
    calc
      _ = (k+1)^10 * 1 * 2 := by rw [mul_one]
      _ ≤ _ := by gcongr

private theorem lengths_valid : ∀ᶠ n : ℕ in atTop, 1 ≤ lengths n ∧ lengths n ≤ n := by
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  by_cases h : n ∈ Set.range size
  · obtain ⟨k, rfl⟩ := h
    have hk : k ≠ 0 := by rintro rfl; simp [size] at hn
    rw [lengths_size]
    have hk' : 0 < k := Nat.pos_of_ne_zero hk
    exact ⟨by simpa only [Nat.succ_le_iff] using (show 0 < width k by unfold width; positivity),
      width_le_size _⟩
  · rw [lengths_outside h]
    exact ⟨le_rfl, hn⟩

private theorem singleton_variance (n : ℕ) :
    relativeVariance fair n (alt (m := 1)) = (n : ℝ)⁻¹ := by
  simp [relativeVariance, firstProjection, fair, alt, Fin.sum_univ_two, Fin.sum_univ_succ,
    Nat.choose_one_right]
  by_cases hn : n = 0
  · simp [hn]
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp
    ring

noncomputable def linear (a b : ℝ) : ℝ[X] := C a * X + C b

theorem coeff_linear_pow (a b : ℝ) (n k : ℕ) :
    ((linear a b)^n).coeff k = a^k * b^(n-k) * (n.choose k : ℝ) := by
  by_cases hk : k ≤ n
  · rw [linear, add_pow, Polynomial.finsetSum_coeff]
    have hterm (j : ℕ) : (C a * X)^j * C b^(n-j) * (↑(n.choose j) : ℝ[X]) =
        C (a^j * b^(n-j) * (n.choose j : ℝ)) * X^j := by
      simp only [map_mul, map_pow, mul_pow, map_natCast]
      ring
    simp only [hterm, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j hj hjk
      simp [Ne.symm hjk]
    · simp [hk]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hdeg : (linear a b).natDegree ≤ 1 := by
      unfold linear
      apply le_trans (Polynomial.natDegree_add_le _ _)
      simpa using Polynomial.natDegree_mul_le (p := C a) (q := (X : ℝ[X]))
    exact lt_of_le_of_lt (Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left n hdeg))
      (by omega)

def Bounds (u v : ℝ[X]) : Prop := ∀ j, |u.coeff j| ≤ v.coeff j

theorem bounds_mul {u v s t : ℝ[X]} (h : Bounds u v) (g : Bounds s t) :
    Bounds (u * s) (v * t) := by
  intro j
  rw [coeff_mul, coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (h _) (g _) (abs_nonneg _) ((abs_nonneg _).trans (h _))

theorem bounds_pow {u v : ℝ[X]} (h : Bounds u v) (d : ℕ) : Bounds (u^d) (v^d) := by
  induction d with
  | zero => intro j; simp [coeff_one, apply_ite abs]
  | succ d ih => simpa only [pow_succ] using bounds_mul ih h

theorem coeff_le_eval (f : ℝ[X]) (h : ∀ j, 0 ≤ f.coeff j) (j : ℕ) :
    f.coeff j ≤ f.eval 1 := by
  rw [Polynomial.eval_eq_sum_range' (n := max f.natDegree j + 1) (by omega)]
  simp only [one_pow, mul_one]
  exact Finset.single_le_sum (fun i _ => h i) (Finset.mem_range.mpr (by omega))

noncomputable def signedMass (r : ℝ) (l R : ℕ) : ℝ[X] :=
  linear (-r) (1-r)^l * linear r (1-r)^R

theorem signedMass_coeff (r : ℝ) (l R k : ℕ) :
    (signedMass r l R).coeff k =
      ∑ j ∈ Finset.range (k+1),
        ((-r)^j * (1-r)^(l-j) * (l.choose j : ℝ)) *
        (r^(k-j) * (1-r)^(R-(k-j)) * (R.choose (k-j) : ℝ)) := by
  simp [signedMass, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    coeff_linear_pow]

theorem signedMass_abs_le (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (l R d k : ℕ)
    (hl : d ≤ l) (hR : d ≤ R) :
    |(signedMass r l R).coeff k| ≤ (1 - 2*r*(1-r))^d := by
  let P := linear r (1-r)
  let M := linear (-r) (1-r)
  let Q : ℝ[X] := C ((1-r)^2) + C (r^2) * X^2
  have hM : Bounds M P := by
    intro j
    rw [← pow_one M, ← pow_one P]
    dsimp only [M, P]
    rw [coeff_linear_pow, coeff_linear_pow]
    simp only [abs_mul, abs_pow, abs_neg, abs_of_nonneg hr,
      abs_of_nonneg (sub_nonneg.mpr hr'), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] <;> exact le_rfl
  have hP : Bounds P P := by
    intro j
    rw [abs_of_nonneg]
    simpa [P, coeff_linear_pow] using
      (show 0 ≤ (P^1).coeff j by unfold P; rw [coeff_linear_pow]; positivity)
  have hQ : Bounds (M*P) Q := by
    have heq : M*P = C ((1-r)^2) - C (r^2) * X^2 := by
      dsimp [M, P, linear]
      simp only [map_neg, map_sub, map_one, map_pow]
      ring
    intro j
    rw [heq]
    simp only [Q, coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C]
    split <;> split <;> simp_all [abs_of_nonneg, abs_of_nonpos, neg_nonpos.mpr, sq_nonneg]
  have heq : signedMass r l R = (M*P)^d * (M^(l-d) * P^(R-d)) := by
    change M^l * P^R = _
    conv_lhs =>
      rw [show l = d + (l-d) by omega, show R = d + (R-d) by omega]
    rw [mul_pow, pow_add, pow_add]
    ring
  rw [heq]
  have hBD := bounds_mul (bounds_pow hQ d)
    (bounds_mul (bounds_pow hM (l-d)) (bounds_pow hP (R-d)))
  refine (hBD k).trans ((coeff_le_eval _ (fun j => (abs_nonneg _).trans (hBD j)) k).trans ?_)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Q, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X, one_pow, mul_one, P, linear]
  have hsum : (1-r)^2+r^2 = 1-2*r*(1-r) := by ring
  rw [hsum, show r + (1-r) = 1 by ring]
  simp


private noncomputable def binMass (r : ℝ) (n j : ℕ) : ℝ :=
  r^j * (1-r)^(n-j) * (n.choose j : ℝ)

private theorem binMass_nonneg (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (n j : ℕ) :
    0 ≤ binMass r n j := by unfold binMass; positivity

private theorem binMass_step (r : ℝ) (n j : ℕ) (hj : j < n) :
    ((j : ℝ)+1) * (1-r) * binMass r n (j+1) =
      ((n : ℝ)-j) * r * binMass r n j := by
  have hc : (n.choose (j+1) : ℝ) * ((j : ℝ)+1) =
      (n.choose j : ℝ) * ((n : ℝ)-j) := by
    have he := congrArg (fun x : ℕ => (x : ℝ)) (Nat.choose_succ_right_eq n j)
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hj.le] using he
  unfold binMass
  rw [show n - j = (n - (j+1)) + 1 by omega, pow_succ r j, pow_succ (1-r)]
  calc
    _ = (r^j * (1-r)^(n-(j+1)) * (1-r) * r) *
        ((n.choose (j+1) : ℝ) * ((j : ℝ)+1)) := by ring
    _ = _ := by rw [hc]; ring

private theorem binMass_mode (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) (n m : ℕ)
    (hm : m ≤ n) (hlo : (m : ℝ) ≤ ((n : ℝ)+1)*r)
    (hhi : ((n : ℝ)+1)*r ≤ (m : ℝ)+1) :
    1 ≤ ((n : ℝ)+1) * binMass r n m := by
  have hd (j : ℕ) (hj : j < n) :
      ((j : ℝ)+1)*(1-r)*(binMass r n (j+1)-binMass r n j) =
        (((n : ℝ)+1)*r - ((j : ℝ)+1))*binMass r n j := by
    linear_combination binMass_step r n j hj
  have hpos (j : ℕ) : 0 < ((j : ℝ)+1)*(1-r) := by positivity
  have hle (j : ℕ) (hj : j < m) : binMass r n j ≤ binMass r n (j+1) := by
    have hj' : (j : ℝ)+1 ≤ (m : ℝ) := by exact_mod_cast hj
    have hh := mul_nonneg (sub_nonneg.mpr (hj'.trans hlo))
      (binMass_nonneg r hr hr'.le n j)
    rw [← hd j (by omega)] at hh
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (hpos j))
  have hge (j : ℕ) (hj : m ≤ j) (hjn : j < n) :
      binMass r n (j+1) ≤ binMass r n j := by
    have hj' : (m : ℝ) ≤ j := by exact_mod_cast hj
    have hh := mul_nonpos_of_nonpos_of_nonneg
      (show ((n : ℝ)+1)*r - ((j : ℝ)+1) ≤ 0 by linarith)
      (binMass_nonneg r hr hr'.le n j)
    rw [← hd j hjn] at hh
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hh (hpos j))
  have hmax (j : ℕ) (hj : j ≤ n) : binMass r n j ≤ binMass r n m := by
    rcases le_total j m with h | h
    · have hh : MonotoneOn (binMass r n) (Set.Iic m) := by
        apply monotoneOn_of_le_succ Set.ordConnected_Iic
        intro a _ ha hb
        exact hle a (by simpa [Order.succ, Nat.succ_le_iff] using hb)
      exact hh h (Set.mem_Iic.mpr le_rfl) h
    · have hh : AntitoneOn (binMass r n) (Set.Icc m n) := by
        apply antitoneOn_of_succ_le Set.ordConnected_Icc
        intro a _ ha hb
        exact hge a ha.1 (by simpa [Order.succ, Nat.succ_le_iff] using hb.2)
      exact hh ⟨le_rfl, hm⟩ ⟨h, hj⟩ h
  have htotal : ∑ j ∈ Finset.range (n+1), binMass r n j = 1 := by
    unfold binMass
    calc
      _ = (r + (1-r))^n := by rw [add_pow]
      _ = _ := by ring
  conv_lhs => rw [← htotal]
  simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul (Finset.range (n+1))
    (binMass r n) (binMass r n m) (fun j hj => hmax j (by simpa using hj))

private theorem signedMass_factor (r : ℝ) (l R M : ℕ) :
    (signedMass r l R).coeff M =
      (r^M * (1-r)^(l+R-M)) * ∑ j : Fin (M+1),
        (-1 : ℝ)^j.val * (l.choose j.val : ℝ) * (R.choose (M-j.val) : ℝ) := by
  rw [signedMass_coeff, Fin.sum_univ_eq_sum_range
    (fun j => (-1 : ℝ)^j * (l.choose j : ℝ) * (R.choose (M-j) : ℝ)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjM : j ≤ M := by simpa using hj
  by_cases hl : j ≤ l
  · by_cases hR : M-j ≤ R
    · rw [show -r = (-1)*r by ring, mul_pow]
      have hj' : j+(M-j) = M := by omega
      have hR' : (l-j)+(R-(M-j)) = l+R-M := by omega
      calc
        _ = (r^j * r^(M-j) * ((1-r)^(l-j) * (1-r)^(R-(M-j)))) *
            ((-1 : ℝ)^j * (l.choose j : ℝ) * (R.choose (M-j) : ℝ)) := by ring
        _ = _ := by rw [← pow_add r, ← pow_add (1-r), hj', hR']
    · simp [Nat.choose_eq_zero_of_lt (show R < M-j by omega)]
  · simp [Nat.choose_eq_zero_of_lt (show l < j by omega)]

private theorem alt_sign {m : ℕ} (j : Fin m) :
    ((if (0 : Fin 2) = alt j then 2 else 0) - 1 : ℝ) = (-1)^j.val := by
  have hmod : j.val = j.val % 2 + 2 * (j.val / 2) := (Nat.mod_add_div _ _).symm
  have hpow : (-1 : ℝ)^j.val = (-1 : ℝ)^(j.val % 2) := by
    conv_lhs => rw [hmod]
    rw [pow_add, pow_mul]
    norm_num
  rw [hpow]
  by_cases h : j.val % 2 = 0
  · have hz : (0 : Fin 2) = alt j := Fin.ext (by exact h.symm)
    rw [if_pos hz, h]
    norm_num
  · have h' : j.val % 2 = 1 := by omega
    have hz : (0 : Fin 2) ≠ alt j := by
      intro he
      have := congrArg Fin.val he
      change 0 = j.val % 2 at this
      omega
    norm_num [h', hz]

private theorem variance_form (n M : ℕ) :
    relativeVariance fair n (alt (m := M+1)) =
      ∑ i : Fin n, ((∑ j : Fin (M+1),
        (-1 : ℝ)^j.val * (i.val.choose j.val : ℝ) *
          ((n-1-i.val).choose (M-j.val) : ℝ)) / (n.choose (M+1) : ℝ))^2 := by
  unfold relativeVariance
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_two]
  have h0 : firstProjection fair (alt (m := M+1)) i 0 = ∑ j : Fin (M+1),
      (-1 : ℝ)^j.val * (i.val.choose j.val : ℝ) *
          ((n-1-i.val).choose (M-j.val) : ℝ) := by
    unfold firstProjection
    apply Finset.sum_congr rfl
    intro j _
    simp only [fair, inv_div, div_one, Nat.cast_mul, Nat.add_sub_cancel]
    rw [alt_sign]
    ring
  have h1 : firstProjection fair (alt (m := M+1)) i 1 =
      -firstProjection fair (alt (m := M+1)) i 0 := by
    unfold firstProjection
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    generalize h : alt j = a
    fin_cases a <;> norm_num [fair]
  rw [h1, h0, div_pow]
  congr 1
  simp only [fair]
  ring

private theorem choose_prev (N M : ℕ) (hm : M ≤ N) :
    (N.choose M : ℝ) = ((M+1 : ℕ) : ℝ) / ((N+1 : ℕ) : ℝ) *
      ((N+1).choose (M+1) : ℝ) := by
  have hh : N.choose M * (N+1) = (N+1).choose (M+1) * (M+1) := by
    rw [Nat.choose_mul_succ_eq, Nat.choose_succ_right_eq]
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  exact_mod_cast hh.trans (Nat.mul_comm _ _)

private theorem projection_bound (N M d : ℕ) (hm : M < N)
    (i : Fin (N+1)) :
    let r : ℝ := ((M+1 : ℕ) : ℝ) / ((N+1 : ℕ) : ℝ)
    |(∑ j : Fin (M+1), (-1 : ℝ)^j.val * (i.val.choose j.val : ℝ) *
      ((N-i.val).choose (M-j.val) : ℝ)) / ((N+1).choose (M+1) : ℝ)| ≤ r ∧
    (d ≤ i.val → d ≤ N-i.val →
      |(∑ j : Fin (M+1), (-1 : ℝ)^j.val * (i.val.choose j.val : ℝ) *
        ((N-i.val).choose (M-j.val) : ℝ)) / ((N+1).choose (M+1) : ℝ)| ≤
      r * (((N : ℝ)+1) * (1-2*r*(1-r))^d)) := by
  dsimp only
  set r : ℝ := ((M+1 : ℕ) : ℝ) / ((N+1 : ℕ) : ℝ) with hrdef
  have hr : 0 < r := by rw [hrdef]; positivity
  have hr' : r < 1 := by
    rw [hrdef, div_lt_one (by positivity)]
    exact_mod_cast (show M+1 < N+1 by omega)
  have hi : i.val ≤ N := by omega
  let z := signedMass r i.val (N-i.val)
  let t := r^M * (1-r)^(N-M)
  have ht : 0 < t := by dsimp [t]; positivity
  have hcoeff := signedMass_factor r i.val (N-i.val) M
  rw [show i.val+(N-i.val) = N by omega] at hcoeff
  change z.coeff M = t * _ at hcoeff
  have hchoose : 0 < ((N+1).choose (M+1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show M+1 ≤ N+1 by omega)
  have hmass : binMass r N M = t * (r * ((N+1).choose (M+1) : ℝ)) := by
    unfold binMass
    rw [choose_prev N M hm.le]
  have hrewrite :
      |(∑ j : Fin (M+1), (-1 : ℝ)^j.val * (i.val.choose j.val : ℝ) *
        ((N-i.val).choose (M-j.val) : ℝ)) / ((N+1).choose (M+1) : ℝ)| =
      |z.coeff M| / (t * ((N+1).choose (M+1) : ℝ)) := by
    rw [hcoeff, abs_mul, abs_of_pos ht, abs_div, abs_of_pos hchoose]
    field_simp
  rw [hrewrite]
  constructor
  · let P := linear r (1-r)
    have hp (j : ℕ) : 0 ≤ (P^1).coeff j := by
      dsimp only [P]
      rw [coeff_linear_pow]
      positivity
    have hM : Bounds (linear (-r) (1-r)) P := by
      intro j
      rw [← pow_one (linear (-r) (1-r)), ← pow_one P]
      dsimp only [P]
      rw [coeff_linear_pow, coeff_linear_pow]
      simp only [abs_mul, abs_pow, abs_neg, abs_of_nonneg hr.le,
        abs_of_nonneg (sub_nonneg.mpr hr'.le), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] <;> exact le_rfl
    have hP : Bounds P P := by
      intro j
      rw [abs_of_nonneg (by simpa only [pow_one] using hp j)]
    have hh := bounds_mul (bounds_pow hM i.val) (bounds_pow hP (N-i.val)) M
    rw [← pow_add, show i.val+(N-i.val) = N by omega] at hh
    change |z.coeff M| ≤ ((linear r (1-r))^N).coeff M at hh
    rw [coeff_linear_pow] at hh
    change |z.coeff M| ≤ binMass r N M at hh
    rw [hmass] at hh
    exact (div_le_iff₀ (by positivity)).2 (by linear_combination hh)
  · intro hd₁ hd₂
    have heq : ((N : ℝ)+1)*r = (M : ℝ)+1 := by
      rw [hrdef]
      push_cast
      field_simp
    have hmode := binMass_mode r hr.le hr' N M hm.le (by linarith) (by linarith)
    rw [hmass] at hmode
    apply (div_le_iff₀ (by positivity)).2
    apply (signedMass_abs_le r hr.le hr'.le i.val (N-i.val) d M hd₁ hd₂).trans
    have hbase : 0 ≤ 1-2*r*(1-r) := by nlinarith [sq_nonneg (r-1/2)]
    calc
      _ = (1-2*r*(1-r))^d * 1 := by rw [mul_one]
      _ ≤ (1-2*r*(1-r))^d * (((N : ℝ)+1) * (t * (r * ((N+1).choose (M+1) : ℝ)))) :=
        mul_le_mul_of_nonneg_left hmode (pow_nonneg hbase _)
      _ = _ := by ring

private theorem variance_bound (N M d : ℕ) (hm : M < N) :
    let r : ℝ := ((M+1 : ℕ) : ℝ) / ((N+1 : ℕ) : ℝ)
    relativeVariance fair (N+1) (alt (m := M+1)) ≤
      2*d*r^2 + (N+1 : ℝ) * (r * (((N : ℝ)+1) * (1-2*r*(1-r))^d))^2 := by
  dsimp only
  set r : ℝ := ((M+1 : ℕ) : ℝ) / ((N+1 : ℕ) : ℝ)
  rw [variance_form]
  classical
  let edge (f : Fin (N+1) → ℕ) := Finset.univ.filter (fun i => f i < d)
  have he (f : Fin (N+1) → ℕ) (hf : Function.Injective f) :
      (∑ i : Fin (N+1), if f i < d then r^2 else 0) ≤ (d : ℝ)*r^2 := by
    have hc : (edge f).card ≤ d := by
      rw [← Finset.card_range d, ← Finset.card_image_of_injective (edge f) hf]
      apply Finset.card_le_card
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    rw [← Finset.sum_filter]
    change (∑ _ ∈ edge f, r^2) ≤ _
    simp only [Finset.sum_const, nsmul_eq_mul]
    gcongr
  have hb (i : Fin (N+1)) := projection_bound N M d hm i
  have hr : 0 ≤ r := by dsimp [r]; positivity
  let A := (r * (((N : ℝ)+1) * (1-2*r*(1-r))^d))^2
  have hA : 0 ≤ A := sq_nonneg _
  calc
    _ ≤ ∑ i : Fin (N+1), ((if i.val < d then r^2 else 0) +
          (if N-i.val < d then r^2 else 0) + A) := by
      apply Finset.sum_le_sum
      intro i _
      simp only [Nat.add_sub_cancel]
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hb i).1 2
      rw [sq_abs] at h1
      by_cases hi : i.val < d
      · simp only [if_pos hi]
        refine h1.trans ?_
        have hB : 0 ≤ (if N-i.val < d then r^2 else 0) := by split <;> positivity
        linarith
      · simp only [if_neg hi, zero_add]
        by_cases hj : N-i.val < d
        · simp only [if_pos hj]
          exact h1.trans (le_add_of_nonneg_right hA)
        · simp only [if_neg hj, zero_add]
          have h2 := pow_le_pow_left₀ (abs_nonneg _) ((hb i).2 (by omega) (by omega)) 2
          simpa only [sq_abs, A] using h2
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hleft := he Fin.val Fin.val_injective
      have hright := he (fun i => N-i.val) (by
        intro i j h
        apply Fin.ext
        have hi := i.isLt
        have hj := j.isLt
        change N-i.val = N-j.val at h
        omega)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
      dsimp [A]
      linarith

private theorem width_lt_size {k : ℕ} (hk : 2 ≤ k) : width k < size k := by
  unfold width size
  rw [show (12 : ℕ) = 10+2 by decide, pow_add]
  have ha : 0 < k^10 := by positivity
  have hb : 1 < k^2 := by
    calc
      1 < k := by omega
      _ ≤ k^2 := by simpa [pow_succ] using Nat.le_mul_of_pos_left k (by omega)
  have hh := Nat.mul_lt_mul_of_pos_left hb ha
  simpa using Nat.mul_lt_mul_of_pos_right hh (by decide : 0 < 2)

private theorem ratio {k : ℕ} (hk : 2 ≤ k) :
    (width k : ℝ) / (size k : ℝ) = ((k : ℝ)^2)⁻¹ := by
  have h : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  simp only [width, size, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp <;> ring

private theorem power_exp_bound {a : ℝ} (ha : 0 ≤ 1-a) (n : ℕ) :
    (1-a)^n ≤ Real.exp (-(n : ℝ)*a) := by
  rw [show -(n : ℝ)*a = (n : ℝ)*(-a) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ ha (Real.one_sub_le_exp_neg a) _

private theorem variance_subseq :
    Tendsto (fun k => relativeVariance fair (size k) (alt (m := width k))) atTop (𝓝 0) := by
  have hcast : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₁ := tendsto_inv_atTop_zero.comp hcast |>.const_mul (2 : ℝ)
  have h₂ := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 36).comp hcast).const_mul (18 : ℝ)
  have hlim : Tendsto (fun k : ℕ => 2*(k : ℝ)⁻¹ +
      18*((k : ℝ)^36 * Real.exp (-(k : ℝ)))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using h₁.add h₂
  apply squeeze_zero' _ _ hlim
  · exact Eventually.of_forall (fun k => by unfold relativeVariance fair; positivity)
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
    let x : ℝ := k
    have hx : 2 ≤ x := by dsimp [x]; exact_mod_cast hk
    have hx0 : 0 < x := by linarith
    have hwidth : 0 < width k := by
      have hk0 : 0 < k := by omega
      unfold width
      positivity
    have hlt := width_lt_size hk
    let N := size k - 1
    let M := width k - 1
    have hN : N+1 = size k := by dsimp [N]; omega
    have hM : M+1 = width k := by dsimp [M]; omega
    have hMN : M < N := by omega
    have hb := variance_bound N M (k^3) hMN
    dsimp only at hb
    rw [← Nat.cast_add_one, hN, hM, ratio hk] at hb
    change relativeVariance fair (size k) (alt (m := width k)) ≤
      2*(k^3 : ℕ) * (x^2)⁻¹^2 + (size k : ℝ) *
        ((x^2)⁻¹ * ((size k : ℝ) * (1-2*(x^2)⁻¹*(1-(x^2)⁻¹))^(k^3)))^2 at hb
    let r := (x^2)⁻¹
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have hrh : r ≤ 1/2 := by
      dsimp [r]
      rw [← one_div]
      apply (div_le_iff₀ (by positivity)).2
      nlinarith
    have hq : 0 ≤ 1-2*r*(1-r) := by nlinarith [sq_nonneg (r-1/2)]
    have hxr : x^3 * r = x := by dsimp [r]; field_simp
    have htail : (1-2*r*(1-r))^(k^3) ≤ Real.exp (-x) := by
      refine (power_exp_bound hq _).trans (Real.exp_le_exp.mpr ?_)
      push_cast
      change -x^3 * (2*r*(1-r)) ≤ -x
      rw [show -x^3 * (2*r*(1-r)) = -(x^3*r)*2*(1-r) by ring, hxr]
      nlinarith [mul_nonneg hx0.le (show 0 ≤ 1/2-r by linarith)]
    have hedge : 2*(k^3 : ℕ)*r^2 = 2*x⁻¹ := by
      push_cast
      change 2*x^3*(x^2)⁻¹^2 = 2*x⁻¹
      field_simp
    have hsize : (size k : ℝ) = 2*x^12 := by simp [size, x, mul_comm]
    have he : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    refine hb.trans ?_
    change 2*(k^3 : ℕ)*r^2 + (size k : ℝ) *
      (r*((size k : ℝ)*(1-2*r*(1-r))^(k^3)))^2 ≤ _
    rw [hedge]
    apply add_le_add_right
    have hprod : r*((size k : ℝ)*(1-2*r*(1-r))^(k^3)) ≤
        (size k : ℝ) * Real.exp (-x) := by
      calc
        _ ≤ 1*((size k : ℝ)*(1-2*r*(1-r))^(k^3)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left htail (by positivity)
    calc
      _ ≤ (size k : ℝ) * ((size k : ℝ) * Real.exp (-x))^2 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hprod _) (by positivity)
      _ = 8*x^36 * (Real.exp (-x))^2 := by rw [hsize]; ring
      _ ≤ 18*(x^36 * Real.exp (-x)) := by
        have hh : (Real.exp (-x))^2 ≤ Real.exp (-x) := by
          simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left he (Real.exp_pos (-x)).le
        calc
          _ ≤ 8*x^36 * Real.exp (-x) := mul_le_mul_of_nonneg_left hh (by positivity)
          _ = 8*(x^36 * Real.exp (-x)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

private theorem tendsto_of_sparse {f g : ℕ → ℝ} {a : ℝ}
    (hf : Tendsto (f ∘ size) atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 a))
    (he : ∀ n ∉ Set.range size, f n = g n) :
    Tendsto f atTop (𝓝 a) := by
  rw [tendsto_order] at hf hg ⊢
  constructor
  · intro b hb
    obtain ⟨l, hl⟩ := eventually_atTop.mp (hf.1 b hb)
    obtain ⟨r, hr⟩ := eventually_atTop.mp (hg.1 b hb)
    refine eventually_atTop.mpr ⟨max (size l) r, fun n hn => ?_⟩
    by_cases h : n ∈ Set.range size
    · obtain ⟨k, rfl⟩ := h
      exact hl k (size_mono.le_iff_le.mp ((le_max_left _ _).trans hn))
    · rw [he n h]
      exact hr n ((le_max_right _ _).trans hn)
  · intro b hb
    obtain ⟨l, hl⟩ := eventually_atTop.mp (hf.2 b hb)
    obtain ⟨r, hr⟩ := eventually_atTop.mp (hg.2 b hb)
    refine eventually_atTop.mpr ⟨max (size l) r, fun n hn => ?_⟩
    by_cases h : n ∈ Set.range size
    · obtain ⟨k, rfl⟩ := h
      exact hl k (size_mono.le_iff_le.mp ((le_max_left _ _).trans hn))
    · rw [he n h]
      exact hr n ((le_max_right _ _).trans hn)

private theorem variance_full :
    Tendsto (fun n => relativeVariance fair n (alt (m := lengths n))) atTop (𝓝 0) := by
  apply tendsto_of_sparse (g := fun n => (n : ℝ)⁻¹)
  · have he (k : ℕ) :
        relativeVariance fair (size k) (alt (m := lengths (size k))) =
        relativeVariance fair (size k) (alt (m := width k)) := by rw [lengths_size]
    exact variance_subseq.congr fun k => (he k).symm
  · exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  · intro n hn
    change relativeVariance fair n (alt (m := lengths n)) = _
    rw [lengths_outside hn, singleton_variance]

private theorem gaussian_cdf_lt_one : normalCDF 0 < 1 := by
  unfold normalCDF
  have hp : 0 < gaussianReal 0 1 (Set.Ioi 0) := by
    rw [gaussianReal_apply _ one_ne_zero]
    apply (setLIntegral_pos_iff (measurable_gaussianPDF _ _)).2
    have hsupport : Function.support (gaussianPDF 0 1) = Set.univ := by
      ext x
      simp [Function.mem_support, gaussianPDF, ENNReal.ofReal_ne_zero_iff,
        gaussianPDFReal_pos, one_ne_zero]
    simp [hsupport, Real.volume_Ioi]
  have hmass : gaussianReal 0 1 (Set.Iic 0) < 1 := by
    by_contra! h
    rw [← Set.compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _),
      measure_univ] at hp
    simpa [tsub_eq_zero_of_le h] using hp
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).2 hmass

private def pairIndex {N : ℕ} (x : Fin N × Fin 2) : Fin (N*2) :=
  ⟨2*x.1.val + x.2.val, by have h₁ := x.1.isLt; have h₂ := x.2.isLt; omega⟩

private theorem pairIndex_bijective (N : ℕ) :
    Function.Bijective (pairIndex (N := N)) := by
  constructor
  · rintro ⟨i,j⟩ ⟨i',j'⟩ h
    have hh : 2*i.val+j.val = 2*i'.val+j'.val := congrArg Fin.val h
    have hj := j.isLt
    have hj' := j'.isLt
    apply Prod.ext
    · apply Fin.ext
      change i.val = i'.val
      omega
    · apply Fin.ext
      change j.val = j'.val
      omega
  · intro i
    have hi := i.isLt
    refine ⟨(⟨i.val/2, by omega⟩, ⟨i.val%2, by omega⟩), Fin.ext ?_⟩
    change 2*(i.val/2) + i.val%2 = i.val
    omega

private noncomputable def pairEquiv (N : ℕ) : Fin N × Fin 2 ≃ Fin (N*2) :=
  Equiv.ofBijective _ (pairIndex_bijective N)

private def pack {N : ℕ} (s : Fin (N*2) → Fin 2) (i : Fin N) : Fin 2 × Fin 2 :=
  (s (pairIndex (i,0)), s (pairIndex (i,1)))

private noncomputable def packEquiv (N : ℕ) :
    (Fin (N*2) → Fin 2) ≃ (Fin N → Fin 2 × Fin 2) where
  toFun := pack
  invFun t x :=
    let ij := (pairEquiv N).symm x
    if ij.2 = 0 then (t ij.1).1 else (t ij.1).2
  left_inv := by
    intro s
    funext x
    obtain ⟨⟨i,j⟩, rfl⟩ := (pairEquiv N).surjective x
    dsimp only
    rw [Equiv.symm_apply_apply]
    fin_cases j <;> simp [pack, pairEquiv]
  right_inv := by
    intro t
    funext i
    have h0 : (pairEquiv N).symm (pairIndex (i,0)) = (i,0) :=
      (pairEquiv N).symm_apply_apply _
    have h1 : (pairEquiv N).symm (pairIndex (i,1)) = (i,1) :=
      (pairEquiv N).symm_apply_apply _
    simp [pack, h0, h1]

private theorem sum_pairs {N : ℕ} (f : Fin N → Fin 2 × Fin 2 → ℝ) :
    (∑ s : Fin (N*2) → Fin 2, ∏ i, f i (pack s i)) = ∏ i, ∑ a, f i a := by
  rw [Fintype.prod_sum]
  exact (packEquiv N).sum_comp (fun t : Fin N → Fin 2 × Fin 2 => ∏ i, f i (t i))

private theorem prod_pairs {N : ℕ} (f : Fin (N*2) → ℝ) :
    (∏ i : Fin N, f (pairIndex (i,0)) * f (pairIndex (i,1))) = ∏ i, f i := by
  rw [← (pairEquiv N).prod_comp f, Fintype.prod_prod_type]
  simp [Fin.prod_univ_two, pairEquiv]

private noncomputable def pairMass (δ : ℝ) (x : Fin 2 × Fin 2) : ℝ :=
  (if x.1 = x.2 then 1+δ else 1-δ)/4

private noncomputable def tilted {N : ℕ} (δ : ℝ) (s : Fin (N*2) → Fin 2) : ℝ :=
  ∏ i, pairMass δ (pack s i)

private theorem pairMass_nonneg (δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (x : Fin 2 × Fin 2) : 0 ≤ pairMass δ x := by
  unfold pairMass
  split <;> positivity

private theorem tilted_nonneg {N : ℕ} (δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (s : Fin (N*2) → Fin 2) : 0 ≤ tilted δ s :=
  Finset.prod_nonneg fun _ _ => pairMass_nonneg δ hδ hδ' _

private theorem tilted_zero {N : ℕ} (s : Fin (N*2) → Fin 2) :
    tilted 0 s = wordProbability fair s := by
  unfold tilted wordProbability
  rw [← prod_pairs (fun i => fair (s i))]
  apply Finset.prod_congr rfl
  intro i _
  unfold pairMass fair
  split <;> norm_num

private theorem tilted_total {N : ℕ} (δ : ℝ) :
    (∑ s : Fin (N*2) → Fin 2, tilted δ s) = 1 := by
  unfold tilted
  rw [sum_pairs]
  have hh : (∑ x, pairMass δ x) = 1 := by
    rw [Fintype.sum_prod_type]
    norm_num [Fin.sum_univ_two, pairMass]
    <;> ring
  simp [hh]

private noncomputable def req {m n : ℕ} (e : Fin m ↪o Fin n) (i : Fin n) : Option (Fin 2) :=
  if h : i ∈ Set.range e then some (alt (Classical.choose h)) else none

private theorem req_at {m n : ℕ} (e : Fin m ↪o Fin n) (j : Fin m) :
    req e (e j) = some (alt j) := by
  classical
  unfold req
  rw [dif_pos ⟨j,rfl⟩]
  congr 2
  exact e.injective (Classical.choose_spec (show e j ∈ Set.range e from ⟨j,rfl⟩))

private theorem req_some_iff {m n : ℕ} (e : Fin m ↪o Fin n) (i : Fin n) (x : Fin 2) :
    req e i = some x ↔ ∃ j, e j = i ∧ alt j = x := by
  constructor
  · intro h
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      rw [req_at] at h
      exact ⟨j,rfl,Option.some.inj h⟩
    · simp [req, hi] at h
  · rintro ⟨j,rfl,rfl⟩
    exact req_at e j

private theorem consecutive_alt {N m : ℕ} (e : Fin m ↪o Fin (N*2)) (i : Fin N)
    (j k : Fin m) (hj : e j = pairIndex (i,0)) (hk : e k = pairIndex (i,1)) :
    alt j ≠ alt k := by
  have hj' : (e j).val = 2*i.val := by simpa [pairIndex] using congrArg Fin.val hj
  have hk' : (e k).val = 2*i.val+1 := by simpa [pairIndex] using congrArg Fin.val hk
  have hjk : j < k := e.lt_iff_lt.mp (show (e j).val < (e k).val by omega)
  have hsucc : k.val = j.val+1 := by
    by_contra! h
    let mid : Fin m := ⟨j.val+1, by have := k.isLt; omega⟩
    have h₁ : (e j).val < (e mid).val := e.strictMono (show j.val < mid.val by simp [mid])
    have h₂ : (e mid).val < (e k).val := e.strictMono (show mid.val < k.val by dsimp [mid]; omega)
    omega
  intro he
  have hz : j.val % 2 = k.val % 2 := congrArg Fin.val he
  omega

private def fits (a : Option (Fin 2)) (b : Fin 2) : Prop :=
  ∀ c, a = some c → b = c

private noncomputable def half (a : Option (Fin 2)) : ℝ :=
  if a = none then 1 else 1/2

private noncomputable def discount (δ : ℝ) (a b : Option (Fin 2)) : ℝ :=
  if a ≠ none ∧ b ≠ none then 1-δ else 1

open scoped Classical in
private theorem local_mass (δ : ℝ) (a b : Option (Fin 2))
    (h : ∀ x y, a = some x → b = some y → x ≠ y) :
    (∑ s : Fin 2 × Fin 2, if fits a s.1 ∧ fits b s.2 then pairMass δ s else 0) =
      half a * half b * discount δ a b := by
  classical
  rw [Fintype.sum_prod_type]
  have hn0 (x : Fin 2) : (none : Option (Fin 2)) ≠ some x := by
    intro he
    cases he
  cases a with
  | none =>
    cases b with
    | none =>
      norm_num [Fin.sum_univ_two, fits, pairMass, half, discount, hn0, Option.some_ne_none] <;>
        ring
    | some b =>
      fin_cases b <;>
        norm_num [Fin.sum_univ_two, fits, pairMass, half, discount, hn0, Option.some_ne_none] <;>
        ring
  | some a =>
    cases b with
    | none =>
      fin_cases a <;>
        norm_num [Fin.sum_univ_two, fits, pairMass, half, discount, hn0, Option.some_ne_none] <;>
        ring
    | some b =>
      have hn := h a b rfl rfl
      fin_cases a <;> fin_cases b <;>
        first
        | exact (hn rfl).elim
        | norm_num [Fin.sum_univ_two, fits, pairMass, half, discount, hn0, Option.some_ne_none] <;>
            ring

private theorem prod_range {m n : ℕ} (e : Fin m ↪o Fin n) (a b : ℝ) :
    (∏ i : Fin n, if i ∈ Set.range e then a else b) = a^m * b^(n-m) := by
  classical
  let S := Finset.univ.image e
  have hS : ∀ i : Fin n, i ∈ S ↔ i ∈ Set.range e := by
    intro i
    simp [S, Set.mem_range]
  have hc : S.card = m := by simp [S, Finset.card_image_of_injective _ e.injective]
  have hd : (Finset.univ \ S).card = n-m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hc, Finset.card_univ, Fintype.card_fin]
  have he : (Finset.univ.filter (fun i => i ∉ S)) = Finset.univ \ S := by
    ext i
    simp
  simp only [← hS, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
    he, Finset.prod_const, hc, hd]

private theorem req_none_iff {m n : ℕ} (e : Fin m ↪o Fin n) (i : Fin n) :
    req e i = none ↔ i ∉ Set.range e := by
  classical
  unfold req
  split <;> simp_all

private noncomputable def embDiscount {N m : ℕ} (δ : ℝ) (e : Fin m ↪o Fin (N*2)) : ℝ :=
  ∏ i, discount δ (req e (pairIndex (i,0))) (req e (pairIndex (i,1)))

private theorem embedding_moment {N m : ℕ} (δ : ℝ) (e : Fin m ↪o Fin (N*2)) :
    (∑ s : Fin (N*2) → Fin 2, if ∀ j, s (e j) = alt j then tilted δ s else 0) =
      (1/2)^m * embDiscount δ e := by
  classical
  have hp (i : Fin N) : ∀ x y, req e (pairIndex (i,0)) = some x →
      req e (pairIndex (i,1)) = some y → x ≠ y := by
    intro x y hx hy
    obtain ⟨j,hj,rfl⟩ := (req_some_iff _ _ _).mp hx
    obtain ⟨k,hk,rfl⟩ := (req_some_iff _ _ _).mp hy
    exact consecutive_alt e i j k hj hk
  let f (i : Fin N) (a : Fin 2 × Fin 2) :=
    if fits (req e (pairIndex (i,0))) a.1 ∧ fits (req e (pairIndex (i,1))) a.2
      then pairMass δ a else 0
  have hs (s : Fin (N*2) → Fin 2) : (∀ j, s (e j) = alt j) ↔
      ∀ i : Fin N, fits (req e (pairIndex (i,0))) (pack s i).1 ∧
        fits (req e (pairIndex (i,1))) (pack s i).2 := by
    constructor
    · intro h i
      constructor <;> intro c hc
      · obtain ⟨j,hj,rfl⟩ := (req_some_iff _ _ _).mp hc
        simpa [pack, hj] using h j
      · obtain ⟨j,hj,rfl⟩ := (req_some_iff _ _ _).mp hc
        simpa [pack, hj] using h j
    · intro h j
      obtain ⟨⟨i,b⟩, hb⟩ := (pairIndex_bijective N).surjective (e j)
      fin_cases b
      · rw [← hb]
        exact (h i).1 (alt j) (hb ▸ req_at e j)
      · rw [← hb]
        exact (h i).2 (alt j) (hb ▸ req_at e j)
  calc
    _ = ∑ s : Fin (N*2) → Fin 2, ∏ i, f i (pack s i) := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : ∀ j, s (e j) = alt j
      · simp only [if_pos h, tilted]
        apply Finset.prod_congr rfl
        intro i _
        simp only [f, if_pos ((hs s).mp h i)]
      · rw [if_neg h]
        obtain ⟨i,hi⟩ := not_forall.mp (mt (hs s).mpr h)
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [f, if_neg hi])
    _ = _ := by
      rw [sum_pairs]
      have hf (i : Fin N) : (∑ a, f i a) =
          (half (req e (pairIndex (i,0))) * half (req e (pairIndex (i,1)))) *
            discount δ (req e (pairIndex (i,0))) (req e (pairIndex (i,1))) :=
        local_mass δ _ _ (hp i)
      simp_rw [hf]
      rw [Finset.prod_mul_distrib, embDiscount, prod_pairs (fun j => half (req e j))]
      have hh (i : Fin (N*2)) : half (req e i) =
          if i ∈ Set.range e then 1/2 else 1 := by
        by_cases hi : i ∈ Set.range e <;> simp [half, req_none_iff, hi]
      simp only [hh, prod_range, one_pow, mul_one]

private noncomputable def mask {N m : ℕ} (e : Fin m ↪o Fin (N*2)) :
    Fin (N*2) → Fin 2 := fun i => if i ∈ Set.range e then 1 else 0

private theorem mask_injective (N m : ℕ) : Function.Injective (mask (N := N) (m := m)) := by
  classical
  intro e f h
  apply OrderEmbedding.range_inj.mp
  ext x
  have hm : ∀ g : Fin m ↪o Fin (N*2), mask g x = 1 ↔ x ∈ Set.range g := by
    intro g
    by_cases hh : x ∈ Set.range g <;> simp [mask, hh]
  rw [← hm e, ← hm f, h]

private noncomputable def bern (r : ℝ) (b : Fin 2) : ℝ := if b = 1 then r else 1-r

private noncomputable def maskLocal (r δ : ℝ) (a : Fin 2 × Fin 2) : ℝ :=
  (bern r a.1 * bern r a.2) * (if a.1 = 1 ∧ a.2 = 1 then 1-δ else 1)

private theorem mask_local_nonneg {r δ : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hd : δ ≤ 1) (a : Fin 2 × Fin 2) : 0 ≤ maskLocal r δ a := by
  unfold maskLocal bern
  split <;> split <;> split <;> positivity

private theorem discounts_total {N m : ℕ} {r δ : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hd : δ ≤ 1) :
    (r^m * (1-r)^(N*2-m)) * (∑ e : Fin m ↪o Fin (N*2), embDiscount δ e) ≤
      (1-δ*r^2)^N := by
  classical
  have hmask (e : Fin m ↪o Fin (N*2)) :
      (∏ i, maskLocal r δ (pack (mask e) i)) =
        (r^m * (1-r)^(N*2-m)) * embDiscount δ e := by
    unfold maskLocal
    rw [Finset.prod_mul_distrib, embDiscount]
    have hb (i : Fin (N*2)) : bern r (mask e i) =
        if i ∈ Set.range e then r else 1-r := by
      by_cases hi : i ∈ Set.range e <;> simp [bern, mask, hi]
    have h1 (i : Fin (N*2)) : mask e i = 1 ↔ req e i ≠ none := by
      by_cases hi : i ∈ Set.range e <;> simp [mask, hi, req_none_iff]
    simp only [pack, h1, discount]
    rw [prod_pairs (fun j => bern r (mask e j))]
    simp only [hb, prod_range]
  rw [Finset.mul_sum]
  simp_rw [← hmask]
  rw [← Finset.sum_image (f := fun s : Fin (N*2) → Fin 2 => ∏ i, maskLocal r δ (pack s i))
    (mask_injective N m).injOn]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun s _ _ => Finset.prod_nonneg fun _ _ => mask_local_nonneg hr hr' hd _)).trans ?_
  rw [sum_pairs]
  have hh : (∑ a : Fin 2 × Fin 2, maskLocal r δ a) = 1-δ*r^2 := by
    rw [Fintype.sum_prod_type]
    norm_num [Fin.sum_univ_two, maskLocal, bern]
    <;> ring
  simp [hh]

private theorem occurrences_sum {N m : ℕ} (s : Fin (N*2) → Fin 2) :
    (occurrences (alt (m := m)) s : ℝ) =
      ∑ e : Fin m ↪o Fin (N*2), if ∀ j, s (e j) = alt j then (1 : ℝ) else 0 := by
  classical
  unfold occurrences
  rw [Set.ncard_eq_toFinset_card, ← Finset.sum_filter]
  have he : ({e : Fin m ↪o Fin (N*2) | ∀ j, s (e j) = alt j} : Set _).toFinset =
      Finset.univ.filter (fun e => ∀ j, s (e j) = alt j) := by
    ext e
    simp
  simp [he]

private theorem fair_mean {n m : ℕ} :
    meanOccurrences fair n (alt (m := m)) = (n.choose m : ℝ) * (1/2)^m := by
  simp [meanOccurrences, wordProbability, fair]

private theorem tilted_moment {N m : ℕ} (hm : 0 < m) (hm' : m < N*2)
    (δ : ℝ) (hd : 0 ≤ δ) (hd' : δ ≤ 1) :
    let r : ℝ := (m : ℝ) / ((N*2 : ℕ) : ℝ)
    (∑ s : Fin (N*2) → Fin 2, tilted δ s * (occurrences (alt (m := m)) s : ℝ)) ≤
      meanOccurrences fair (N*2) (alt (m := m)) * (((N*2 : ℕ) : ℝ)+1) * (1-δ*r^2)^N := by
  dsimp only
  set n := N*2
  set r : ℝ := (m : ℝ) / (n : ℝ) with he
  have hn : 0 < n := by omega
  have hr : 0 < r := by positivity
  have hr' : r < 1 := (div_lt_one (by positivity)).2 (by exact_mod_cast hm')
  have hrn : (n : ℝ) * r = (m : ℝ) := by rw [he] <;> field_simp
  have hlo : (m : ℝ) ≤ ((n : ℝ)+1)*r := by linarith
  have hhi : ((n : ℝ)+1)*r ≤ (m : ℝ)+1 := by linarith
  have hmode := binMass_mode r hr.le hr' n m hm'.le hlo hhi
  have hs : (∑ s : Fin (N*2) → Fin 2, tilted δ s * (occurrences (alt (m := m)) s : ℝ)) =
      (1/2)^m * ∑ e : Fin m ↪o Fin (N*2), embDiscount δ e := by
    simp_rw [occurrences_sum, Finset.mul_sum, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    simp_rw [embedding_moment]
  rw [hs, fair_mean]
  let D := ∑ e : Fin m ↪o Fin (N*2), embDiscount δ e
  have hD : 0 ≤ D := by
    apply Finset.sum_nonneg
    intro e _
    apply Finset.prod_nonneg
    intro i _
    unfold discount
    split <;> positivity
  have hb := discounts_total (N := N) (m := m) hr.le hr'.le hd'
  change (r^m*(1-r)^(n-m))*D ≤ _ at hb
  have h1 : D ≤ ((n : ℝ)+1) * (n.choose m : ℝ) * (1-δ*r^2)^N := by
    unfold binMass at hmode
    calc
      D = 1*D := (one_mul _).symm
      _ ≤ (((n : ℝ)+1) * (r^m * (1-r)^(n-m) * (n.choose m : ℝ))) * D :=
        mul_le_mul_of_nonneg_right hmode hD
      _ = (((n : ℝ)+1) * (n.choose m : ℝ)) * ((r^m*(1-r)^(n-m))*D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  exact (mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (1/2)^m)).trans (by apply le_of_eq; dsimp [n]; ring)

private theorem tilted_chi {N : ℕ} (δ : ℝ) :
    (∑ s : Fin (N*2) → Fin 2, (tilted δ s - tilted 0 s)^2 / tilted 0 s) =
      (1+δ^2)^N - 1 := by
  have hpos (s : Fin (N*2) → Fin 2) : 0 < tilted 0 s := by
    rw [tilted_zero]
    unfold wordProbability fair
    positivity
  have hterm (s : Fin (N*2) → Fin 2) :
      (tilted δ s - tilted 0 s)^2 / tilted 0 s =
        tilted δ s ^ 2 / tilted 0 s - 2*tilted δ s + tilted 0 s := by
    field_simp [(hpos s).ne']
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, tilted_total]
  have hh : (∑ s : Fin (N*2) → Fin 2, tilted δ s ^ 2 / tilted 0 s) = (1+δ^2)^N := by
    unfold tilted
    simp_rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
    rw [sum_pairs (fun _ a => pairMass δ a ^ 2 / pairMass 0 a)]
    have hlocal : (∑ a : Fin 2 × Fin 2, pairMass δ a ^ 2 / pairMass 0 a) = 1+δ^2 := by
      rw [Fintype.sum_prod_type]
      norm_num [Fin.sum_univ_two, pairMass]
      <;> ring
    simp [hlocal]
  rw [hh]
  ring

private theorem tilted_distance {N : ℕ} (δ : ℝ) :
    (∑ s : Fin (N*2) → Fin 2, |tilted 0 s - tilted δ s|) ≤
      Real.sqrt ((1+δ^2)^N-1) := by
  have hpos (s : Fin (N*2) → Fin 2) : 0 < tilted 0 s := by
    rw [tilted_zero]
    unfold wordProbability fair
    positivity
  let f (s : Fin (N*2) → Fin 2) := Real.sqrt (tilted 0 s)
  let g (s : Fin (N*2) → Fin 2) := |tilted 0 s - tilted δ s| / f s
  have hfg (s : Fin (N*2) → Fin 2) : f s * g s = |tilted 0 s - tilted δ s| := by
    dsimp [g]
    field_simp [show f s ≠ 0 by exact (Real.sqrt_pos.2 (hpos s)).ne']
  have hf (s : Fin (N*2) → Fin 2) : f s ^ 2 = tilted 0 s :=
    Real.sq_sqrt (hpos s).le
  have hg (s : Fin (N*2) → Fin 2) : g s ^ 2 = (tilted δ s - tilted 0 s)^2 / tilted 0 s := by
    dsimp only [g]
    rw [div_pow, hf, sq_abs]
    congr 1
    ring
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  simp_rw [hfg, hf, hg, tilted_total, tilted_chi, one_mul] at hh
  exact Real.le_sqrt_of_sq_le hh

private theorem bad_count_bound {N m : ℕ} (hm : 0 < m) (hm' : m < N*2)
    (δ : ℝ) (hd : 0 ≤ δ) (hd' : δ ≤ 1) :
    let r : ℝ := (m : ℝ) / ((N*2 : ℕ) : ℝ)
    probability fair (fun s : Fin (N*2) → Fin 2 =>
      meanOccurrences fair (N*2) (alt (m := m)) < (occurrences (alt (m := m)) s : ℝ)) ≤
      (((N*2 : ℕ) : ℝ)+1)*(1-δ*r^2)^N + Real.sqrt ((1+δ^2)^N-1) := by
  classical
  dsimp only
  let μ := meanOccurrences fair (N*2) (alt (m := m))
  have hμ : 0 < μ := by
    dsimp only [μ]
    rw [fair_mean]
    have : 0 < ((N*2).choose m : ℝ) := by exact_mod_cast Nat.choose_pos hm'.le
    positivity
  let E (s : Fin (N*2) → Fin 2) := μ < (occurrences (alt (m := m)) s : ℝ)
  let S := (Finset.univ : Finset (Fin (N*2) → Fin 2)).filter E
  change (∑ s ∈ S, wordProbability fair s) ≤ _
  have hb (s : Fin (N*2) → Fin 2) :
      tilted 0 s ≤ tilted δ s + |tilted 0 s - tilted δ s| := by
    linarith [le_abs_self (tilted 0 s - tilted δ s)]
  simp_rw [← tilted_zero]
  refine (Finset.sum_le_sum fun s _ => hb s).trans ?_
  rw [Finset.sum_add_distrib]
  apply add_le_add
  · have hstep : (∑ s ∈ S, tilted δ s) ≤
        (∑ s : Fin (N*2) → Fin 2, tilted δ s * (occurrences (alt (m := m)) s : ℝ)) / μ := by
      rw [le_div_iff₀ hμ, Finset.sum_mul]
      refine (Finset.sum_le_sum (g := fun s => tilted δ s * (occurrences (alt (m := m)) s : ℝ))
        fun s hs => ?_).trans ?_
      · change s ∈ Finset.univ.filter E at hs
        exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hs).2.le (tilted_nonneg δ hd hd' s)
      · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro s _ _
        exact mul_nonneg (tilted_nonneg δ hd hd' s) (Nat.cast_nonneg _)
    refine hstep.trans ((div_le_iff₀ hμ).2 ?_)
    exact (tilted_moment hm hm' δ hd hd').trans (by apply le_of_eq; dsimp [μ]; ring)
  · refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_).trans (tilted_distance δ)
    exact fun _ _ _ => abs_nonneg _

private theorem small_count_subseq :
    Tendsto (fun k => probability fair (fun sample : Fin (size k) → Fin 2 =>
      (occurrences (alt (m := width k)) sample : ℝ) ≤
        meanOccurrences fair (size k) (alt (m := width k)))) atTop (𝓝 1) := by
  classical
  let bad (k : ℕ) := probability fair (fun s : Fin (size k) → Fin 2 =>
    meanOccurrences fair (size k) (alt (m := width k)) < (occurrences (alt (m := width k)) s : ℝ))
  have hcast : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpow := (tendsto_inv_atTop_zero.comp hcast).pow 2
  have hexp : Tendsto (fun k : ℕ => Real.sqrt (Real.exp (((k : ℝ)^2)⁻¹)-1)) atTop (𝓝 0) := by
    have hi : Tendsto (fun k : ℕ => ((k : ℝ)^2)⁻¹) atTop (𝓝 0) := by
      simpa [Function.comp_def, inv_pow] using hpow
    have he : Tendsto (fun k : ℕ => Real.exp (((k : ℝ)^2)⁻¹)-1) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (Real.continuous_exp.continuousAt.tendsto.comp hi).sub
          (tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℕ)))
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp he
  have hmain := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 12).comp hcast).const_mul (3 : ℝ)
  have hlim : Tendsto bad atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun k => by unfold bad probability wordProbability fair; positivity)
      ?_ (by simpa [Function.comp_def] using hmain.add hexp)
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
    let x : ℝ := k
    have hx : 2 ≤ x := by dsimp [x]; exact_mod_cast hk
    have hx0 : 0 < x := by linarith
    have hpos : 0 < width k := by
      have hk0 : 0 < k := by omega
      unfold width
      positivity
    let δ := (x^7)⁻¹
    let r := (x^2)⁻¹
    have hd : 0 ≤ δ := by dsimp [δ]; positivity
    have hd' : δ ≤ 1 := by
      dsimp [δ]
      apply inv_le_one_of_one_le₀
      exact one_le_pow₀ (show 1 ≤ x by linarith)
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have hr' : r ≤ 1 := by
      dsimp [r]
      apply inv_le_one_of_one_le₀
      exact one_le_pow₀ (show 1 ≤ x by linarith)
    have hb := bad_count_bound hpos (width_lt_size hk) δ hd hd'
    dsimp only at hb
    change bad k ≤ ((size k : ℝ)+1)*(1-δ*((width k : ℝ)/(size k : ℝ))^2)^(k^12) +
      Real.sqrt ((1+δ^2)^(k^12)-1) at hb
    rw [ratio hk] at hb
    refine hb.trans (add_le_add ?_ ?_)
    · have hq : 0 ≤ 1-δ*r^2 := by nlinarith [mul_le_mul hd' (pow_le_one₀ hr hr') (sq_nonneg r) (by norm_num : (0 : ℝ) ≤ 1)]
      have htail := power_exp_bound hq (k^12)
      have heq : -(↑(k^12 : ℕ) : ℝ)*(δ*r^2) = -x := by
        push_cast
        dsimp [δ,r,x]
        field_simp
      rw [heq] at htail
      have hc : (size k : ℝ)+1 ≤ 3*x^12 := by
        have : 1 ≤ x^12 := one_le_pow₀ (show 1 ≤ x by linarith)
        simp only [size, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← show (k : ℝ) = x from rfl]
        linarith
      exact (mul_le_mul_of_nonneg_left htail (by positivity)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le)
    · apply Real.sqrt_le_sqrt
      apply sub_le_sub_right
      have heq : (↑(k^12 : ℕ) : ℝ) * δ^2 = (x^2)⁻¹ := by
        push_cast
        dsimp [δ,x]
        field_simp
      change (1 + δ ^ 2) ^ k ^ 12 ≤ Real.exp ((x^2)⁻¹)
      rw [← heq, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp (δ^2)) _
  have hgood (k : ℕ) : probability fair (fun sample : Fin (size k) → Fin 2 =>
      (occurrences (alt (m := width k)) sample : ℝ) ≤
        meanOccurrences fair (size k) (alt (m := width k))) = 1 - bad k := by
    unfold bad probability
    have ht : (∑ s : Fin (size k) → Fin 2, wordProbability fair s) = 1 := by
      simp [wordProbability, fair, ← Fintype.prod_sum, Fin.sum_univ_two]
    rw [← ht, ← Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Fin (size k) → Fin 2)))
      (p := fun s => meanOccurrences fair (size k) (alt (m := width k)) < (occurrences (alt (m := width k)) s : ℝ))]
    simp only [not_lt]
    ring
  exact (show Tendsto (fun k => 1 - bad k) atTop (𝓝 1) by
    simpa using tendsto_const_nhds.sub hlim).congr fun k => (hgood k).symm

private theorem mass_univ (n : ℕ) :
    (∑ sample : Fin n → Fin 2, wordProbability fair sample) = 1 := by
  simp [wordProbability, fair, ← Fintype.prod_sum, Fin.sum_univ_two]

private theorem probability_mono {n : ℕ} {E F : (Fin n → Fin 2) → Prop}
    (h : ∀ s, E s → F s) : probability fair E ≤ probability fair F := by
  classical
  unfold probability
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.subset_iff] using h
  · intro i _ _
    simp [wordProbability, fair]

private theorem probability_le_one {n : ℕ} (E : (Fin n → Fin 2) → Prop) :
    probability fair E ≤ 1 := by
  simpa [probability, mass_univ] using probability_mono (F := fun _ => True) (E := E) (by simp)

private theorem standardized_subseq :
    Tendsto (fun k => probability fair (fun sample : Fin (size k) → Fin 2 =>
      ((occurrences (alt (m := width k)) sample : ℝ) /
        meanOccurrences fair (size k) (alt (m := width k)) - 1) /
        Real.sqrt (relativeVariance fair (size k) (alt (m := width k))) ≤ 0))
      atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le small_count_subseq tendsto_const_nhds
    (fun k => probability_mono ?_) (fun k => probability_le_one _)
  intro s hs
  apply div_nonpos_of_nonpos_of_nonneg _ (Real.sqrt_nonneg _)
  apply sub_nonpos.mpr
  by_cases h : meanOccurrences fair (size k) (alt (m := width k)) = 0
  · simp [h]
  · have hpos : 0 < meanOccurrences fair (size k) (alt (m := width k)) :=
      lt_of_le_of_ne (by unfold meanOccurrences wordProbability fair; positivity) (Ne.symm h)
    exact (div_le_iff₀ hpos).2 (by simpa using hs)

end AlternatingCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2003_09584.main) := by
  intro h
  open AlternatingCounterexample in
  have h' := h 2 fair (by decide) (fun _ => by norm_num [fair])
    (by norm_num [Fin.sum_univ_two, fair]) lengths (fun _ => alt) lengths_valid
  have hf := h'.1 AlternatingCounterexample.variance_full 0
  have hg := hf.comp AlternatingCounterexample.size_mono.tendsto_atTop
  have hlim := AlternatingCounterexample.standardized_subseq
  open AlternatingCounterexample in
  have hsame : Tendsto (fun k => probability fair (fun sample : Fin (size k) → Fin 2 =>
      ((occurrences (alt (m := lengths (size k))) sample : ℝ) /
        meanOccurrences fair (size k) (alt (m := lengths (size k))) - 1) /
        Real.sqrt (relativeVariance fair (size k) (alt (m := lengths (size k)))) ≤ 0))
      atTop (𝓝 (normalCDF 0)) := hg
  exact (ne_of_lt AlternatingCounterexample.gaussian_cdf_lt_one)
    (tendsto_nhds_unique (hsame.congr fun k => by rw [AlternatingCounterexample.lengths_size]) hlim)
