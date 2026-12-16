import OMAStatements.S_oeis_a328005

-- Problem: A328005: Number of distinct coefficients in functional composition of 1 + x + ... + x^(n-1) with itself.
-- Upstream: formal-conjectures statements/oeis-a328005.lean:0 (declaration OMA.S_oeis_a328005.main)
-- Credit: @Medrov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Original proof by Medrov using Codex. The definitions and conjecture are due to
-- Vladimir Reshetnikov (OEIS A328005); the Lean statement is by bear20252026.
namespace A328Gap

open Polynomial Finset

noncomputable def interval (n : ℕ) : Polynomial ℚ :=
  ∑ i ∈ range n, X ^ i

noncomputable def core (m s : ℕ) : Polynomial ℚ :=
  ∑ k ∈ range s, (interval (m + 1)) ^ (s - 1 - k) * interval (m * (k + 1))

lemma interval_coeff (n k : ℕ) : (interval n).coeff k = if k < n then 1 else 0 := by
  classical
  simp [interval, coeff_X_pow]

lemma interval_degree (n : ℕ) : (interval n).natDegree ≤ n - 1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [interval_coeff, if_neg (by omega)]

lemma interval_mirror (n : ℕ) : reflect (n - 1) (interval n) = interval n := by
  ext k
  rw [coeff_reflect]
  by_cases hk : k ≤ n - 1
  · rw [revAt_le hk, interval_coeff, interval_coeff]
    by_cases hn : n = 0
    · simp [hn]
    · rw [if_pos (by omega), if_pos (by omega)]
  · rw [revAt_eq_self_of_lt (by omega : n - 1 < k)]

lemma power_degree (m r : ℕ) :
    ((interval (m + 1)) ^ r).natDegree ≤ m * r := by
  rw [natDegree_pow, Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (by simpa using interval_degree (m + 1))

lemma power_mirror (m r : ℕ) :
    reflect (m * r) ((interval (m + 1)) ^ r) = (interval (m + 1)) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ, pow_succ, reflect_mul _ _ (power_degree m r)
      (by simpa using interval_degree (m + 1)), ih]
    simp [show reflect m (interval (m+1)) = interval (m+1) by simpa using interval_mirror (m+1)]

lemma power_reflect (m r i : ℕ) (hi : i ≤ m*r) :
    ((interval (m+1)) ^ r).coeff (m*r-i) = ((interval (m+1)) ^ r).coeff i := by
  have h := congrArg (fun p : Polynomial ℚ => p.coeff i) (power_mirror m r)
  simpa only [coeff_reflect, revAt_le hi] using h

lemma interval_difference (p : Polynomial ℚ) (n i : ℕ) :
    (p * interval n).coeff (i+1) - (p * interval n).coeff i =
      p.coeff (i+1) - (if n ≤ i+1 then p.coeff (i+1-n) else 0) := by
  have h : (p * interval n) - (p * interval n) * X = p - p * X ^ n := by
    calc
      _ = p * (interval n * (1 - X)) := by ring
      _ = _ := by rw [interval, geom_sum_mul_neg]; ring
  have hc := congrArg (fun f : Polynomial ℚ => f.coeff (i+1)) h
  simpa only [coeff_sub, coeff_mul_X, coeff_mul_X_pow'] using hc

def Rises (p : Polynomial ℚ) (d : ℕ) (v : ℚ) : Prop :=
  ∀ i : ℕ, 2*(i+1) ≤ d → p.coeff i + v ≤ p.coeff (i+1)

lemma rises_left {p : Polynomial ℚ} {d : ℕ} {v : ℚ} (h : Rises p d v) (hv : 0 ≤ v)
    {a b : ℕ} (hab : a < b) (hb : 2*b ≤ d) : p.coeff a + v ≤ p.coeff b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hs := h b (by omega)
    rcases eq_or_lt_of_le (show a ≤ b by omega) with rfl | hab'
    · exact hs
    · have he := ih hab' (by omega)
      linarith

lemma rises_cross {p : Polynomial ℚ} {d : ℕ} {v : ℚ} (h : Rises p d v) (hv : 0 ≤ v)
    (hs : ∀ i ≤ d, p.coeff (d-i) = p.coeff i)
    {a b : ℕ} (hab : a < b) (hd : a+b < d) : p.coeff a + v ≤ p.coeff b := by
  by_cases hb : 2*b ≤ d
  · exact rises_left h hv hab hb
  · rw [← hs b (by omega)]
    exact rises_left h hv (by omega) (by omega)

lemma rises_product {p : Polynomial ℚ} {d n : ℕ} {v : ℚ} (hn : 0 < n)
    (hr : Rises p d v) (hv : 0 ≤ v) (hs : ∀ i ≤ d, p.coeff (d-i) = p.coeff i)
    (hsmall : ∀ k : ℕ, k < n → 2*k ≤ d+n-1 → v ≤ p.coeff k) :
    Rises (p * interval n) (d+n-1) v := by
  intro i hi
  have he := interval_difference p n i
  by_cases hk : n ≤ i+1
  · rw [if_pos hk] at he
    have hl := rises_cross hr hv hs (a := i+1-n) (b := i+1) (by omega) (by omega)
    linarith
  · rw [if_neg hk] at he
    have hl := hsmall (i+1) (by omega) hi
    linarith

lemma power_const (m r : ℕ) : ((interval (m+1))^r).coeff 0 = 1 := by
  induction r with
  | zero => simp
  | succ r ih => simp [pow_succ, mul_coeff_zero, ih, interval_coeff]

lemma one_le_of_rises {p : Polynomial ℚ} {d : ℕ} (hr : Rises p d 0)
    (hs : ∀ i ≤ d, p.coeff (d-i) = p.coeff i) (hp : 1 ≤ p.coeff 0)
    {k : ℕ} (hk : k ≤ d) : 1 ≤ p.coeff k := by
  by_cases h : 2*k ≤ d
  · rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact hp
    · have := rises_left hr (by norm_num) hpos h
      linarith
  · rw [← hs k hk]
    rcases Nat.eq_zero_or_pos (d-k) with he | hpos
    · simpa [he] using hp
    · have := rises_left hr (by norm_num) hpos (by omega)
      linarith

lemma power_rises (m r : ℕ) : Rises ((interval (m+1))^r) (m*r) 0 := by
  induction r with
  | zero =>
    intro i hi
    omega
  | succ r ih =>
    rw [pow_succ, Nat.mul_succ, show m*r+m = m*r+(m+1)-1 by omega]
    apply rises_product (by omega) ih (by norm_num) (power_reflect m r)
    intro k hk hhalf
    by_cases hd : k ≤ m*r
    · have h := one_le_of_rises ih (power_reflect m r) (by rw [power_const]) hd
      linarith
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (power_degree m r) (by omega))]

lemma power_one_le (m r k : ℕ) (hk : k ≤ m*r) : 1 ≤ ((interval (m+1))^r).coeff k :=
  one_le_of_rises (power_rises m r) (power_reflect m r) (by rw [power_const]) hk

lemma power_nonneg (m r k : ℕ) : 0 ≤ ((interval (m+1))^r).coeff k := by
  by_cases hk : k ≤ m*r
  · have := power_one_le m r k hk
    linarith
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (power_degree m r) (by omega))]

lemma power_strict (m r : ℕ) (hr : 2 ≤ r) : Rises ((interval (m+1)) ^ r) (m*r) 1 := by
  induction r, hr using Nat.le_induction with
  | base =>
    intro i hi
    rw [pow_two]
    have he := interval_difference (interval (m+1)) (m+1) i
    rw [if_neg (by omega), interval_coeff, if_pos (by omega)] at he
    linarith
  | succ r hr ih =>
    rw [pow_succ, Nat.mul_succ, show m*r+m = m*r+(m+1)-1 by omega]
    apply rises_product (by omega) ih (by norm_num) (power_reflect m r)
    intro k hk hhalf
    exact power_one_le _ _ _ (le_trans (by omega : k ≤ m)
      (by simpa using Nat.mul_le_mul_left m (show 1 ≤ r by omega)))

lemma core_dims (m s k : ℕ) (hk : k < s) :
    m*(s-1-k) + m*(k+1) = m*s := by
  rw [← Nat.mul_add, show s-1-k+(k+1) = s by omega]

lemma core_width (m s k : ℕ) (hm : 0 < m) (hk : k < s) :
    m*(s-1-k) + (m*(k+1)-1) = m*s-1 := by
  have he := core_dims m s k hk
  have hp : 0 < m*(k+1) := Nat.mul_pos hm (by omega)
  omega

lemma core_degree (m s : ℕ) : (core m s).natDegree ≤ m*s-1 := by
  by_cases hm : m = 0
  · simp [hm, core, interval]
  apply natDegree_sum_le_of_forall_le
  intro k hk
  rw [← core_width m s k (by omega) (mem_range.mp hk)]
  exact le_trans natDegree_mul_le (add_le_add (power_degree _ _) (interval_degree _))

lemma core_reflect (m s i : ℕ) (hm : 0 < m) (hi : i ≤ m*s-1) :
    (core m s).coeff (m*s-1-i) = (core m s).coeff i := by
  simp only [core, finsetSum_coeff]
  apply sum_congr rfl
  intro k hk
  let p := ((interval (m+1)) ^ (s-1-k)) * interval (m*(k+1))
  have hs : reflect (m*s-1) p = p := by
    dsimp [p]
    rw [← core_width m s k hm (mem_range.mp hk), reflect_mul _ _ (power_degree _ _)
      (interval_degree _), power_mirror, interval_mirror]
  have he := congrArg (fun f : Polynomial ℚ => f.coeff i) hs
  simpa only [coeff_reflect, revAt_le hi, p] using he

lemma core_const (m s : ℕ) (hm : 0 < m) : (core m s).coeff 0 = s := by
  simp only [core, finsetSum_coeff, mul_coeff_zero, power_const, one_mul, interval_coeff]
  simp [Nat.mul_pos hm (Nat.succ_pos _)]

lemma core_term_rises (m s k : ℕ) (hm : 0 < m) (hk : k < s) :
    Rises ((interval (m+1))^(s-1-k) * interval (m*(k+1))) (m*s-1) 0 := by
  rw [← core_dims m s k hk]
  apply rises_product (Nat.mul_pos hm (by omega)) (power_rises _ _) (by norm_num)
    (power_reflect _ _)
  intro i hi hhalf
  exact power_nonneg _ _ _

lemma core_term_strict (m s k : ℕ) (hm : 0 < m) (hk : k < s)
    (hr : 2 ≤ s-1-k) (hw : k+1 ≤ s-1-k) :
    Rises ((interval (m+1))^(s-1-k) * interval (m*(k+1))) (m*s-1) 1 := by
  rw [← core_dims m s k hk]
  apply rises_product (Nat.mul_pos hm (by omega)) (power_strict _ _ hr) (by norm_num)
    (power_reflect _ _)
  intro i hi hhalf
  exact power_one_le _ _ _ (le_trans (Nat.le_of_lt hi) (Nat.mul_le_mul_left m hw))

lemma core_gap (m i : ℕ) (hm : 4 ≤ m) (hi : 2*(i+1) ≤ m*m-1) :
    (core m m).coeff i + 2 ≤ (core m m).coeff (i+1) := by
  let f (k : ℕ) := (interval (m+1))^(m-1-k) * interval (m*(k+1))
  have h (k : ℕ) (hk : k ∈ range m) :
      (f k).coeff i + (if k ∈ range 2 then 1 else 0) ≤ (f k).coeff (i+1) := by
    have hkm := mem_range.mp hk
    by_cases h : k ∈ range 2
    · rw [if_pos h]
      have hk2 := mem_range.mp h
      exact core_term_strict m m k (by omega) hkm (by omega) (by omega) i hi
    · rw [if_neg h]
      exact core_term_rises m m k (by omega) hkm i hi
  have H := sum_le_sum h
  have hf : (range m).filter (fun k => k ∈ range 2) = range 2 := by
    ext k
    simp only [mem_filter, mem_range]
    omega
  rw [sum_add_distrib, sum_boole, hf] at H
  simpa only [core, finsetSum_coeff, card_range, Nat.cast_ofNat, f] using H


lemma core_separation (m a b : ℕ) (hm : 4 ≤ m) (hab : a < b) (hb : 2*b ≤ m*m-1) :
    (core m m).coeff a + 2 ≤ (core m m).coeff b :=
  rises_left (fun i hi => core_gap m i hm hi) (by norm_num) hab hb

lemma core_lower (m k : ℕ) (hm : 4 ≤ m) (hk : k ≤ m*m-1) :
    (m : ℚ) ≤ (core m m).coeff k := by
  have hl (i : ℕ) (hi : 2*i ≤ m*m-1) : (m : ℚ) ≤ (core m m).coeff i := by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [core_const _ _ (by omega)]
    · have h := core_separation m 0 i hm hpos hi
      rw [core_const _ _ (by omega)] at h
      linarith
  by_cases hi : 2*k ≤ m*m-1
  · exact hl k hi
  · rw [← core_reflect m m k (by omega) hk]
    exact hl _ (by omega)

end A328Gap
namespace A328Decomposition

open Finset Polynomial A328Gap OMA.S_oeis_a328005

noncomputable def marks (m s : ℕ) : Polynomial ℚ := ∑ k ∈ range (s+1), X^(m*k)

lemma box_add (a b : ℕ) : interval (a+b) = interval a + X^a * interval b := by
  simp only [interval, sum_range_add, mul_sum, pow_add]

lemma marks_succ (m s : ℕ) : marks m (s+1) = marks m s + X^(m*(s+1)) := by
  simp [marks, sum_range_succ]

lemma marks_shift (m s : ℕ) : marks m (s+1) = X^m * marks m s + 1 := by
  unfold marks
  rw [sum_range_succ', mul_sum]
  simp [Nat.mul_add, pow_add, mul_comm]

lemma tile (m s : ℕ) : interval m * marks m s = interval (m*(s+1)) := by
  induction s with
  | zero => simp [marks, interval]
  | succ s ih =>
    rw [marks_succ,mul_add,ih,Nat.mul_succ m (s+1),box_add]
    ring

lemma core_succ (m s : ℕ) : core m (s+1) = interval (m+1) * core m s + interval (m*(s+1)) := by
  unfold core
  rw [sum_range_succ, mul_sum]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
  congr 1
  apply sum_congr rfl
  intro k hk
  have e : s-k = s-1-k+1 := by have := mem_range.mp hk; omega
  rw [e, pow_succ]
  ring

lemma geom_decomp (m s : ℕ) :
    ∑ k ∈ range (s+1), interval (m+1)^k = core m s + marks m s := by
  induction s with
  | zero => simp [core,marks]
  | succ s ih =>
    have geom : ∑ k ∈ range (s+1+1), interval (m+1)^k =
        interval (m+1) * (∑ k ∈ range (s+1), interval (m+1)^k) + 1 := by
      rw [sum_range_succ',mul_sum]
      simp [pow_succ, mul_comm]
    have hi : interval (m+1) = interval m + X^m := by simp [interval, sum_range_succ]
    rw [geom, ih, core_succ, marks_shift, ← tile m s]
    rw [hi]
    ring

lemma comp_decomp (m : ℕ) : compPoly (m+1) = core m m + marks m m := by
  convert geom_decomp m m using 1
  simp [compPoly, poly, interval, Polynomial.sum_comp]

lemma marks_coeff (m s i : ℕ) (hm : 0 < m) :
    (marks m s).coeff i = if m ∣ i ∧ i ≤ m*s then 1 else 0 := by
  classical
  simp only [marks, Polynomial.finsetSum_coeff, coeff_X_pow]
  split_ifs with h
  · obtain ⟨⟨k,hk⟩,hbound⟩ := h
    have hk' : k < s+1 := by
      rw [hk] at hbound
      exact Nat.lt_succ_of_le (le_of_mul_le_mul_left hbound hm)
    rw [Finset.sum_eq_single_of_mem k (mem_range.mpr hk')]
    · simp [hk]
    · intro j hj hjk
      have hne : i ≠ m*j := by
        intro he
        exact hjk (Nat.eq_of_mul_eq_mul_left hm (he.symm.trans hk))
      simp [hne]
  · apply sum_eq_zero
    intro k hk
    have hne : i ≠ m*k := by
      intro he
      exact h ⟨⟨k,he⟩, he ▸ Nat.mul_le_mul_left m (by have := mem_range.mp hk; omega)⟩
    simp [hne]

end A328Decomposition
namespace A328Count

open Finset Polynomial

def layer (d i : ℕ) := min i (d - 1 - i)

lemma layer_lt {d i : ℕ} (hi : i < d) : layer d i < (d + 1) / 2 := by
  unfold layer
  omega

lemma layer_self {d i : ℕ} (hi : i < (d + 1) / 2) : layer d i = i := by
  unfold layer
  omega

lemma layer_reflect {d i : ℕ} (hi : i < d) : layer d (d - 1 - i) = layer d i := by
  unfold layer
  omega

lemma layer_eq {d i j : ℕ} (hi : i < d) (hj : j < d) (h : layer d i = layer d j) :
    i = j ∨ i+j+1 = d := by
  unfold layer at h
  omega

lemma not_both {m i j : ℕ} (hm : 2 ≤ m) (h : i+j+1 = m*m) (hi : m ∣ i) : ¬m ∣ j := by
  obtain ⟨a,rfl⟩ := hi
  rintro ⟨b,rfl⟩
  have hmod := congrArg (fun v => v % m) h
  simpa [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < m by omega)] using hmod

lemma count (m : ℕ) (hm : 4 ≤ m) (p : Polynomial ℚ) (f : ℕ → ℚ)
    (hpos : ∀ i < (m*m+1)/2, 1 < f i)
    (hsep : ∀ a b, a < b → b < (m*m+1)/2 → f a + 1 < f b)
    (hc : ∀ i < m*m, p.coeff i = f (layer (m*m) i) + if m ∣ i then 1 else 0)
    (htop : p.coeff (m*m) = 1)
    (hout : ∀ i, m*m < i → p.coeff i = 0) :
    (p.support.image p.coeff).card = (m*m+1)/2 + m + 1 := by
  classical
  let d := m*m
  let h := (d+1)/2
  let g := fun k => f (layer d (m*k)) + 1
  let A := (range h).image f
  let B := (range m).image g
  have hmk (k : ℕ) (hk : k < m) : m*k < d := by
    exact Nat.mul_lt_mul_of_pos_left hk (by omega)
  have dv (i : ℕ) (hi : i < d) (hd : m ∣ i) : ¬m ∣ d-1-i :=
    not_both (by omega) (show i+(d-1-i)+1 = d by omega) hd
  have hcases : p.support.image p.coeff = insert 1 (A ∪ B) := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,his,rfl⟩ := mem_image.mp hv
      have hn := Polynomial.mem_support_iff.mp his
      by_cases hi : i < d
      · rw [hc i hi]
        by_cases hd : m ∣ i
        · obtain ⟨k,hk⟩ := hd
          have hkm : k < m := by
            by_contra! h
            exact (not_le_of_gt hi) (hk ▸ Nat.mul_le_mul_left m h)
          simp only [if_pos (show m ∣ i from ⟨k,hk⟩)]
          exact mem_insert_of_mem (mem_union_right A (mem_image.mpr ⟨k,mem_range.mpr hkm,by simp [g,hk,d]⟩))
        · simp only [if_neg hd, add_zero]
          exact mem_insert_of_mem (mem_union_left B (mem_image.mpr ⟨layer d i,mem_range.mpr (layer_lt hi),rfl⟩))
      · have he : i = d := by
          by_contra hne
          exact hn (hout i (show d < i by omega))
        rw [he, show p.coeff d = 1 from htop]
        exact mem_insert_self _ _
    · intro hv
      rcases mem_insert.mp hv with htop' | hv
      · subst v
        exact mem_image.mpr ⟨d,Polynomial.mem_support_iff.mpr (by rw [show p.coeff d = 1 from htop]; norm_num),htop⟩
      rcases mem_union.mp hv with ha | hb
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
        have hi' : i < h := mem_range.mp hi
        have hiD : i < d := by dsimp [h] at hi'; omega
        have hfi : f i ≠ 0 := by linarith [hpos i hi']
        have make (t : ℕ) (ht : t < d) (hl : layer d t = i) (hd : ¬m ∣ t) :
            f i ∈ p.support.image p.coeff := by
          have he : p.coeff t = f i := by simpa only [if_neg hd, add_zero, ← hl] using hc t ht
          exact mem_image.mpr ⟨t,Polynomial.mem_support_iff.mpr (he ▸ hfi),he⟩
        by_cases hd : m ∣ i
        · exact make (d-1-i) (by omega) ((layer_reflect hiD).trans (layer_self hi')) (dv i hiD hd)
        · exact make i hiD (layer_self hi') hd
      · obtain ⟨k,hk,rfl⟩ := mem_image.mp hb
        have hk' := hmk k (mem_range.mp hk)
        have he : p.coeff (m*k) = g k := by simpa only [if_pos (dvd_mul_right m k)] using hc (m*k) hk'
        have hg : g k ≠ 0 := by dsimp [g]; linarith [hpos _ (layer_lt hk')]
        exact mem_image.mpr ⟨m*k,Polynomial.mem_support_iff.mpr (he ▸ hg),he⟩
  have hinj : Set.InjOn f ↑(range h) := by
    intro i hi j hj he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    rcases lt_trichotomy i j with hlt|heq|hgt
    · linarith [hsep _ _ hlt hj']
    · exact heq
    · linarith [hsep _ _ hgt hi']
  have hginj : Set.InjOn g ↑(range m) := by
    intro i hi j hj he
    have hiD := hmk i (mem_range.mp hi)
    have hjD := hmk j (mem_range.mp hj)
    have e := hinj (mem_range.mpr (layer_lt hiD)) (mem_range.mpr (layer_lt hjD)) (add_right_cancel he : f (layer d (m*i)) = f (layer d (m*j)))
    rcases layer_eq hiD hjD e with hij|hij
    · exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) hij
    · exact (not_both (by omega) hij (dvd_mul_right m i) (dvd_mul_right m j)).elim
  have hdj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hvA
    obtain ⟨j,hj,he⟩ := mem_image.mp hvB
    have hjD := hmk j (mem_range.mp hj)
    have hl := layer_lt hjD
    have hi' := mem_range.mp hi
    dsimp [g] at he
    rcases lt_trichotomy i (layer d (m*j)) with hh|hh|hh
    · linarith [hsep _ _ hh hl]
    · rw [hh] at he; linarith
    · linarith [hsep _ _ hh hi']
  have h1 : (1 : ℚ) ∉ A ∪ B := by
    intro hv
    rcases mem_union.mp hv with ha|hb
    · obtain ⟨i,hi,he⟩ := mem_image.mp ha
      linarith [hpos i (mem_range.mp hi)]
    · obtain ⟨i,hi,he⟩ := mem_image.mp hb
      dsimp [g] at he
      linarith [hpos _ (layer_lt (hmk i (mem_range.mp hi)))]
  rw [hcases, card_insert_of_notMem h1, card_union_of_disjoint hdj,
      card_image_of_injOn hinj, card_image_of_injOn hginj, card_range, card_range]

end A328Count
namespace A328Formula

open Finset Polynomial A328Gap A328Count A328Decomposition OMA.S_oeis_a328005

lemma formula (n : ℕ) (hn : 5 ≤ n) : a328005 n = n^2/2+1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hm : 4 ≤ m := by omega
  have hm0 : 0 < m := by omega
  have hd : 0 < m*m := Nat.mul_pos hm0 hm0
  let p := core m m
  have hr : Rises p (m*m-1) 2 := fun i hi => core_gap m i hm hi
  have sep (i j : ℕ) (hij : i < j) (hj : j < (m*m+1)/2) : p.coeff i + 1 < p.coeff j := by
    linarith [rises_left hr (by norm_num) hij (show 2*j ≤ m*m-1 by omega)]
  have pos (i : ℕ) (hi : i < (m*m+1)/2) : 1 < p.coeff i := by
    have hz : p.coeff 0 = m := core_const m m hm0
    have hm' : (4 : ℚ) ≤ m := by exact_mod_cast hm
    rcases Nat.eq_zero_or_pos i with rfl|hh
    · linarith
    · linarith [sep _ _ hh hi]
  have sym (i : ℕ) (hi : i < m*m) : p.coeff i = p.coeff (layer (m*m) i) := by
    unfold layer
    rcases le_total i (m*m-1-i) with hl|hl
    · rw [min_eq_left hl]
    · rw [min_eq_right hl]
      exact (core_reflect m m i hm0 (by omega)).symm
  have high (i : ℕ) (hi : m*m ≤ i) : p.coeff i = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    exact lt_of_le_of_lt (core_degree m m) (by omega)
  have result := count m hm (compPoly (m+1)) p.coeff pos sep
    (fun i hi => by
      rw [comp_decomp,coeff_add,marks_coeff _ _ _ hm0]
      change p.coeff i + _ = _
      rw [sym i hi]
      simp [Nat.le_of_lt hi])
    (by
      rw [comp_decomp,coeff_add,marks_coeff _ _ _ hm0]
      change p.coeff (m*m) + _ = _
      simp [high _ (le_refl _)])
    (fun i hi => by
      rw [comp_decomp,coeff_add,marks_coeff _ _ _ hm0]
      change p.coeff i + _ = _
      simp [high i (Nat.le_of_lt hi),not_le.mpr hi])
  change ((compPoly (m+1)).support.image (compPoly (m+1)).coeff).card = _
  rw [result, show (m+1)^2 = m*m+1+2*m by ring]
  omega

end A328Formula
namespace A328Series

open OMA.S_oeis_a328005

noncomputable def horner : List ℚ → Polynomial ℚ
  | [] => 0
  | x :: xs => Polynomial.C x + Polynomial.X * horner xs

lemma horner_hit (xs : List ℚ) (r : ℚ) (hr : r ≠ 0) :
    (∃ i, (horner xs).coeff i = r) ↔ r ∈ xs := by
  induction xs with
  | nil => simp [horner, Ne.symm hr]
  | cons x xs ih =>
    rw [List.mem_cons, ← ih]
    constructor
    · rintro ⟨i, hi⟩
      cases i with
      | zero => exact Or.inl (by simpa [horner, eq_comm] using hi)
      | succ i => exact Or.inr ⟨i, by simpa [horner] using hi⟩
    · rintro (h | ⟨i, hi⟩)
      · exact ⟨0, by simpa [horner] using h.symm⟩
      · exact ⟨i+1, by simpa [horner] using hi⟩

lemma horner_values (xs : List ℚ) :
    (horner xs).support.image (horner xs).coeff = xs.toFinset.erase 0 := by
  ext r
  simp only [Finset.mem_image, Polynomial.mem_support_iff, Finset.mem_erase, List.mem_toFinset]
  constructor
  · rintro ⟨i, hi, ri⟩
    have hr : r ≠ 0 := ri ▸ hi
    exact ⟨hr, (horner_hit xs r hr).1 ⟨i, ri⟩⟩
  · rintro ⟨hr, hx⟩
    obtain ⟨i, hi⟩ := (horner_hit xs r hr).2 hx
    exact ⟨i, hi ▸ hr, hi⟩

lemma count_of_horner (n : ℕ) (xs : List ℚ) (h : compPoly n = horner xs) :
    a328005 n = (xs.toFinset.erase 0).card := by
  simpa only [a328005, h] using congrArg Finset.card (horner_values xs)

lemma value_zero : a328005 0 = 0 := by
  simp [a328005, compPoly, poly]

lemma value_one : a328005 1 = 1 := by
  rw [count_of_horner 1 [1] (by simp [compPoly, poly, horner])]
  decide

lemma value_two : a328005 2 = 2 := by
  rw [count_of_horner 2 [2,1] (by
    norm_num [compPoly, poly, horner, Finset.sum_range_succ, Polynomial.C_ofNat]
    ring)]
  decide

lemma value_three : a328005 3 = 4 := by
  rw [count_of_horner 3 [3,3,4,2,1] (by
    norm_num [compPoly, poly, horner, Finset.sum_range_succ, Polynomial.C_ofNat]
    ring)]
  decide

lemma value_four : a328005 4 = 8 := by
  rw [count_of_horner 4 [4,6,10,15,15,14,11,6,3,1] (by
    norm_num [compPoly, poly, horner, Finset.sum_range_succ, Polynomial.C_ofNat]
    ring)]
  decide

lemma series_identity (h : ∀ n, 5 ≤ n → a328005 n = n ^ 2 / 2 + 1) :
    genSeries * denSeries = numSeries := by
  have shift (k : ℕ) (hk : 5 ≤ k) : a328005 (k+2) = a328005 k + 2*k + 2 := by
    rw [h k hk, h (k+2) (by omega), show (k+2)^2 = k^2 + (2*k+2)*2 by ring,
      Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
    omega
  have recurrence (k : ℕ) (hk : 5 ≤ k) :
      (a328005 (k+4) : ℚ) - (a328005 (k+3) + (a328005 (k+3) : ℚ)) +
        (a328005 (k+1) + (a328005 (k+1) : ℚ)) - a328005 k = 0 := by
    rw [show k+4 = (k+2)+2 by omega, shift (k+2) (by omega), shift k hk,
      show k+3 = (k+1)+2 by omega, shift (k+1) (by omega)]
    push_cast
    ring
  have den : genSeries * denSeries =
      genSeries - (genSeries * PowerSeries.X ^ 1 + genSeries * PowerSeries.X ^ 1) +
        (genSeries * PowerSeries.X ^ 3 + genSeries * PowerSeries.X ^ 3) -
        genSeries * PowerSeries.X ^ 4 := by
    change genSeries * (denPoly : PowerSeries ℚ) = _
    simp [denPoly]
    ring
  rw [den]
  apply PowerSeries.ext
  intro n
  simp only [map_sub, map_add, PowerSeries.coeff_mul_X_pow', genSeries, numSeries,
    PowerSeries.coeff_mk, numPoly, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  by_cases hn : n ≤ 8
  · interval_cases n <;> norm_num [value_zero, value_one, value_two, value_three, value_four,
      h 5 (by decide), h 6 (by decide), h 7 (by decide), h 8 (by decide)]
  · have e1 : 1 ≤ n := by omega
    have e3 : 3 ≤ n := by omega
    have e4 : 4 ≤ n := by omega
    have h8 : n ≠ 8 := by omega
    have h7 : n ≠ 7 := by omega
    have h6 : n ≠ 6 := by omega
    have h4 : n ≠ 4 := by omega
    have h1 : n ≠ 1 := by omega
    simp only [e1, e3, e4, if_true, h8, h7, h6, h4, Ne.symm h1, if_false, mul_zero,
      zero_sub, neg_zero, add_zero]
    simpa only [show n-4+4 = n by omega, show n-4+3 = n-1 by omega,
      show n-4+1 = n-3 by omega] using recurrence (n-4) (by omega)

end A328Series
theorem OMA.solution : type_of% @OMA.S_oeis_a328005.main := by
  exact A328Series.series_identity A328Formula.formula
