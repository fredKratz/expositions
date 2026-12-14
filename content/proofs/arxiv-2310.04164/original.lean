import OMAStatements.S_arxiv_2310_04164

/-
Function-field LCM asymptotic of Entin and Landsberg.

Write R = F[T], K = F(T), q = |F|, and d = deg_X f. In the nested
polynomial type the inner indeterminate is T. The top-level steps are
small_estimate, main_equiv_count and collision_limit. The last of these
uses carlitz_pair, pairfield_sparse and dependent_cutoff.

1. Equal values on the monic inputs.
Outside a set of negligible weight, fibres are translates of the group
fixing f. Use the degree of a difference of powers to restrict the degree
of a translation. A translation that does not preserve f gives a nonzero
polynomial equation for the original input.
-/

namespace LCResearch
open Polynomial Filter Finset UniqueFactorizationMonoid
open scoped Topology Classical
noncomputable section

variable {F : Type} [Field F] {n : ℕ} {f : F[X][X]}

def box (F : Type) [Field F] [Fintype F] (n : ℕ) : Finset F[X] :=
  univ.image fun c : Fin n → F => ((degreeLTEquiv F n).symm c).val

def inputs (F : Type) [Field F] [Fintype F] (n : ℕ) : Finset F[X] :=
  (box F n).image fun u => X ^ n + u

lemma mem_box [Fintype F] {u : F[X]} : u ∈ box F n ↔ u.degree < n := by
  constructor
  · intro h
    obtain ⟨c, _, rfl⟩ := mem_image.mp h
    exact mem_degreeLT.mp (Subtype.property _)
  · intro h
    let v : degreeLT F n := ⟨u, mem_degreeLT.mpr h⟩
    exact mem_image.mpr ⟨degreeLTEquiv F n v, mem_univ _, by simp [v]⟩

lemma card_box [Fintype F] : (box F n).card = Fintype.card F ^ n := by
  unfold box
  rw [card_image_of_injective _ (fun _ _ h =>
    (degreeLTEquiv F n).symm.injective (Subtype.ext h))]
  simp

lemma mem_inputs [Fintype F] {u : F[X]} :
    u ∈ inputs F n ↔ u.Monic ∧ u.natDegree = n := by
  constructor
  · intro h
    obtain ⟨v, hv, rfl⟩ := mem_image.mp h
    have hd := mem_box.mp hv
    exact ⟨monic_X_pow_add hd, natDegree_eq_of_degree_eq_some
      ((degree_add_eq_left_of_degree_lt (by simpa using hd)).trans (degree_X_pow _))⟩
  · rintro ⟨hu, hn⟩
    refine mem_image.mpr ⟨u - X ^ n, mem_box.mpr ?_, add_sub_cancel _ _⟩
    have hd : u.degree = ↑n := (degree_eq_natDegree hu.ne_zero).trans (by rw [hn])
    exact (degree_sub_lt_left (hd.trans (degree_X_pow n).symm) hu.ne_zero
      (hu.trans (monic_X_pow n).symm)).trans_eq hd

lemma card_inputs [Fintype F] : (inputs F n).card = Fintype.card F ^ n := by
  rw [inputs, card_image_of_injective _ (add_right_injective _), card_box]

lemma eval_ne_zero (hirr : Irreducible f) (hd : 2 ≤ f.natDegree) (u : F[X]) :
    f.eval u ≠ 0 := by
  intro h
  have ha := (irreducible_X_sub_C u).associated_of_dvd hirr (dvd_iff_isRoot.mpr h)
  have hn := natDegree_le_of_dvd ha.dvd' (X_sub_C_ne_zero u)
  rw [natDegree_X_sub_C] at hn
  omega

def symmetries (f : F[X][X]) : Finset F[X] :=
  (f - C (f.eval 0)).roots.toFinset.filter fun g => f.comp (X + C g) = f

lemma mem_symmetries (hd : 0 < f.natDegree) {g : F[X]} :
    g ∈ symmetries f ↔ f.comp (X + C g) = f := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  have hz : f - C (f.eval 0) ≠ 0 := by
    intro he
    have hj := congrArg natDegree he
    rw [natDegree_sub_C, natDegree_zero] at hj
    omega
  have hh := congrArg (eval 0) h
  rw [Multiset.mem_toFinset, mem_roots hz, IsRoot, eval_sub, eval_C, sub_eq_zero]
  simpa using hh

lemma symmetries_card (f : F[X][X]) : (symmetries f).card ≤ f.natDegree := by
  refine (card_filter_le _ _).trans ((Multiset.toFinset_card_le _).trans ?_)
  exact (card_roots' _).trans (le_of_eq natDegree_sub_C)

lemma symmetries_pos (hd : 0 < f.natDegree) : 0 < (symmetries f).card :=
  card_pos.mpr ⟨0, (mem_symmetries hd).mpr (by simp)⟩

lemma symmetry_eval (g u : F[X]) (hg : g ∈ symmetries f) :
    f.eval (u + g) = f.eval u := by
  have he := congrArg (eval u) (mem_filter.mp hg).2
  simpa using he

def height (f : F[X][X]) : ℕ :=
  (range (f.natDegree + 1)).sup fun i => (f.coeff i).natDegree

lemma coeff_le_height (f : F[X][X]) {i : ℕ} (hi : i ≤ f.natDegree) :
    (f.coeff i).natDegree ≤ height f :=
  le_sup (f := fun i => (f.coeff i).natDegree) (mem_range.mpr (Nat.lt_succ_of_le hi))

def lower (f : F[X][X]) (u : F[X]) : F[X] :=
  ∑ i ∈ range f.natDegree, f.coeff i * u ^ i

lemma eval_leading (f : F[X][X]) (u : F[X]) :
    f.eval u = lower f u + f.leadingCoeff * u ^ f.natDegree := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow, sum_range_succ]
  simp [lower, eval_finsetSum]

lemma lower_deg (f : F[X][X]) (u : F[X]) :
    (lower f u).natDegree ≤ height f + (f.natDegree - 1) * u.natDegree := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hh := mem_range.mp hi
  refine (natDegree_mul_le).trans ?_
  rw [natDegree_pow]
  exact Nat.add_le_add (coeff_le_height _ hh.le) (Nat.mul_le_mul_right _ (by omega))

lemma eval_deg (hd : 0 < f.natDegree) {u : F[X]} (hu : height f < u.natDegree) :
    (f.eval u).natDegree = f.leadingCoeff.natDegree + f.natDegree * u.natDegree := by
  have hz : u ≠ 0 := by rintro rfl; simp at hu
  have hf : f ≠ 0 := by rintro rfl; simp at hd
  have he := natDegree_mul (leadingCoeff_ne_zero.mpr hf) (pow_ne_zero f.natDegree hz)
  rw [natDegree_pow] at he
  rw [eval_leading, natDegree_add_eq_right_of_natDegree_lt, he]
  rw [he]
  apply (lower_deg _ _).trans_lt
  rw [Nat.sub_mul, one_mul]
  have hp : u.natDegree ≤ f.natDegree * u.natDegree := Nat.le_mul_of_pos_left _ hd
  omega

lemma pow_diff_deg {d : ℕ} (hd : 0 < d) {v g : F[X]} (hg : g ≠ 0)
    (hv : g.natDegree < v.natDegree) :
    d * g.natDegree ≤ ((v + g) ^ d - v ^ d).natDegree := by
  let term (i : ℕ) : F[X] := v ^ i * g ^ (d - i) * d.choose i
  have hsum : (v + g) ^ d - v ^ d = ∑ i ∈ range d, term i := by
    rw [add_pow, sum_range_succ]
    simp [term]
  have hval (i : ℕ) (hi : i < d) (hz : term i ≠ 0) :
      (term i).natDegree = d * g.natDegree + i * (v.natDegree - g.natDegree) := by
    have hvz : v ≠ 0 := by rintro rfl; simp at hv
    have hc : (d.choose i : F[X]) ≠ 0 := by
      intro h
      exact hz (by simp [term, h])
    unfold term
    rw [natDegree_mul (mul_ne_zero (pow_ne_zero _ hvz) (pow_ne_zero _ hg)) hc,
      natDegree_natCast, add_zero, natDegree_mul (pow_ne_zero _ hvz) (pow_ne_zero _ hg),
      natDegree_pow, natDegree_pow, Nat.sub_mul, Nat.mul_sub]
    have h1 := Nat.mul_le_mul_right g.natDegree hi.le
    have h2 := Nat.mul_le_mul_left i hv.le
    omega
  rw [hsum, natDegree_sum_eq_of_disjoint]
  · have h := le_sup (s := range d) (f := fun i => (term i).natDegree) (mem_range.mpr hd)
    simpa [term, natDegree_pow] using h
  · intro i hi j hj hij
    change (term i).natDegree ≠ (term j).natDegree
    rw [hval _ (mem_range.mp hi.1) hi.2, hval _ (mem_range.mp hj.1) hj.2]
    exact fun e => hij (Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hv) (Nat.add_left_cancel e))

lemma equal_values_deg (hd : 0 < f.natDegree) {u v : F[X]}
    (hu : u.Monic) (hv : v.Monic) (hn : u.natDegree = v.natDegree)
    (hne : u ≠ v) (he : f.eval u = f.eval v) :
    f.natDegree * (u - v).natDegree ≤ height f + (f.natDegree - 1) * v.natDegree := by
  have hf : f ≠ 0 := by rintro rfl; simp at hd
  have hgt : (u - v).natDegree < v.natDegree := by
    rw [natDegree_lt_iff_degree_lt (sub_ne_zero.mpr hne)]
    have ha := (degree_eq_natDegree hu.ne_zero).trans (congrArg Nat.cast hn)
    exact (degree_sub_lt_left (ha.trans (degree_eq_natDegree hv.ne_zero).symm) hu.ne_zero
      (hu.trans hv.symm)).trans_eq ha
  have h1 := pow_diff_deg hd (sub_ne_zero.mpr hne) hgt
  rw [add_sub_cancel] at h1
  have h2 : f.leadingCoeff * (u ^ f.natDegree - v ^ f.natDegree) = lower f v - lower f u := by
    rw [eval_leading, eval_leading] at he
    rw [mul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rwa [add_comm] at he)
  by_cases hz : u ^ f.natDegree - v ^ f.natDegree = 0
  · rw [hz, natDegree_zero] at h1
    exact h1.trans (Nat.zero_le _)
  have h3 := congrArg natDegree h2
  rw [natDegree_mul (leadingCoeff_ne_zero.mpr hf) hz] at h3
  refine h1.trans ((Nat.le_add_left _ _).trans (h3.le.trans ?_))
  exact (natDegree_sub_le _ _).trans (max_le (lower_deg _ _) (by simpa only [hn] using lower_deg f u))

variable [Fintype F]

def values (f : F[X][X]) (n : ℕ) : Finset F[X] :=
  (inputs F n).image fun u => f.eval u

def exceptional (f : F[X][X]) (r : ℕ) : Finset F[X] :=
  (box F r).biUnion fun g => (f.comp (X + C g) - f).roots.toFinset

lemma card_exceptional (f : F[X][X]) (r : ℕ) :
    (exceptional f r).card ≤ Fintype.card F ^ r * f.natDegree := by
  refine card_biUnion_le.trans ?_
  rw [← card_box, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun g _ => (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
  exact (natDegree_sub_le _ _).trans (by simp [natDegree_comp])

lemma eventual_equal (hd : 0 < f.natDegree) {r : ℕ}
    (hr : height f + (f.natDegree - 1) * n < f.natDegree * r)
    {u v : F[X]} (hu : u ∈ inputs F n) (hv : v ∈ inputs F n) (he : f.eval u = f.eval v)
    (hx : v ∉ exceptional f r) : u - v ∈ symmetries f := by
  rw [mem_symmetries hd]
  by_contra hc
  have hne : u ≠ v := by rintro rfl; simp at hc
  obtain ⟨hmu, hnu⟩ := mem_inputs.mp hu
  obtain ⟨hmv, hnv⟩ := mem_inputs.mp hv
  have ht := equal_values_deg hd hmu hmv (hnu.trans hnv.symm) hne he
  rw [hnv] at ht
  have hg : (u - v).natDegree < r :=
    Nat.lt_of_mul_lt_mul_left (ht.trans_lt hr)
  apply hx
  refine mem_biUnion.mpr ⟨u - v, mem_box.mpr ((natDegree_lt_iff_degree_lt
    (sub_ne_zero.mpr hne)).mp hg), ?_⟩
  rw [Multiset.mem_toFinset, mem_roots (sub_ne_zero.mpr hc), IsRoot]
  simp [he]

lemma card_fiber_le (hd : 0 < f.natDegree) (n : ℕ) (w : F[X]) :
    ((inputs F n).filter fun u => f.eval u = w).card ≤ f.natDegree := by
  have ha : f - C w ≠ 0 := by
    intro he
    have hj := congrArg natDegree he
    rw [natDegree_sub_C, natDegree_zero] at hj
    omega
  have hsub : ((inputs F n).filter fun u => f.eval u = w) ⊆ (f - C w).roots.toFinset := by
    intro u hu
    rw [Multiset.mem_toFinset, mem_roots ha, IsRoot]
    simp [(mem_filter.mp hu).2]
  exact (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (le_of_eq natDegree_sub_C)))

lemma card_fiber_ge
    (hs : ∀ g ∈ symmetries f, g.degree < n)
    {w : F[X]} (hw : w ∈ values f n) :
    (symmetries f).card ≤ ((inputs F n).filter fun u => f.eval u = w).card := by
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hw
  refine card_le_card_of_injOn (fun g => u + g) ?_ (add_right_injective u).injOn
  intro g hg
  refine mem_filter.mpr ⟨?_, symmetry_eval g u hg⟩
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
  dsimp
  rw [add_assoc]
  exact mem_image.mpr ⟨v + g, mem_box.mpr ((degree_add_le _ _).trans_lt
    (max_lt (mem_box.mp hv) (hs g hg))), rfl⟩

lemma card_fiber_le_good (hd : 0 < f.natDegree) {r : ℕ}
    (hr : height f + (f.natDegree - 1) * n < f.natDegree * r)
    {v : F[X]} (hv : v ∈ inputs F n) (hx : v ∉ exceptional f r) :
    ((inputs F n).filter fun u => f.eval u = f.eval v).card ≤ (symmetries f).card := by
  refine card_le_card_of_injOn (fun u => u - v) ?_ (fun _ _ _ _ h => sub_left_inj.mp h)
  intro u hu
  exact eventual_equal hd hr (mem_filter.mp hu).1 hv (mem_filter.mp hu).2 hx

omit [Fintype F] in
lemma symmetries_small (f : F[X][X]) :
    ∀ᶠ n : ℕ in atTop, ∀ g ∈ symmetries f, g.degree < n := by
  filter_upwards [eventually_gt_atTop ((symmetries f).sup natDegree)] with n hn g hg
  exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr ((le_sup hg).trans_lt hn))

lemma weighted_lower (hs : ∀ g ∈ symmetries f, g.degree < n) (w : F[X] → ℕ) :
    (symmetries f).card * (∑ z ∈ values f n, w z) ≤ ∑ u ∈ inputs F n, w (f.eval u) := by
  rw [mul_sum, ← sum_fiberwise_of_maps_to' (g := fun u => f.eval u) (t := values f n)
    (fun _ hu => mem_image_of_mem _ hu) w]
  refine sum_le_sum fun z hz => ?_
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_fiber_ge hs hz)

lemma weighted_upper (hd : 0 < f.natDegree) {r : ℕ}
    (hr : height f + (f.natDegree - 1) * n < f.natDegree * r)
    (w : F[X] → ℕ) {B : ℕ} (hw : ∀ u ∈ inputs F n, w (f.eval u) ≤ B) :
    ∑ u ∈ inputs F n, w (f.eval u) ≤
    (symmetries f).card * (∑ z ∈ values f n, w z) +
      Fintype.card F ^ r * f.natDegree * B := by
  let s := inputs F n \ exceptional f r
  have hs : s ⊆ inputs F n := sdiff_subset
  rw [← sum_sdiff hs, add_comm (∑ u ∈ inputs F n \ s, w (f.eval u)), mul_sum]
  apply Nat.add_le_add
  · rw [← sum_fiberwise_of_maps_to' (g := fun u => f.eval u) (t := values f n)
      (fun _ hu => mem_image_of_mem _ (hs hu)) w]
    refine sum_le_sum fun z hz => ?_
    rw [sum_const, smul_eq_mul]
    apply Nat.mul_le_mul_right
    by_cases h : (s.filter fun u => f.eval u = z).Nonempty
    · obtain ⟨u, hu⟩ := h
      obtain ⟨h1, rfl⟩ := mem_filter.mp hu
      exact (card_le_card (filter_subset_filter _ hs)).trans
        (card_fiber_le_good hd hr (hs h1) (mem_sdiff.mp h1).2)
    · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
      exact Nat.zero_le _
  · have hh : inputs F n \ s ⊆ exceptional f r := by
      intro u hu
      obtain ⟨hu, hnu⟩ := mem_sdiff.mp hu
      exact by_contra fun h => hnu (mem_sdiff.mpr ⟨hu, h⟩)
    exact (sum_le_card_nsmul _ _ _ (fun u hu => hw u (mem_sdiff.mp hu).1)).trans
      (Nat.mul_le_mul_right B ((card_le_card hh).trans (card_exceptional f r)))

lemma weighted_bound (hd : 0 < f.natDegree) (k : ℕ)
    (w : ℕ → F[X] → ℕ) (B : ℕ → ℕ)
    (hw : ∀ᶠ n in atTop, ∀ u ∈ inputs F n, w n (f.eval u) ≤ B n) :
    ∀ᶠ n in atTop,
    (symmetries f).card * (∑ z ∈ values f n, w n z) ≤ (∑ u ∈ inputs F n, w n (f.eval u)) ∧
    (∑ u ∈ inputs F n, w n (f.eval u)) ≤ (symmetries f).card * (∑ z ∈ values f n, w n z)
      + Fintype.card F ^ (n - k) * f.natDegree * B n := by
  filter_upwards [eventually_gt_atTop (height f + f.natDegree * k),
    symmetries_small f, hw] with n hn hs hb
  refine ⟨weighted_lower hs _, weighted_upper hd ?_ _ hb⟩
  rw [Nat.sub_mul, one_mul, Nat.mul_sub]
  have h := Nat.le_mul_of_pos_left n hd
  omega

lemma weighted_limit (hd : 0 < f.natDegree) (w : ℕ → F[X] → ℕ) (C : ℕ)
    (hw : ∀ᶠ n in atTop, ∀ u ∈ inputs F n, w n (f.eval u) ≤ C * n) :
    Tendsto (fun n : ℕ =>
      (((∑ u ∈ inputs F n, w n (f.eval u)) : ℕ) : ℝ) / (n * (Fintype.card F : ℝ) ^ n)
      - (symmetries f).card * (((∑ z ∈ values f n, w n z) : ℕ) : ℝ) /
        (n * (Fintype.card F : ℝ) ^ n)) atTop (𝓝 0) := by
  have hq : 1 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hq0 : 0 < (Fintype.card F : ℝ) := by linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((f.natDegree : ℝ) * C / ε) hq
  have hk' := (div_lt_iff₀ hε).mp hk
  filter_upwards [eventually_gt_atTop k, weighted_bound hd k w (fun n => C * n) hw]
    with n hn hh
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hden : 0 < (n : ℝ) * (Fintype.card F : ℝ) ^ n := by positivity
  have hA := (Nat.cast_le (α := ℝ)).mpr hh.1
  have hB := (Nat.cast_le (α := ℝ)).mpr hh.2
  push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at hA hB
  rw [Real.dist_eq, sub_zero, ← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hA)
    hden.le), div_lt_iff₀ hden]
  apply lt_of_le_of_lt (sub_le_iff_le_add.mpr (hB.trans_eq (add_comm _ _)))
  calc
    _ = ((f.natDegree : ℝ) * C) * (n * (Fintype.card F : ℝ) ^ (n - k)) := by ring
    _ < ((Fintype.card F : ℝ) ^ k * ε) * (n * (Fintype.card F : ℝ) ^ (n - k)) :=
      mul_lt_mul_of_pos_right hk' (by positivity)
    _ = _ := by
      rw [show (Fintype.card F : ℝ) ^ n =
        (Fintype.card F : ℝ) ^ k * (Fintype.card F : ℝ) ^ (n - k) by
          rw [← pow_add, Nat.add_sub_of_le hn.le]]
      ring

end
end LCResearch

/-
2. Degree accounting.
The LCM takes the maximum of each prime exponent. Restore the excess
at primes of degree greater than n+b shared by distinct values. The
contribution from smaller primes to the LCM itself is negligible.
-/

namespace LCResearch
open Polynomial Finset UniqueFactorizationMonoid Filter
open scoped Classical Topology
noncomputable section

variable {F : Type} [Field F]

def ord {A : Type} [CommMonoidWithZero A] [NormalizationMonoid A]
    [UniqueFactorizationMonoid A] [DecidableEq A] (p z : A) : ℕ := (normalizedFactors z).count p

section
variable {A : Type} [CommMonoidWithZero A] [NormalizationMonoid A]
    [UniqueFactorizationMonoid A] [DecidableEq A] {p x y : A}

lemma ord_pos : 0 < ord p x ↔ p ∈ normalizedFactors x := Multiset.count_pos

lemma ord_mul (hx : x ≠ 0) (hy : y ≠ 0) (p : A) :
    ord p (x * y) = ord p x + ord p y := by
  rw [ord, normalizedFactors_mul hx hy, Multiset.count_add]
  rfl

lemma ord_le_dvd (hp : Irreducible p) (hn : normalize p = p) (hx : x ≠ 0) {i : ℕ} :
    i ≤ ord p x ↔ p ^ i ∣ x := by
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hp hx, hn]
  simp [ord]

lemma ord_le_of_dvd (h : x ∣ y) (hy : y ≠ 0) (p : A) : ord p x ≤ ord p y :=
  Multiset.count_le_of_le p ((dvd_iff_normalizedFactors_le_normalizedFactors
    (ne_zero_of_dvd_ne_zero hy h) hy).mp h)

lemma ord_eq_zero (h : ¬ p ∣ x) : ord p x = 0 :=
  Nat.eq_zero_of_not_pos fun he => h (dvd_of_mem_normalizedFactors (ord_pos.mp he))

end

def goodPrime (p : F[X]) : Prop := Irreducible p ∧ normalize p = p

lemma ord_deg_le (p z : F[X]) : ord p z * p.natDegree ≤ z.natDegree := by
  by_cases h : 0 < ord p z
  · have hm := ord_pos.mp h
    have hz : z ≠ 0 := by rintro rfl; simp at hm
    obtain ⟨hi, hn, _⟩ := (mem_normalizedFactors_iff' hz).mp hm
    rw [← natDegree_pow]
    exact natDegree_le_of_dvd ((ord_le_dvd hi hn hz).mp le_rfl) hz
  · simp [Nat.eq_zero_of_not_pos h]

lemma sum_ord_deg {z : F[X]} (s : Finset F[X])
    (h : ∀ p ∈ normalizedFactors z, p ∈ s) :
    ∑ p ∈ s, ord p z * p.natDegree = z.natDegree := by
  by_cases hz : z = 0
  · simp [hz, ord]
  have hs : (normalizedFactors z).toFinset ⊆ s := fun p hp => h p (Multiset.mem_toFinset.mp hp)
  rw [← sum_subset hs (f := fun p => ord p z * p.natDegree) (by
    intro p _ hp
    simp [ord, Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hp)])]
  have ha := prod_normalizedFactors hz
  have he := (natDegree_le_of_dvd ha.dvd hz).antisymm
    (natDegree_le_of_dvd ha.dvd' (ne_zero_of_dvd_ne_zero hz ha.dvd))
  rw [natDegree_multiset_prod _ (zero_notMem_normalizedFactors _), sum_multiset_map_count] at he
  simpa [ord] using he

lemma sum_ord_deg_le (z : F[X]) (s : Finset F[X]) :
    ∑ p ∈ s, ord p z * p.natDegree ≤ z.natDegree := by
  have h := sum_ord_deg (z := z) (s ∪ (normalizedFactors z).toFinset)
    (fun _ hp => mem_union_right _ (Multiset.mem_toFinset.mpr hp))
  exact (sum_le_sum_of_subset_of_nonneg subset_union_left (by intros; omega)).trans h.le

lemma ord_lcm {s : Finset F[X]} (hs : ∀ z ∈ s, z ≠ 0) (p : F[X]) :
    ord p (s.lcm id) = s.sup (fun z => ord p z) := by
  have hL : s.lcm id ≠ 0 := lcm_ne_zero_iff.mpr hs
  apply le_antisymm
  · by_contra! h
    have hp := ord_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h)
    obtain ⟨hi, hn, y, hy⟩ := (mem_normalizedFactors_iff' hL).mp hp
    have hy0 : y ≠ 0 := by rintro rfl; apply hL; rw [hy, mul_zero]
    have hsub : s.lcm id ∣ y := by
      rw [Finset.lcm_dvd_iff]
      intro z hz
      change z ∣ y
      rw [dvd_iff_normalizedFactors_le_normalizedFactors (hs z hz) hy0, Multiset.le_iff_count]
      intro a
      change ord a z ≤ ord a y
      have hb := ord_le_of_dvd (x := z) (dvd_lcm (f := id) hz) hL a
      rw [hy, ord_mul hi.ne_zero hy0] at hb
      by_cases ha : a = p
      · subst a
        rw [hy, ord_mul hi.ne_zero hy0] at h
        have he : ord p p = 1 := by simp [ord, normalizedFactors_irreducible hi, hn]
        have hh := le_sup (f := fun z => ord p z) hz
        omega
      · simpa [ord, normalizedFactors_irreducible hi, hn, ha] using hb
    have hde := natDegree_le_of_dvd hsub hy0
    rw [hy, natDegree_mul hi.ne_zero hy0] at hde
    exact (Nat.not_le_of_gt (Nat.add_lt_add_right hi.natDegree_pos y.natDegree))
      (by simpa using hde)
  · exact Finset.sup_le_iff.mpr fun z hz => ord_le_of_dvd (x := z) (dvd_lcm (f := id) hz) hL p

variable [Fintype F]

def pdeg (F : Type) [Field F] [Fintype F] (m : ℕ) : Finset F[X] :=
  (normalizedFactors ((X : F[X]) ^ (Fintype.card F ^ m) - X)).toFinset.filter
    fun p => p.natDegree = m

def ps (F : Type) [Field F] [Fintype F] (n : ℕ) :=
  (range (n + 1)).biUnion (pdeg F)

lemma mem_pdeg {p : F[X]} {m : ℕ} :
    p ∈ pdeg F m ↔ goodPrime p ∧ p.natDegree = m := by
  rw [pdeg, mem_filter, Multiset.mem_toFinset]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨⟨irreducible_of_normalized_factor _ h, normalize_normalized_factor _ h⟩, h'⟩
  · rintro ⟨⟨hi, hn⟩, rfl⟩
    refine ⟨(mem_normalizedFactors_iff' (FiniteField.X_pow_card_pow_sub_X_ne_zero F
      hi.natDegree_pos.ne' Fintype.one_lt_card)).mpr ⟨hi, hn, ?_⟩, rfl⟩
    rw [← Nat.card_eq_fintype_card]
    exact hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp dvd_rfl

lemma mem_ps {p : F[X]} {m : ℕ} :
    p ∈ ps F m ↔ goodPrime p ∧ p.natDegree ≤ m := by
  simp [ps, mem_biUnion, mem_pdeg]
  grind

lemma pdeg_bound (F : Type) [Field F] [Fintype F] (m : ℕ) :
    ∑ p ∈ pdeg F m, p.natDegree ≤ Fintype.card F ^ m := by
  by_cases hm : m = 0
  · simp [pdeg, hm]
  let z := (X : F[X]) ^ (Fintype.card F ^ m) - X
  calc
    _ ≤ ∑ p ∈ pdeg F m, ord p z * p.natDegree := by
      apply sum_le_sum
      intro p hp
      exact Nat.le_mul_of_pos_left _ (ord_pos.mpr (Multiset.mem_toFinset.mp (mem_filter.mp hp).1))
    _ ≤ z.natDegree := sum_ord_deg_le _ _
    _ = _ := FiniteField.X_pow_card_pow_sub_X_natDegree_eq F hm Fintype.one_lt_card

lemma sum_ps_eq {A : Type} [AddCommMonoid A] (n : ℕ) (w : F[X] → A) :
    ∑ p ∈ ps F n, w p = ∑ m ∈ range (n+1), ∑ p ∈ pdeg F m, w p := by
  apply sum_biUnion
  intro i _ j _ h
  exact disjoint_left.mpr fun _ hi hj => h ((mem_pdeg.mp hi).2.symm.trans (mem_pdeg.mp hj).2)

lemma ps_bound (F : Type) [Field F] [Fintype F] (n : ℕ) :
    ∑ p ∈ ps F n, p.natDegree ≤ Fintype.card F ^ (n + 1) := by
  rw [sum_ps_eq]
  refine (sum_le_sum (fun i _ => pdeg_bound F i)).trans ?_
  rw [Nat.geomSum_eq Fintype.one_lt_card]
  exact (Nat.div_le_self _ _).trans (Nat.sub_le _ _)

def small (n : ℕ) (z : F[X]) : ℕ :=
  ∑ p ∈ ps F n, ord p z * p.natDegree

lemma small_le (n : ℕ) (z : F[X]) : small n z ≤ z.natDegree := sum_ord_deg_le _ _

lemma small_eq {n : ℕ} {z : F[X]} (hz : z.natDegree ≤ n) : small n z = z.natDegree := by
  refine sum_ord_deg _ ?_
  intro p hp
  exact mem_ps.mpr ⟨⟨irreducible_of_normalized_factor _ hp, normalize_normalized_factor _ hp⟩,
    (Nat.le_mul_of_pos_left _ (ord_pos.mpr hp)).trans ((ord_deg_le p z).trans hz)⟩

lemma small_mul {z w : F[X]} (hz : z ≠ 0) (hw : w ≠ 0) (n : ℕ) :
    small n (z * w) = small n z + small n w := by
  simp only [small, ord_mul hz hw, add_mul, sum_add_distrib]

lemma ps_card_bound (F : Type) [Field F] [Fintype F] (n : ℕ) :
    (ps F n).card * n ≤ 4 * Fintype.card F ^ (n + 1) := by
  let s := ps F (n / 2)
  have hs : s ⊆ ps F n := fun p hp => mem_ps.mpr
    ⟨(mem_ps.mp hp).1, (mem_ps.mp hp).2.trans (Nat.div_le_self _ _)⟩
  have hs' : s.card ≤ Fintype.card F ^ (n / 2 + 1) := by
    refine le_trans ?_ (ps_bound F (n / 2))
    rw [card_eq_sum_ones]
    exact sum_le_sum fun p hp => (mem_ps.mp hp).1.1.natDegree_pos
  have hpow : n ≤ 2 * Fintype.card F ^ (n - n / 2) := by
    have h : (n - n / 2) < Fintype.card F ^ (n - n / 2) := Nat.lt_pow_self Fintype.one_lt_card
    omega
  have hsmall : s.card * n ≤ 2 * Fintype.card F ^ (n + 1) := by
    refine (Nat.mul_le_mul hs' hpow).trans_eq ?_
    rw [← mul_assoc, mul_comm _ 2, mul_assoc, ← pow_add, show n / 2 + 1 + (n - n / 2) = n + 1 by omega]
  have hlarge : (ps F n \ s).card * n ≤ 2 * Fintype.card F ^ (n+1) := by
    rw [← smul_eq_mul, ← sum_const]
    refine le_trans ?_ (Nat.mul_le_mul_left 2 (ps_bound F n))
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (s := ps F n \ s) sdiff_subset
      (fun _ _ _ => Nat.zero_le _))
    apply sum_le_sum
    intro p hp
    have h1 := (mem_ps.mp (mem_sdiff.mp hp).1).1
    have h2 : ¬ p.natDegree ≤ n / 2 := fun h => (mem_sdiff.mp hp).2 (mem_ps.mpr ⟨h1,h⟩)
    omega
  rw [← card_sdiff_add_card_eq_card hs, add_mul]
  omega

lemma small_lcm {s : Finset F[X]} (hs : ∀ z ∈ s, z ≠ 0)
    {n D : ℕ} (hb : ∀ z ∈ s, z.natDegree ≤ D * n) :
    small n (s.lcm id) ≤ 4 * D * Fintype.card F ^ (n + 1) := by
  have h : ∀ p ∈ ps F n, ord p (s.lcm id) * p.natDegree ≤ D * n := by
    intro p _
    rw [ord_lcm hs]
    by_cases h : s.Nonempty
    · obtain ⟨z, hz, he⟩ := Finset.sup_mem_of_nonempty (f := fun z => ord p z) h
      rw [← he]
      exact (ord_deg_le _ _).trans (hb _ hz)
    · simp [not_nonempty_iff_eq_empty.mp h]
  refine (sum_le_card_nsmul _ _ _ h).trans ?_
  rw [smul_eq_mul, ← mul_assoc, mul_comm _ D, mul_assoc, mul_comm 4 D, mul_assoc]
  exact Nat.mul_le_mul_left D (ps_card_bound F n)

omit [Fintype F] in
lemma sup_ord_le (s : Finset F[X]) (p : F[X]) :
    s.sup (fun z => ord p z) ≤ ∑ z ∈ s, ord p z := by
  exact Finset.sup_le_iff.mpr fun z hz => single_le_sum (f := fun z => ord p z)
    (fun _ _ => Nat.zero_le _) hz

def shared (s : Finset F[X]) (n : ℕ) :=
  (s.biUnion (fun z => (normalizedFactors z).toFinset)).filter fun p =>
    n < p.natDegree ∧ ∃ z ∈ s, ∃ w ∈ s, z ≠ w ∧ p ∣ z ∧ p ∣ w

def loss (s : Finset F[X]) (n : ℕ) :=
  ∑ p ∈ shared s n,
    ((∑ z ∈ s, ord p z) - s.sup (fun z => ord p z)) * p.natDegree

omit [Fintype F] in
lemma excess_zero {s : Finset F[X]} {n : ℕ} {p : F[X]} (hp : n < p.natDegree)
    (h : p ∉ shared s n) :
    (∑ z ∈ s, ord p z) - s.sup (fun z => ord p z) = 0 := by
  by_cases h0 : ∃ z ∈ s, 0 < ord p z
  · obtain ⟨z, hz, hzp⟩ := h0
    have hm := ord_pos.mp hzp
    rw [sum_eq_single_of_mem z hz, Nat.sub_eq_zero_iff_le]
    · exact le_sup (f := fun z => ord p z) hz
    · intro w hw hne
      apply ord_eq_zero
      intro hpd
      exact h (mem_filter.mpr ⟨mem_biUnion.mpr ⟨z, hz, Multiset.mem_toFinset.mpr hm⟩,
        hp, w, hw, z, hz, hne, hpd, dvd_of_mem_normalizedFactors hm⟩)
  · push Not at h0
    rw [sum_eq_zero (fun z hz => Nat.eq_zero_of_le_zero (h0 z hz)), Nat.zero_sub]

lemma restored_exact {s : Finset F[X]} (hs : ∀ z ∈ s, z ≠ 0) (n : ℕ) :
    (s.lcm id).natDegree + loss s n + (∑ z ∈ s, small n z) =
      (∑ z ∈ s, z.natDegree) + small n (s.lcm id) := by
  let N := n + (s.lcm id).natDegree + s.sup natDegree
  let t := ps F N
  have ht : ps F n ⊆ t := by
    intro p hp
    obtain ⟨h, h'⟩ := mem_ps.mp hp
    exact mem_ps.mpr ⟨h, by unfold N; omega⟩
  have hx : shared s n ⊆ t := by
    intro p hp
    obtain ⟨z, hz, hz'⟩ := mem_biUnion.mp (mem_filter.mp hp).1
    have hm := Multiset.mem_toFinset.mp hz'
    have hle := natDegree_le_of_dvd (dvd_of_mem_normalizedFactors hm) (hs z hz)
    have hle' := le_sup (f := natDegree) hz
    exact mem_ps.mpr ⟨⟨irreducible_of_normalized_factor _ hm,
      normalize_normalized_factor _ hm⟩, by unfold N; omega⟩
  have hL : (s.lcm id).natDegree = ∑ p ∈ t, ord p (s.lcm id) * p.natDegree :=
    (small_eq (n := N) (by unfold N; omega)).symm
  have hall : (∑ z ∈ s, z.natDegree) = ∑ p ∈ t, (∑ z ∈ s, ord p z) * p.natDegree := by
    simp only [sum_mul]
    rw [sum_comm (s := t)]
    exact sum_congr rfl fun z hz => (small_eq (n := N) (by
      have hh := le_sup (f := natDegree) hz
      unfold N; omega)).symm
  have hex : loss s n = ∑ p ∈ t,
      if n < p.natDegree then ((∑ z ∈ s, ord p z) - s.sup (fun z => ord p z)) *
        p.natDegree else 0 := by
    apply sum_subset_zero_on_sdiff hx
    · intro p hp
      split
      · rename_i h
        rw [excess_zero h (mem_sdiff.mp hp).2, zero_mul]
      · rfl
    · intro p hp
      rw [if_pos (mem_filter.mp hp).2.1]
  have hsm (z : F[X]) : small n z = ∑ p ∈ t, if n < p.natDegree then 0 else
      ord p z * p.natDegree := by
    apply sum_subset_zero_on_sdiff ht
    · intro p hp
      obtain ⟨hp1,hp2⟩ := mem_sdiff.mp hp
      rw [if_pos (lt_of_not_ge fun hh => hp2 (mem_ps.mpr ⟨(mem_ps.mp hp1).1,hh⟩))]
    · intro p hp
      rw [if_neg (not_lt.mpr (mem_ps.mp hp).2)]
  rw [hL, hex, hall]
  simp only [hsm]
  rw [sum_comm (s := s), ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  rw [ord_lcm hs]
  by_cases h : n < p.natDegree
  · simp only [if_pos h, sum_const_zero, add_zero, ← add_mul, Nat.add_sub_of_le (sup_ord_le s p)]
  · simp only [if_neg h, zero_add, sum_mul, add_comm]

end
end LCResearch

/-
3. Norms and residue rings.
Factor orders of norms using the primes in the integral closure above a
base prime. The weights are themselves orders of relative ideal norms.
-/

namespace LCResearch
open Polynomial Filter Finset UniqueFactorizationMonoid Module
open scoped Classical Topology
noncomputable section

variable {F : Type} [Field F] {p : F[X]}
variable {A : Type} [CommRing A] [IsDedekindDomain A]

def principal {B : Type} [CommRing B] (x : B) := Ideal.span ({x} : Set B)

omit [IsDedekindDomain A] in
lemma pr_ne {x : A} (hx : x ≠ 0) : principal x ≠ 0 :=
  fun h => hx (Ideal.span_singleton_eq_bot.mp h)

lemma pr_prime {x : A} (hx : Prime x) : Prime (principal x) :=
  Ideal.prime_of_isPrime (pr_ne hx.ne_zero) ((Ideal.span_singleton_prime hx.ne_zero).mpr hx)

lemma pr_dvd {x : A} {P : Ideal A} : P ∣ principal x ↔ x ∈ P := by
  rw [Ideal.dvd_iff_le, principal, Ideal.span_singleton_le_iff_mem]

lemma ord_pr {x : F[X]} (hp : goodPrime p) (hx : x ≠ 0) :
    ord (principal p) (principal x) = ord p x := by
  apply eq_of_forall_le_iff
  intro k
  rw [ord_le_dvd (pr_prime hp.1.prime).irreducible (by simp) (pr_ne hx),
    ord_le_dvd hp.1 hp.2 hx, principal, Ideal.span_singleton_pow, pr_dvd,
    Ideal.mem_span_singleton]

lemma ord_pr_iff {x : A} {P : Ideal A} (hp : Prime P) (hx : x ≠ 0) {k : ℕ} :
    k ≤ ord P (principal x) ↔ x ∈ P ^ k := by
  rw [ord_le_dvd hp.irreducible (by simp) (pr_ne hx), pr_dvd]

lemma pr_ord_mul {x y : A} (hx : x ≠ 0) (hy : y ≠ 0) (P : Ideal A) :
    ord P (principal (x * y)) = ord P (principal x) + ord P (principal y) := by
  rw [principal, ← Ideal.span_singleton_mul_span_singleton]
  exact ord_mul (pr_ne hx) (pr_ne hy) _

lemma ord_prime_pow {P : Ideal A} (hp : Prime P) (k : ℕ) : ord P (P ^ k) = k := by
  simp [ord, normalizedFactors_of_irreducible_pow hp.irreducible]

variable [Algebra F[X] A] [Module.Finite F[X] A] [Module.Free F[X] A]

def above (A : Type) [CommRing A] [IsDedekindDomain A] [Algebra F[X] A] (p : F[X]) :=
  (normalizedFactors ((principal p).map (algebraMap F[X] A))).toFinset

def weight (p : F[X]) (P : Ideal A) : ℕ :=
  ord (principal p) (Ideal.relNorm F[X] P)

omit [Module.Finite F[X] A] [Module.Free F[X] A] in
lemma prime_above {P : Ideal A} (h : P ∈ above A p) : Prime P :=
  prime_of_normalized_factor _ (Multiset.mem_toFinset.mp h)

omit [Module.Finite F[X] A] [Module.Free F[X] A] in
lemma under_above (hp : goodPrime p) {P : Ideal A} (h : P ∈ above A p) :
    principal p = P.under F[X] := by
  have h' := prime_above h
  have hq := (Ideal.isPrime_of_prime (pr_prime hp.1.prime)).isMaximal (pr_ne hp.1.ne_zero)
  have hh := Ideal.isPrime_of_prime h'
  apply hq.eq_of_le (Ideal.comap_isPrime (algebraMap F[X] A) P).ne_top
  exact Ideal.map_le_iff_le_comap.mp (Ideal.dvd_iff_le.mp
    (dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp h)))

lemma above_of_pos (hp : goodPrime p) {P : Ideal A} (hP : Prime P) (h : 0 < weight p P) :
    P ∈ above A p := by
  have hPp := Ideal.isPrime_of_prime hP
  have hu : (P.under F[X]).IsPrime := inferInstance
  have hu' : P.LiesOver (P.under F[X]) := (Ideal.liesOver_iff _ _).mpr rfl
  obtain ⟨k, hk⟩ := Ideal.exists_relNorm_eq_pow_of_isPrime P (P.under F[X])
  have hD := dvd_of_mem_normalizedFactors (ord_pos.mp h)
  rw [hk] at hD
  have hle := Ideal.dvd_iff_le.mp ((pr_prime hp.1.prime).dvd_of_dvd_pow hD)
  have he := (hu.isMaximal (Ideal.under_ne_bot _ hP.ne_zero)).eq_of_le
    (Ideal.isPrime_of_prime (pr_prime hp.1.prime)).ne_top hle
  have hz : (principal p).map (algebraMap F[X] A) ≠ 0 := Ideal.map_ne_bot_of_ne_bot (pr_ne hp.1.ne_zero)
  rw [above, Multiset.mem_toFinset, mem_normalizedFactors_iff hz]
  exact ⟨hP, Ideal.dvd_iff_le.mpr (Ideal.map_le_iff_le_comap.mpr he.ge)⟩

lemma weighted_factorization (hp : goodPrime p) (I : Ideal A) :
    ord (principal p) (Ideal.relNorm F[X] I) =
      ∑ P ∈ above A p, weight p P * ord P I := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp only [map_zero, ord, normalizedFactors_zero, Multiset.count_zero, mul_zero, sum_const_zero]
  | h₂ I h =>
    simp [ord, normalizedFactors_of_isUnit h,
      normalizedFactors_of_isUnit (h.map (Ideal.relNorm F[X]))]
  | h₃ I P hI hP ih =>
    have h1 : Ideal.relNorm F[X] P ≠ 0 := mt Ideal.relNorm_eq_bot_iff.mp hP.ne_zero
    have h2 : Ideal.relNorm F[X] I ≠ 0 := mt Ideal.relNorm_eq_bot_iff.mp hI
    rw [map_mul, ord_mul h1 h2, ih]
    simp only [ord_mul hP.ne_zero hI, mul_add, sum_add_distrib]
    congr 1
    by_cases h : P ∈ above A p
    · rw [sum_eq_single_of_mem P h]
      · simp [ord, normalizedFactors_irreducible hP.irreducible, weight]
      · intro Q _ hne
        simp [ord, normalizedFactors_irreducible hP.irreducible, hne]
    · have hz := Nat.eq_zero_of_not_pos (mt (above_of_pos hp hP) h)
      change weight p P = _
      rw [hz, sum_eq_zero]
      intro Q hQ
      have hne : Q ≠ P := by rintro rfl; contradiction
      simp [ord, normalizedFactors_irreducible hP.irreducible, hne]

lemma norm_factorization (hp : goodPrime p) {x : A} (hx : x ≠ 0) :
    ord p (Algebra.norm F[X] x) =
      ∑ P ∈ above A p, weight p P * ord P (principal x) := by
  rw [← weighted_factorization hp, principal, principal, Ideal.relNorm_singleton, Algebra.intNorm_eq_norm]
  exact (ord_pr hp (Algebra.norm_ne_zero_iff.mpr hx)).symm

lemma sum_weights_le (A : Type) [CommRing A] [IsDedekindDomain A] [Algebra F[X] A]
    [Module.Finite F[X] A] [Module.Free F[X] A] (hp : goodPrime p) :
    ∑ P ∈ above A p, weight p P ≤ finrank F[X] A := by
  have h := weighted_factorization hp ((principal p).map (algebraMap F[X] A))
  rw [Ideal.relNorm_algebraMap, ord_prime_pow (pr_prime hp.1.prime)] at h
  refine le_trans ?_ h.ge
  exact sum_le_sum fun P hP =>
    Nat.le_mul_of_pos_right _ (ord_pos.mpr (Multiset.mem_toFinset.mp hP))

end
end LCResearch

namespace LCResearch
open Polynomial Filter Finset UniqueFactorizationMonoid Module
open scoped Classical Topology
noncomputable section

variable {F : Type} [Field F] [Fintype F] {p : F[X]}
variable {A : Type} [CommRing A] [IsDedekindDomain A] [Algebra F[X] A]
    [Module.Finite F[X] A] [Module.Free F[X] A]

lemma poly_fin_quot (F : Type) [Field F] [Fintype F] : Ring.HasFiniteQuotients F[X] where
  finiteQuotient {I} hI := by
    have he := I.span_singleton_generator
    have hn : Submodule.IsPrincipal.generator I ≠ 0 := by
      intro h
      rw [h, Ideal.span_singleton_eq_bot.mpr rfl] at he
      exact hI he.symm
    rw [← he]
    have : Module.Finite F (F[X] ⧸ Ideal.span {Submodule.IsPrincipal.generator I}) :=
      PowerBasis.finite (AdjoinRoot.powerBasis hn)
    exact Module.finite_of_finite F

omit [Module.Free F[X] A] in
lemma finite_quot_A (F : Type) [Field F] [Fintype F] {A : Type} [CommRing A] [IsDomain A]
    [Algebra F[X] A] [Module.Finite F[X] A] {I : Ideal A} (h : I ≠ ⊥) :
    Finite (A ⧸ I) := by
  have := poly_fin_quot F
  have := Ring.HasFiniteQuotients.of_module_finite F[X] A
  exact Ring.HasFiniteQuotients.finiteQuotient h

variable [Algebra F A] [IsScalarTower F F[X] A]

def qdeg (F : Type) [Field F] {A : Type} [CommRing A] [Algebra F A] (I : Ideal A) :=
  finrank F (A ⧸ I)

lemma card_A (F : Type) [Field F] [Fintype F] {A : Type} [CommRing A] [IsDomain A]
    [Algebra F[X] A] [Module.Finite F[X] A] [Algebra F A] {I : Ideal A} (h : I ≠ ⊥) :
    Nat.card (A ⧸ I) = Fintype.card F ^ qdeg F I := by
  have := finite_quot_A F h
  have : Module.Finite F (A ⧸ I) := Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card (α := F)]
  rfl

omit [Fintype F] in
lemma qdeg_norm {x : A} (hx : x ≠ 0) :
    qdeg F (principal x) = (Algebra.norm F[X] x).natDegree :=
  finrank_quotient_span_eq_natDegree_norm (Module.Free.chooseBasis F[X] A) hx

omit [Module.Free F[X] A] [IsScalarTower F F[X] A] in
lemma qdeg_mono {I J : Ideal A} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (hle : I ≤ J) :
    qdeg F J ≤ qdeg F I := by
  have := finite_quot_A F hI
  have h := Nat.card_le_card_of_surjective _ (Ideal.Quotient.factor_surjective hle)
  rw [card_A F hI, card_A F hJ] at h
  exact (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp h

lemma qdeg_le_norm (F : Type) [Field F] [Fintype F] {A : Type} [CommRing A]
    [IsDedekindDomain A] [Algebra F[X] A] [Module.Finite F[X] A] [Module.Free F[X] A]
    [Algebra F A] [IsScalarTower F F[X] A] {I : Ideal A} {x : A} (hx : x ≠ 0) (hi : x ∈ I) :
    qdeg F I ≤ (Algebra.norm F[X] x).natDegree := by
  rw [← qdeg_norm hx]
  apply qdeg_mono (pr_ne hx) _ (I.span_singleton_le_iff_mem.mpr hi)
  intro hh
  rw [hh, Ideal.mem_bot] at hi
  contradiction

omit [Module.Free F[X] A] [IsScalarTower F F[X] A] in
lemma qdeg_pow {P : Ideal A} (hP : Prime P) (k : ℕ) : qdeg F (P ^ k) = k * qdeg F P := by
  have := Ideal.isPrime_of_prime hP
  have hh := cardQuot_pow_of_prime (i := k) (P := P) hP.ne_zero
  rw [Submodule.cardQuot_apply, Submodule.cardQuot_apply, card_A F (pow_ne_zero k hP.ne_zero),
    card_A F hP.ne_zero, ← pow_mul, mul_comm] at hh
  exact Nat.pow_right_injective Fintype.one_lt_card hh

def baseOnto (F : Type) [Field F] {A : Type} [CommRing A] [Algebra F[X] A] (I : Ideal A) :=
  Function.Surjective (algebraMap F[X] (A ⧸ I))

omit [Module.Free F[X] A] in
lemma residue_size (hp : goodPrime p) {P : Ideal A} (hP : P ∈ above A p) :
    p.natDegree ≤ qdeg F P ∧
      (baseOnto F P → qdeg F P = p.natDegree) ∧
      (¬baseOnto F P → 2 * p.natDegree ≤ qdeg F P) := by
  have hpr := prime_above hP
  have hlie : P.LiesOver (principal p) := (Ideal.liesOver_iff _ _).mpr (under_above hp hP)
  have hmax := (Ideal.isPrime_of_prime (pr_prime hp.1.prime)).isMaximal (pr_ne hp.1.ne_zero)
  have hmaxP := (Ideal.isPrime_of_prime hpr).isMaximal hpr.ne_zero
  let K := F[X] ⧸ principal p
  let E := A ⧸ P
  let _ : Field K := Ideal.Quotient.field (principal p)
  let _ : Field E := Ideal.Quotient.field P
  have : Finite E := finite_quot_A F hpr.ne_zero
  have : Module.Finite K E := Module.Finite.of_finite
  have hm : p.natDegree * finrank K E = qdeg F P := by
    have h := Module.finrank_mul_finrank F K E
    have hk : finrank F K = p.natDegree := finrank_quotient_span_eq_natDegree
    rwa [hk] at h
  have hr : 0 < finrank K E := Module.finrank_pos
  have he : baseOnto F P ↔ finrank K E = 1 := by
    rw [Algebra.finrank_eq_one_iff_bijective_algebraMap]
    refine ⟨fun h => ⟨(algebraMap K E).injective, fun x => ?_⟩, fun h x => ?_⟩
    · obtain ⟨a, ha⟩ := h x
      exact ⟨Ideal.Quotient.mk _ a, ha⟩
    · obtain ⟨a, ha⟩ := h.2 x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact ⟨b, ha⟩
  rw [← hm, he]
  exact ⟨Nat.le_mul_of_pos_right _ hr, fun e => by rw [e, mul_one],
    fun h => by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)⟩

end
end LCResearch

/-
4. Two families of norm values.
A translated box in an integral basis gives norms of constant degree,
by the highest term of the determinant. To compare with a one-variable
family, count fibres of reduction modulo prime powers. The images of
successive coefficient spaces grow until they saturate.
-/

namespace LCResearch
open Polynomial Module Filter Finset
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {A : Type} [CommRing A] [Algebra F[X] A] {d : ℕ}

def complexity (b : Basis (Fin d) F[X] A) : ℕ :=
  (univ.sup fun i => univ.sup fun j => univ.sup fun k => (b.repr (b j * b k) i).natDegree) + 1

lemma entry_bound (b : Basis (Fin d) F[X] A) {r : ℕ} {x : A}
    (h : ∀ i, (b.repr x i).degree < r) (i j : Fin d) :
    (Algebra.leftMulMatrix b x i j).natDegree < r + complexity b := by
  have h₁ (k : Fin d) : (b.repr x k).natDegree ≤ r := by
    by_cases h0 : b.repr x k = 0
    · simp [h0]
    exact ((natDegree_lt_iff_degree_lt h0).mpr (h k)).le
  have h₂ (k : Fin d) : (b.repr (b k * b j) i).natDegree < complexity b := by
    unfold complexity
    exact Nat.lt_succ_of_le (le_sup_of_le (mem_univ i) (le_sup_of_le (mem_univ k)
      (le_sup (f := fun t => (b.repr (b k * b t) i).natDegree) (mem_univ j))))
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  conv_lhs => rw [← b.sum_repr x]
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, Finsupp.finsetSum_apply, map_smul,
    Finsupp.smul_apply, smul_eq_mul]
  have hp : 0 < r + complexity b := by unfold complexity; omega
  apply lt_of_le_of_lt _ (Nat.sub_one_lt (Nat.ne_of_gt hp))
  apply natDegree_sum_le_of_forall_le
  intro k _
  exact natDegree_mul_le.trans (Nat.le_sub_one_of_lt (Nat.add_lt_add_of_le_of_lt (h₁ k) (h₂ k)))

lemma det_upper (M : Matrix (Fin d) (Fin d) F[X]) (k : ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ k) : M.det.natDegree ≤ d * k := by
  rw [Matrix.det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  simpa using sum_le_sum (s := (univ : Finset (Fin d))) (fun i _ => h (σ i) i)

lemma det_exact (M : Matrix (Fin d) (Fin d) F[X]) (k : ℕ) (hk : 0 < k)
    (h : ∀ i j, (M i j).natDegree ≤ k) (hd : ∀ i, (M i i).natDegree = k)
    (hlt : ∀ i j, i ≠ j → (M i j).natDegree < k) (hpos : 0 < d) :
    M.det.natDegree = d * k := by
  rw [Matrix.det_apply', ← add_sum_erase _ _ (mem_univ (1 : Equiv.Perm (Fin d)))]
  have h0 (i : Fin d) : M i i ≠ 0 := by
    intro h
    have := hd i
    rw [h, natDegree_zero] at this
    omega
  have hx : (∏ i, M i i).natDegree = d * k := by
    rw [natDegree_prod _ _ (fun i _ => h0 i)]
    simp [hd]
  simp only [map_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply]
  rw [natDegree_add_eq_left_of_natDegree_lt, hx]
  rw [hx]
  have hp := Nat.mul_pos hpos hk
  apply lt_of_le_of_lt _ (Nat.sub_one_lt (Nat.ne_of_gt hp))
  apply natDegree_sum_le_of_forall_le
  intro σ hσ
  have ht := (mem_erase.mp hσ).1
  have he : ∃ i, σ i ≠ i := by
    by_contra! hn
    exact ht (Equiv.ext hn)
  obtain ⟨i, hi⟩ := he
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans (Nat.le_sub_one_of_lt ?_)
  have hr := sum_lt_sum (s := (univ : Finset (Fin d))) (fun j _ => h (σ j) j)
    ⟨i, mem_univ _, hlt _ _ hi⟩
  simpa using hr

def offset (b : Basis (Fin d) F[X] A) (r : ℕ) : A :=
  algebraMap F[X] A (X ^ (r + complexity b))

lemma norm_upper (b : Basis (Fin d) F[X] A) {r : ℕ} {x : A}
    (h : ∀ i, (b.repr x i).degree < r) :
    (Algebra.norm F[X] x).natDegree ≤ d * (r + complexity b) := by
  rw [Algebra.norm_eq_matrix_det b]
  exact det_upper _ _ fun i j => (entry_bound b h i j).le

set_option maxHeartbeats 500000 in
lemma norm_offset (b : Basis (Fin d) F[X] A) (hd : 0 < d) {r : ℕ} {x : A}
    (h : ∀ i, (b.repr x i).degree < r) :
    (Algebra.norm F[X] (offset b r + x)).natDegree = d * (r + complexity b) := by
  rw [Algebra.norm_eq_matrix_det b, offset, map_add, AlgHom.commutes, Matrix.algebraMap_eq_diagonal]
  refine det_exact _ _ (by unfold complexity; omega) ?_ ?_ ?_ hd
  · intro i j
    rw [Matrix.add_apply, Matrix.diagonal_apply]
    split
    · exact (natDegree_add_le _ _).trans (max_le (by simp) (entry_bound b h _ _).le)
    · simpa using (entry_bound b h i j).le
  · intro i
    rw [Matrix.add_apply, Matrix.diagonal_apply_eq, natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow _
    · change (Algebra.leftMulMatrix b x i i).natDegree < ((X : F[X]) ^ (r + complexity b)).natDegree
      rw [natDegree_X_pow]
      exact entry_bound b h i i
  · intro i j hne
    rw [Matrix.add_apply, Matrix.diagonal_apply_ne _ hne, zero_add]
    exact entry_bound b h i j

end
end LCResearch

namespace LCResearch
open Module Polynomial Filter Finset
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F] {B : Type} [CommRing B]
    [Algebra F[X] B] [Algebra F B] [IsScalarTower F F[X] B]
    {d r t : ℕ}

def ball (b : Basis (Fin d) F[X] B) (n : ℕ) : Finset B :=
  (Fintype.piFinset fun _ : Fin d => box F n).image b.equivFun.symm

omit [Algebra F B] [IsScalarTower F F[X] B] in
lemma mem_ball {b : Basis (Fin d) F[X] B} {n : ℕ} {x : B} :
    x ∈ ball b n ↔ ∀ i, (b.repr x i).degree < n := by
  rw [ball, mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩ i
    have he := b.equivFun.apply_symm_apply v
    rw [Basis.equivFun_apply] at he
    rw [congrFun he i]
    exact mem_box.mp (Fintype.mem_piFinset.mp hv i)
  · intro h
    exact ⟨b.equivFun x, Fintype.mem_piFinset.mpr (fun i => mem_box.mpr (h i)),
      b.equivFun.symm_apply_apply x⟩

omit [Algebra F B] [IsScalarTower F F[X] B] in
lemma card_ball (b : Basis (Fin d) F[X] B) (n : ℕ) :
    (ball b n).card = Fintype.card F ^ (d * n) := by
  rw [ball, card_image_of_injective _ b.equivFun.symm.injective, Fintype.card_piFinset]
  simp [card_box, ← pow_mul, mul_comm]

def window (b : Basis (Fin d) F[X] B) (n : ℕ) : Submodule F B where
  carrier := {x | ∀ i, (b.repr x i).degree < n}
  zero_mem' i := by simp
  add_mem' {x y} hx hy i := by
    rw [map_add, Finsupp.add_apply]
    exact (degree_add_le _ _).trans_lt (max_lt (hx i) (hy i))
  smul_mem' c x hx i := by
    rw [← IsScalarTower.algebraMap_smul F[X] c x, map_smul, Finsupp.smul_apply,
      smul_eq_mul, Polynomial.algebraMap_eq]
    exact (degree_mul_le_of_le degree_C_le le_rfl).trans_lt (by rw [zero_add]; exact hx i)

omit [Fintype F] in
lemma mem_window {b : Basis (Fin d) F[X] B} {n : ℕ} {x : B} :
    x ∈ window b n ↔ ∀ i, (b.repr x i).degree < n := Iff.rfl

lemma ball_window {b : Basis (Fin d) F[X] B} {n : ℕ} {x : B} :
    x ∈ ball b n ↔ x ∈ window b n := mem_ball

lemma finite_window (b : Basis (Fin d) F[X] B) (n : ℕ) :
    Finite (window b n) := by
  apply Set.finite_coe_iff.mpr
  exact (ball b n).finite_toSet.subset (fun _ hx => ball_window.mpr hx)

lemma rank_window (b : Basis (Fin d) F[X] B) (n : ℕ) :
    finrank F (window b n) = d * n := by
  have := finite_window b n
  have : Module.Finite F (window b n) := Module.Finite.of_finite
  have he : (↑(ball b n) : Set B) = (window b n : Set B) := Set.ext fun _ => ball_window
  have hh : Nat.card (window b n) = Fintype.card F ^ (d * n) := by
    change Nat.card (↥(window b n : Set B)) = _
    rw [← he, Nat.card_coe_set_eq, Set.ncard_coe_finset, card_ball]
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card (α := F)] at hh
  exact Nat.pow_right_injective Fintype.one_lt_card hh

omit [Fintype F] in
lemma window_le (b : Basis (Fin d) F[X] B) (h : t ≤ r) : window b t ≤ window b r :=
  fun _ hx i => (hx i).trans_le (WithBot.coe_le_coe.mpr h)

omit [Fintype F] in
lemma X_window {b : Basis (Fin d) F[X] B} {x : B} (hx : x ∈ window b r) :
    (X : F[X]) • x ∈ window b (r+1) := by
  intro i
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm, degree_mul_X]
  have hh : (b.repr x i).degree < ↑r := hx i
  simpa using WithBot.add_lt_add_right (show (1 : WithBot ℕ) ≠ ⊥ from by simp) hh

variable {E : Type} [AddCommGroup E] [Module F E] [Module F[X] E]
    [IsScalarTower F F[X] E]

def proj (b : Basis (Fin d) F[X] B) (φ : B →ₗ[F[X]] E) (r : ℕ) :=
  (φ.restrictScalars F).domRestrict (window b r)

omit [Fintype F] in
lemma proj_range {b : Basis (Fin d) F[X] B} {φ : B →ₗ[F[X]] E} {y : E} :
    y ∈ LinearMap.range (proj b φ r) ↔ ∃ x ∈ window b r, φ x = y := by
  rw [LinearMap.mem_range]
  exact ⟨fun ⟨x,h⟩ => ⟨x, x.property, h⟩, fun ⟨x,hx,h⟩ => ⟨⟨x,hx⟩,h⟩⟩

omit [Fintype F] in
lemma proj_mono (b : Basis (Fin d) F[X] B) (φ : B →ₗ[F[X]] E) (h : t ≤ r) :
    LinearMap.range (proj b φ t) ≤ LinearMap.range (proj b φ r) := by
  intro y hy
  obtain ⟨x,hx,hxy⟩ := proj_range.mp hy
  exact proj_range.mpr ⟨x, window_le b h hx, hxy⟩

omit [Fintype F] in
lemma proj_growth (b : Basis (Fin d) F[X] B) (φ : B →ₗ[F[X]] E)
    (hs : Function.Surjective φ) (hr : 0 < r)
    (hne : LinearMap.range (proj b φ r) ≠ ⊤) :
    LinearMap.range (proj b φ r) < LinearMap.range (proj b φ (r+1)) := by
  refine lt_of_le_not_ge (proj_mono b φ (Nat.le_succ _)) ?_
  intro h
  let W := LinearMap.range (proj b φ r)
  have hw (y : E) (hy : y ∈ W) : (X : F[X]) • y ∈ W := by
    obtain ⟨x,hx,rfl⟩ := proj_range.mp hy
    rw [← map_smul]
    exact h (proj_range.mpr ⟨_, X_window hx, rfl⟩)
  have hpow (i : Fin d) (n : ℕ) : (X : F[X]) ^ n • φ (b i) ∈ W := by
    induction n with
    | zero =>
      rw [pow_zero, one_smul]
      refine proj_range.mpr ⟨b i, ?_, rfl⟩
      intro j
      rw [Basis.repr_self_apply]
      split <;> simp [hr]
    | succ n ih =>
      rw [pow_succ', mul_smul]
      exact hw _ ih
  apply hne
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := hs y
  rw [← b.sum_repr x, map_sum]
  refine W.sum_mem ?_
  intro i _
  rw [map_smul, (b.repr x i).as_sum_range_C_mul_X_pow, Finset.sum_smul]
  apply W.sum_mem
  intro n _
  rw [mul_smul, ← Polynomial.algebraMap_eq, IsScalarTower.algebraMap_smul]
  exact W.smul_mem _ (hpow i n)

lemma rank_proj_le (b : Basis (Fin d) F[X] B) (φ : B →ₗ[F[X]] E) (r : ℕ) :
    finrank F (LinearMap.range (proj b φ r)) ≤ d * r := by
  have := finite_window b r
  have : Module.Finite F (window b r) := Module.Finite.of_finite
  rw [← rank_window b r]
  exact LinearMap.finrank_range_le _

lemma rank_proj_lower (b : Basis (Fin d) F[X] B) (hd : 0 < d) (φ : B →ₗ[F[X]] E)
    {m C : ℕ} (h : ∀ t x, x ∈ ball b t → φ x = 0 → x ≠ 0 → m ≤ d * t + C)
    (r : ℕ) :
    min m (d * r) ≤ finrank F (LinearMap.range (proj b φ r)) + (C + d) := by
  by_cases hm : m ≤ C
  · omega
  let t := min r ((m - C - 1) / d)
  have ht : t ≤ r := min_le_left .. 
  have ht' : d * t + C < m := by
    have h1 := (Nat.mul_le_mul_left d (min_le_right r ((m-C-1)/d))).trans
      (Nat.mul_div_le (m-C-1) d)
    unfold t; omega
  have ht'' : min m (d * r) ≤ d * t + (C + d) := by
    have hg := Nat.mod_lt (m-C-1) hd
    have hn := Nat.mod_add_div (m-C-1) d
    unfold t
    rcases le_total r ((m-C-1)/d) with hl|hl
    · rw [min_eq_left hl]
      omega
    · rw [min_eq_right hl]
      omega
  have hi : Function.Injective (proj b φ t) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hn
    exact (not_le.mpr ht') (h t x (ball_window.mpr x.property) hx
      (fun hh => hn (Subtype.ext hh)))
  have := finite_window b r
  have : Module.Finite F (window b r) := Module.Finite.of_finite
  have he := Submodule.finrank_mono (proj_mono b φ ht)
  rw [LinearMap.finrank_range_of_inj hi, rank_window] at he
  omega

lemma sat_proj (b : Basis (Fin d) F[X] B) (hd : 0 < d) (φ : B →ₗ[F[X]] E)
    [Module.Finite F E] (hs : Function.Surjective φ) {C : ℕ}
    (h : ∀ t x, x ∈ ball b t → φ x = 0 → x ≠ 0 → finrank F E ≤ d * t + C)
    (hr : finrank F E + d * (C + d + 1) ≤ d * r) :
    LinearMap.range (proj b φ r) = ⊤ := by
  let t := r - (C + d)
  have ht : 0 < t := by
    have ht' : d * (C + d + 1) ≤ d * r := by omega
    have := Nat.le_of_mul_le_mul_left ht' hd
    unfold t; omega
  have htr : t + (C+d) = r := by unfold t at ht ⊢; omega
  have hm : finrank F E ≤ d * t := by
    unfold t
    rw [Nat.mul_sub]
    rw [Nat.mul_add _ (C+d) 1, mul_one] at hr
    omega
  by_contra hne
  have hg (k : ℕ) (hk : t + k ≤ r) :
      finrank F (LinearMap.range (proj b φ t)) + k ≤
        finrank F (LinearMap.range (proj b φ (t+k))) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh : LinearMap.range (proj b φ (t+k)) ≠ ⊤ := by
        intro e
        exact hne (top_unique (e ▸ proj_mono b φ (show t+k ≤ r by omega)))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
        (Submodule.finrank_lt_finrank_of_lt (proj_growth b φ hs (by omega) hh)))
  have h0 := rank_proj_lower b hd φ h t
  rw [min_eq_left hm] at h0
  have h1 := hg (C+d) htr.le
  rw [htr] at h1
  exact hne (Submodule.eq_top_of_finrank_eq ((Submodule.finrank_le _).antisymm (h0.trans h1)))

def preimages (b : Basis (Fin d) F[X] B) (φ : B →ₗ[F[X]] E) (r : ℕ) (y : E) :=
  (ball b r).filter (fun x => φ x = y)

lemma card_preimages (b : Basis (Fin d) F[X] B) (φ : B →ₗ[F[X]] E) {y : E}
    (hy : y ∈ LinearMap.range (proj b φ r)) :
    (preimages b φ r y).card =
      Fintype.card F ^ (d * r - finrank F (LinearMap.range (proj b φ r))) := by
  have := finite_window b r
  have : Module.Finite F (window b r) := Module.Finite.of_finite
  obtain ⟨x,hx,rfl⟩ := proj_range.mp hy
  let e : (preimages b φ r (φ x)) ≃ (LinearMap.ker (proj b φ r)) := {
    toFun := fun u => ⟨⟨u.val - x, (window b r).sub_mem
      (ball_window.mp (mem_filter.mp u.property).1) hx⟩,
      by
        change φ (u.val - x) = 0
        rw [map_sub, (mem_filter.mp u.property).2, sub_self]⟩
    invFun := fun v => ⟨v.val.val + x, mem_filter.mpr ⟨ball_window.mpr
      ((window b r).add_mem v.val.property hx), by
        have he : φ v.val.val = 0 := v.property
        rw [map_add, he, zero_add]⟩⟩
    left_inv := by intro u; exact Subtype.ext (sub_add_cancel ..)
    right_inv := by intro v; exact Subtype.ext (Subtype.ext (add_sub_cancel_right ..))
  }
  have he := Nat.card_congr e
  rw [Nat.card_eq_fintype_card (α := ↥(preimages b φ r (φ x))), Fintype.card_coe,
    Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card (α := F)] at he
  have hk := (proj b φ r).finrank_range_add_finrank_ker
  rw [rank_window] at hk
  rwa [← hk, Nat.add_sub_cancel_left]

lemma preimages_upper (b : Basis (Fin d) F[X] B) (hd : 0 < d) (φ : B →ₗ[F[X]] E)
    {m C : ℕ} (h : ∀ t x, x ∈ ball b t → φ x = 0 → x ≠ 0 → m ≤ d * t + C)
    (r : ℕ) (y : E) :
    (preimages b φ r y).card ≤ Fintype.card F ^ (C + d) * Fintype.card F ^ (d * r - m) := by
  by_cases hy : y ∈ LinearMap.range (proj b φ r)
  · rw [card_preimages _ _ hy, ← pow_add]
    have hr := rank_proj_lower b hd φ h r
    exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
  · rw [show preimages b φ r y = ∅ by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hy (proj_range.mpr ⟨x, ball_window.mp (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩)]
    simp

lemma preimages_exact (b : Basis (Fin d) F[X] B) (hd : 0 < d) (φ : B →ₗ[F[X]] E)
    [Module.Finite F E] (hs : Function.Surjective φ) {C : ℕ}
    (h : ∀ t x, x ∈ ball b t → φ x = 0 → x ≠ 0 → finrank F E ≤ d * t + C)
    (hr : finrank F E + d * (C + d + 1) ≤ d * r) (y : E) :
    (preimages b φ r y).card = Fintype.card F ^ (d * r - finrank F E) := by
  have he := sat_proj b hd φ hs h hr
  rw [card_preimages _ _ (show y ∈ LinearMap.range (proj b φ r) by simp [he]), he,
    finrank_top]

end
end LCResearch

/-
5. Uniform control of the error in this comparison.
Close records a two-sided bound in natural numbers. Sum the estimates
for prime powers before summing over base primes. The two families have
the same leading contribution from degree-one residue extensions.
-/

namespace LCResearch
open Finset
open scoped Classical
noncomputable section

def Close (x y t : ℕ) : Prop := x ≤ y + t ∧ y ≤ x + t

lemma Close.symm {x y t : ℕ} (h : Close x y t) : Close y x t := ⟨h.2,h.1⟩

lemma Close.trans {x y z s t : ℕ} (h : Close x y s) (g : Close y z t) :
    Close x z (s+t) := by unfold Close at *; omega

lemma Close.mono {x y s t : ℕ} (h : Close x y s) (hle : s ≤ t) :
    Close x y t := by unfold Close at *; omega

lemma Close.mul {x y t : ℕ} (h : Close x y t) (a : ℕ) :
    Close (a*x) (a*y) (a*t) := by
  exact ⟨by rw [← mul_add]; exact Nat.mul_le_mul_left _ h.1,
    by rw [← mul_add]; exact Nat.mul_le_mul_left _ h.2⟩

lemma close_sum {ι : Type} {s : Finset ι} {f g h : ι → ℕ}
    (hc : ∀ i ∈ s, Close (f i) (g i) (h i)) :
    Close (∑ i ∈ s, f i) (∑ i ∈ s, g i) (∑ i ∈ s, h i) := by
  constructor
  · rw [← sum_add_distrib]
    exact sum_le_sum fun i hi => (hc i hi).1
  · rw [← sum_add_distrib]
    exact sum_le_sum fun i hi => (hc i hi).2

lemma sum_pow_sub_bound {q : ℕ} (hq : 1 < q) (n k : ℕ) :
    ∑ i ∈ range k, q ^ (n-i) ≤ q ^ (n+1) + k := by
  have ht : ∑ i ∈ range k, q ^ (n-i) ≤ ∑ i ∈ range (n+1), q ^ (n-i) + k := by
    rcases le_total k (n+1) with h|h
    · exact (sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => Nat.zero_le _)).trans
        (Nat.le_add_right _ _)
    · rw [← sum_sdiff (range_mono h), add_comm (∑ i ∈ range k \ range (n+1), q ^ (n-i))]
      apply Nat.add_le_add_left
      have he (i : ℕ) (hi : i ∈ range k \ range (n+1)) : q ^ (n-i) = 1 := by
        have hh : ¬i < n+1 := mt mem_range.mpr (mem_sdiff.mp hi).2
        rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]
      rw [sum_congr rfl he, sum_const, smul_eq_mul, mul_one]
      exact (card_le_card sdiff_subset).trans_eq (card_range k)
  apply ht.trans
  apply Nat.add_le_add_right
  have hu := sum_range_reflect (fun i => q ^ i) (n+1)
  simp only [Nat.add_sub_cancel] at hu
  rw [hu, Nat.geomSum_eq hq]
  exact (Nat.div_le_self _ _).trans (Nat.sub_le _ _)

lemma tail_bound {q m : ℕ} (hq : 1 < q) (hm : 0 < m) (n : ℕ) :
    ∑ i ∈ range (n/m+1), q ^ (n-(2*m+i)) ≤ (q+4) * q ^ (n-2*m) := by
  simp_rw [← Nat.sub_sub]
  refine (sum_pow_sub_bound hq _ _).trans ?_
  rw [add_mul, pow_succ']
  apply Nat.add_le_add_left
  have ha : n / m + 1 ≤ (n-2*m)+3 := by
    have hh := Nat.div_mul_le_self n m
    by_cases h : n/m ≤ 2
    · omega
    have hc := Nat.le_mul_of_pos_right (n/m-2) hm
    rw [Nat.sub_mul] at hc
    omega
  have he : n - 2*m < q ^ (n-2*m) := Nat.lt_pow_self hq
  omega

lemma valuation_point {v D k : ℕ} (hD : 0 < D) (hv : v ≤ D * k) :
    v ≤ (if 0 < v then 1 else 0) + D * ∑ i ∈ range k, if 2 + D*i ≤ v then 1 else 0 := by
  by_cases hz : v = 0
  · simp [hz]
  rw [if_pos (Nat.pos_of_ne_zero hz)]
  by_cases hv1 : v = 1
  · omega
  let t := (v-2)/D+1
  have ht : t ≤ k := by
    unfold t
    rw [Nat.add_one_le_iff, Nat.div_lt_iff_lt_mul hD, mul_comm]
    omega
  have he : t ≤ ∑ i ∈ range k, if 2 + D*i ≤ v then 1 else 0 := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono ht)
      (fun _ _ _ => Nat.zero_le _))
    have hi (i : ℕ) (h : i ∈ range t) : (if 2 + D*i ≤ v then 1 else 0) = 1 := by
      have h' : i ≤ (v-2)/D := Nat.le_of_lt_succ (mem_range.mp h)
      have h'' := (Nat.le_div_iff_mul_le hD).mp h'
      rw [mul_comm] at h''
      rw [if_pos (by omega)]
    simp [sum_congr rfl hi]
  have hh := Nat.mul_le_mul_left D he
  unfold t at hh
  rw [Nat.mul_add, mul_one] at hh
  have hm := Nat.mod_lt (v-2) hD
  have hm' := Nat.mod_add_div (v-2) D
  omega

lemma valuation_sum {q m n D C : ℕ} (hq : 1 < q) (hm : 0 < m) (hD : 0 < D)
    {ι : Type} (s : Finset ι) (v : ι → ℕ) (hv : ∀ x ∈ s, v x ≤ D * (n/m+1))
    (hcount : ∀ i : ℕ, (s.filter (fun x => 2 + D*i ≤ v x)).card ≤
      C * q ^ (n-(2*m+i))) :
    Close (∑ x ∈ s, v x) (s.filter (fun x => 0 < v x)).card
      (D * C * (q+4) * q ^ (n-2*m)) := by
  constructor
  · refine (sum_le_sum (fun x hx => valuation_point hD (hv x hx))).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_comm (s := s), ← sum_filter, sum_const,
      smul_eq_mul, mul_one]
    apply Nat.add_le_add_left
    rw [mul_assoc D C, mul_assoc]
    apply Nat.mul_le_mul_left
    have h1 := sum_le_sum (s := range (n/m+1)) (fun i _ => hcount i)
    rw [← mul_sum] at h1
    simp only [← sum_filter, sum_const, smul_eq_mul, mul_one]
    exact h1.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left C (tail_bound hq hm n))
  · apply le_trans _ (Nat.le_add_right _ _)
    rw [card_eq_sum_ones]
    exact (sum_le_sum (fun x hx => (mem_filter.mp hx).2)).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _))

end
end LCResearch

namespace LCResearch
open Polynomial Filter Finset UniqueFactorizationMonoid Module
open scoped Classical Topology
noncomputable section

variable {F : Type} [Field F] [Fintype F] {p : F[X]}
variable {A : Type} [CommRing A] [IsDedekindDomain A]
    [Algebra F[X] A] [Module.Finite F[X] A] [Module.Free F[X] A]
    [Algebra F A] [IsScalarTower F F[X] A]
variable {B : Type} [CommRing B] [Algebra F[X] B]
    [Algebra F B] [IsScalarTower F F[X] B] {d : ℕ}

def reduce (φ : B →ₗ[F[X]] A) (I : Ideal A) : B →ₗ[F[X]] (A ⧸ I) :=
  (Ideal.Quotient.mkₐ F[X] I).toLinearMap.comp φ

def multHits (b : Basis (Fin d) F[X] B) (φ : B →ₗ[F[X]] A)
    (u : A) (r : ℕ) (P : Ideal A) (k : ℕ) :=
  ((ball b r).filter fun x => φ x + u ∈ P ^ k).card

def residueMain (F : Type) [Field F] [Fintype F] {A : Type} [CommRing A] [Algebra F[X] A]
    (P : Ideal A) (n m : ℕ) :=
  if baseOnto F P then Fintype.card F ^ (n-m) else 0

def conditions (b : Basis (Fin d) F[X] B) (φ : B →ₗ[F[X]] A)
    (u : A) (C D : ℕ) (p : F[X]) (P : Ideal A) : Prop :=
  (C < p.natDegree → baseOnto F P → Function.Surjective (reduce φ P)) ∧
  (∀ (k : ℕ), 0 < k → ∀ x : B, φ x + u ∈ P ^ k →
    ∀ t y, y ∈ ball b t → y ≠ 0 → φ y ∈ P ^ k →
      p.natDegree ≤ d*t+C ∧
      (¬baseOnto F P → 2*p.natDegree ≤ d*t+C) ∧
      (∀ i, 2+D*i ≤ k → 2*p.natDegree+i ≤ d*t+C))

omit [IsDedekindDomain A] [Module.Finite F[X] A] [Module.Free F[X] A]
  [Algebra F A] [IsScalarTower F F[X] A] [Algebra F B] [IsScalarTower F F[X] B]
  [Fintype F] in
lemma reduce_zero {φ : B →ₗ[F[X]] A} {I : Ideal A} {y : B} :
    reduce φ I y = 0 ↔ φ y ∈ I := Ideal.Quotient.eq_zero_iff_mem

omit [IsDedekindDomain A] [Module.Finite F[X] A] [Module.Free F[X] A]
  [Algebra F A] [IsScalarTower F F[X] A] [Algebra F B] [IsScalarTower F F[X] B] in
lemma hits_eq (b : Basis (Fin d) F[X] B) (φ : B →ₗ[F[X]] A)
    (u : A) (r : ℕ) (P : Ideal A) (k : ℕ) :
    multHits b φ u r P k =
      (preimages b (reduce φ (P^k)) r (-(Ideal.Quotient.mk (P^k) u))).card := by
  unfold multHits preimages
  congr 1
  apply filter_congr
  intro x _
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, eq_neg_iff_add_eq_zero]
  rfl

variable {b : Basis (Fin d) F[X] B} {φ : B →ₗ[F[X]] A} {u : A} {P : Ideal A}
    {r C D : ℕ}

omit [IsDedekindDomain A] [Module.Finite F[X] A] [Module.Free F[X] A] in
lemma hits_upper (hd : 0 < d) (k m : ℕ)
    (hh : ∀ x, φ x + u ∈ P ^ k → ∀ t y, y ∈ ball b t → y ≠ 0 →
      φ y ∈ P ^ k → m ≤ d*t+C) :
    multHits b φ u r P k ≤ Fintype.card F ^ (C+d) * Fintype.card F ^ (d*r-m) := by
  by_cases hx : ∃ x, φ x + u ∈ P ^ k
  · obtain ⟨x,hx⟩ := hx
    rw [hits_eq]
    exact preimages_upper b hd _ (fun t y hy hy0 hne => hh x hx t y hy hne
      (reduce_zero.mp hy0)) _ _
  · have h0 : (ball b r).filter (fun x => φ x + u ∈ P ^ k) = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun x h => hx ⟨x, (mem_filter.mp h).2⟩)
    rw [multHits, h0, card_empty]; exact Nat.zero_le _

def gap (d C : ℕ) := d * (C+d+1)
def firstCost (d C : ℕ) := C+d + (2*C + gap d C)

omit [Module.Free F[X] A] in
lemma first_compare (hd : 0 < d) (hp : goodPrime p) (hP : P ∈ above A p)
    (hc : conditions b φ u C D p P) (r : ℕ) :
    Close (multHits b φ u r P 1) (residueMain F P (d*r) p.natDegree)
      (Fintype.card F ^ firstCost d C * Fintype.card F ^ (d*r-2*p.natDegree)) := by
  have hq : 0 < Fintype.card F := Fintype.card_pos
  have hcost : C+d ≤ firstCost d C := by unfold firstCost; omega
  by_cases ho : baseOnto F P
  · rw [residueMain, if_pos ho]
    by_cases he : C < p.natDegree ∧ p.natDegree + gap d C ≤ d*r
    · have hs := hc.1 he.1 ho
      have hr := (residue_size hp hP).2.1 ho
      have hh : finrank F (A ⧸ P) = p.natDegree := hr
      have := finite_quot_A F (I := P) (prime_above hP).ne_zero
      have : Module.Finite F (A ⧸ P) := Module.Finite.of_finite
      obtain ⟨x,hx⟩ := hs (-(Ideal.Quotient.mk P u))
      have ha : φ x + u ∈ P ^ 1 := by
        rw [pow_one, ← Ideal.Quotient.eq_zero_iff_mem, map_add]
        exact eq_neg_iff_add_eq_zero.mp hx
      have hb (t : ℕ) (y : B) (hy : y ∈ ball b t) (hz : reduce φ P y = 0) (hne : y ≠ 0) :
          finrank F (A ⧸ P) ≤ d*t+C := by
        rw [hh]
        exact (hc.2 1 (by decide) x ha t y hy hne
          (by rw [pow_one]; exact reduce_zero.mp hz)).1
      rw [hits_eq, pow_one, preimages_exact b hd _ hs hb (by rw [hh]; exact he.2), hh]
      exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    · have hmain : d*r - p.natDegree ≤ 2*C + gap d C + (d*r-2*p.natDegree) := by omega
      have h1 := hits_upper (r := r) (P := P) (φ := φ) (u := u) (b := b) (C := C)
        hd 1 p.natDegree (fun x hx t y hy hne h => (hc.2 1 (by decide) x hx t y hy hne h).1)
      rw [← pow_add]
      rw [← pow_add] at h1
      unfold firstCost
      exact ⟨(h1.trans (Nat.pow_le_pow_right hq (by omega))).trans (Nat.le_add_left _ _),
        (Nat.pow_le_pow_right hq (by omega)).trans (Nat.le_add_left _ _)⟩
  · rw [residueMain, if_neg ho, Close, zero_add]
    refine ⟨?_, Nat.zero_le _⟩
    have h1 := hits_upper (r := r) (P := P) (φ := φ) (u := u) (b := b) (C := C)
      hd 1 (2*p.natDegree) (fun x hx t y hy hne h =>
        (hc.2 1 (by decide) x hx t y hy hne h).2.1 ho)
    exact h1.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq hcost))

def errorFactor (q d C D : ℕ) :=
  D * q ^ (C+d) * (q+4) + q ^ firstCost d C

lemma ord_compare (hd : 0 < d) (hD : 0 < D) (hp : goodPrime p) (hP : P ∈ above A p)
    (hc : conditions b φ u C D p P)
    (hz : ∀ x ∈ ball b r, φ x + u ≠ 0)
    (hdeg : ∀ x ∈ ball b r, (Algebra.norm F[X] (φ x + u)).natDegree ≤ D * (d*r)) :
    Close (∑ x ∈ ball b r, ord P (principal (φ x + u))) (residueMain F P (d*r) p.natDegree)
      (errorFactor (Fintype.card F) d C D * Fintype.card F ^ (d*r-2*p.natDegree)) := by
  let v (x : B) := ord P (principal (φ x + u))
  have hp0 := hp.1.natDegree_pos
  have hpr := prime_above hP
  have he (k : ℕ) :
      ((ball b r).filter (fun x => k ≤ v x)).card = multHits b φ u r P k := by
    unfold multHits
    congr 1
    exact filter_congr (fun x hx => ord_pr_iff hpr (hz x hx))
  have hv (x : B) (hx : x ∈ ball b r) : v x ≤ D * (d*r/p.natDegree+1) := by
    have h1 : v x * p.natDegree ≤ D * (d*r) := by
      refine le_trans ?_ ((qdeg_le_norm F (hz x hx) ((ord_pr_iff hpr
        (hz x hx) (k := v x)).mp le_rfl)).trans (hdeg x hx))
      rw [qdeg_pow hpr]
      exact Nat.mul_le_mul_left _ (residue_size hp hP).1
    have ht : d*r < (d*r/p.natDegree + 1) * p.natDegree :=
      (Nat.div_lt_iff_lt_mul hp0).mp (Nat.lt_succ_self _)
    apply Nat.le_of_mul_le_mul_right _ hp0
    rw [mul_assoc D]
    exact h1.trans (Nat.mul_le_mul_left D ht.le)
  have hcount (i : ℕ) : ((ball b r).filter (fun x => 2+D*i ≤ v x)).card ≤
      Fintype.card F ^ (C+d) * Fintype.card F ^ (d*r-(2*p.natDegree+i)) := by
    rw [he]
    exact hits_upper hd _ _ (fun x hx t y hy hne h =>
      (hc.2 _ (by omega) x hx t y hy hne h).2.2 i le_rfl)
  have h1 := valuation_sum Fintype.one_lt_card hp0 hD (ball b r) v hv hcount
  have ha : ((ball b r).filter fun x => 0 < v x).card = multHits b φ u r P 1 := he 1
  rw [ha] at h1
  rw [errorFactor, add_mul]
  exact h1.trans (first_compare hd hp hP hc r)

end
end LCResearch

namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical Topology
noncomputable section

variable {F : Type} [Field F] [Fintype F] {p : F[X]}
variable {A : Type} [CommRing A] [IsDedekindDomain A]
    [Algebra F[X] A] [Module.Finite F[X] A] [Module.Free F[X] A]
    [Algebra F A] [IsScalarTower F F[X] A]
variable {B : Type} [CommRing B] [Algebra F[X] B]
    [Algebra F B] [IsScalarTower F F[X] B] {d r C D n K G : ℕ}

lemma ps_convolution (F : Type) [Field F] [Fintype F] (K : ℕ) :
    ∑ p ∈ ps F K, p.natDegree * Fintype.card F ^ (K-2*p.natDegree) ≤
      (2*Fintype.card F+1) * Fintype.card F ^ K := by
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  rw [sum_ps_eq]
  have h (i : ℕ) (hi : i ∈ range (K+1)) :
      ∑ p ∈ pdeg F i, p.natDegree * q ^ (K-2*p.natDegree) ≤ q ^ (K-i) + q ^ i := by
    have he : ∑ p ∈ pdeg F i, p.natDegree * q ^ (K-2*p.natDegree) =
        (∑ p ∈ pdeg F i, p.natDegree) * q ^ (K-2*i) := by
      rw [sum_mul]
      refine sum_congr rfl fun p hp => ?_
      rw [(mem_pdeg.mp hp).2]
    rw [he]
    refine (Nat.mul_le_mul_right _ (pdeg_bound F i)).trans ?_
    change q ^ i * q ^ (K-2*i) ≤ _
    rw [← pow_add]
    by_cases hh : 2*i ≤ K
    · rw [show i + (K - 2*i) = K-i by omega]
      exact Nat.le_add_right .. 
    · rw [Nat.sub_eq_zero_of_le (by omega), add_zero]
      exact Nat.le_add_left ..
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib]
  have ht := sum_pow_sub_bound hq K (K+1)
  have ht' : ∑ i ∈ range (K+1), q ^ i ≤ q ^ (K+1) := by
    rw [Nat.geomSum_eq hq]
    exact (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  change _ ≤ (2*q+1)*q^K
  have hk : K < q ^ K := Nat.lt_pow_self hq
  rw [pow_succ'] at ht ht'
  rw [add_mul, one_mul, mul_assoc]
  omega

lemma close_rescale {q n m K G E x : ℕ} (hq : 1 < q) (hn : n ≤ K) (hg : K ≤ n+G)
    (P : Prop) [Decidable P]
    (h : Close x (if P then q ^ (n-m) else 0) (E*q^(n-2*m))) :
    Close (q ^ (K-n) * x) (if P then q ^ (K-m) else 0)
      ((E+1)*q^G*q^(K-2*m)) := by
  have hp := hq.trans' (show 0 < 1 from by decide)
  have he := h.mul (q ^ (K-n))
  have hw : q ^ (K-n) * (E*q^(n-2*m)) ≤ E*q^G*q^(K-2*m) := by
    rw [← mul_assoc, mul_comm _ E]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by omega)))
      (Nat.pow_le_pow_right hp (by omega))
  have ha : Close (q ^ (K-n) * (if P then q^(n-m) else 0)) (if P then q ^ (K-m) else 0)
      (q^G*q^(K-2*m)) := by
    split
    · rw [← pow_add]
      by_cases hm : m ≤ n
      · rw [show K-n+(n-m)=K-m by omega]
        exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
      · rw [← pow_add]
        exact ⟨(Nat.pow_le_pow_right hp (by omega)).trans (Nat.le_add_left _ _),
          (Nat.pow_le_pow_right hp (by omega)).trans (Nat.le_add_left _ _)⟩
    · simp [Close]
  exact ((he.mono hw).trans ha).mono (by ring_nf; omega)

def expectedPrime (A : Type) [CommRing A] [IsDedekindDomain A]
    [Algebra F[X] A] [Module.Finite F[X] A] [Module.Free F[X] A] (K : ℕ) (p : F[X]) :=
  ∑ P ∈ above A p, weight p P * residueMain F P K p.natDegree

def expected (F A : Type) [Field F] [Fintype F] [CommRing A] [IsDedekindDomain A]
    [Algebra F[X] A] [Module.Finite F[X] A] [Module.Free F[X] A] (K : ℕ) :=
  ∑ p ∈ ps F K, p.natDegree * expectedPrime A K p

def cost (F A : Type) [Field F] [Fintype F] [CommRing A] [IsDedekindDomain A]
    [Algebra F[X] A] (d C D G : ℕ) :=
  finrank F[X] A * ((errorFactor (Fintype.card F) d C D+1) * Fintype.card F ^ G)

variable {b : Basis (Fin d) F[X] B} {φ : B →ₗ[F[X]] A} {u : A}

lemma prime_comparison (hd : 0 < d) (hD : 0 < D) (hp : goodPrime p)
    (hc : ∀ P ∈ above A p, conditions b φ u C D p P)
    (hz : ∀ x ∈ ball b r, φ x + u ≠ 0)
    (hdeg : ∀ x ∈ ball b r, (Algebra.norm F[X] (φ x + u)).natDegree ≤ D * (d*r))
    (hn : d*r ≤ K) (hg : K ≤ d*r+G) :
    Close (Fintype.card F ^ (K-d*r) * ∑ x ∈ ball b r, ord p (Algebra.norm F[X] (φ x + u)))
      (expectedPrime A K p) (cost F A d C D G * Fintype.card F ^ (K-2*p.natDegree)) := by
  let q := Fintype.card F
  let E := errorFactor q d C D
  have hl (P : Ideal A) (hP : P ∈ above A p) :=
    (close_rescale Fintype.one_lt_card hn hg (baseOnto F P)
      (ord_compare hd hD hp hP (hc P hP) hz hdeg)).mul (weight p P)
  have h := close_sum hl
  have ha : q ^ (K-d*r) * (∑ x ∈ ball b r, ord p (Algebra.norm F[X] (φ x + u))) =
      ∑ P ∈ above A p, weight p P * (q ^ (K-d*r) *
        ∑ x ∈ ball b r, ord P (principal (φ x + u))) := by
    rw [sum_congr rfl (fun x hx => norm_factorization hp (hz x hx)), sum_comm, mul_sum]
    exact sum_congr rfl fun P _ => by rw [← mul_sum]; ring
  rw [ha]
  apply h.mono
  rw [← sum_mul]
  refine (Nat.mul_le_mul_right _ (sum_weights_le A hp)).trans_eq ?_
  unfold cost
  ring

lemma family_comparison (hd : 0 < d) (hD : 0 < D)
    (hc : ∀ p : F[X], goodPrime p → ∀ P ∈ above A p, conditions b φ u C D p P)
    (hz : ∀ x ∈ ball b r, φ x + u ≠ 0)
    (hdeg : ∀ x ∈ ball b r, (Algebra.norm F[X] (φ x + u)).natDegree ≤ D * (d*r))
    (hn : d*r ≤ K) (hg : K ≤ d*r+G) :
    Close (Fintype.card F ^ (K-d*r) * ∑ x ∈ ball b r, small K (Algebra.norm F[X] (φ x + u)))
      (expected F A K) (cost F A d C D G * (2*Fintype.card F+1) * Fintype.card F ^ K) := by
  have hl (p : F[X]) (hp : p ∈ ps F K) :=
    (prime_comparison hd hD (mem_ps.mp hp).1 (hc p (mem_ps.mp hp).1) hz hdeg hn hg).mul
      p.natDegree
  have h := close_sum hl
  unfold small
  rw [sum_comm, mul_sum]
  have he (p : F[X]) (_ : p ∈ ps F K) :
      Fintype.card F ^ (K-d*r) * (∑ x ∈ ball b r, ord p (Algebra.norm F[X] (φ x + u)) * p.natDegree) =
      p.natDegree * (Fintype.card F ^ (K-d*r) * ∑ x ∈ ball b r, ord p (Algebra.norm F[X] (φ x + u))) := by
    rw [← sum_mul]; ring
  rw [sum_congr rfl he]
  apply h.mono
  rw [mul_assoc (cost F A d C D G)]
  refine le_trans ?_ (Nat.mul_le_mul_left _ (ps_convolution F K))
  rw [mul_sum]
  exact sum_le_sum fun p hp => le_of_eq (by ring)

end
end LCResearch

namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical Topology
noncomputable section

variable {F : Type} [Field F] [Fintype F]
variable {A : Type} [CommRing A] [IsDedekindDomain A]
    [Algebra F[X] A] [Module.Finite F[X] A] [Module.Free F[X] A]
    [Algebra F A] [IsScalarTower F F[X] A]
variable {d r K : ℕ}

lemma full_conditions (b : Basis (Fin d) F[X] A) (u : A) (p : F[X]) (hp : goodPrime p)
    (P : Ideal A) (hP : P ∈ above A p) :
    conditions b LinearMap.id u (d * complexity b) 2 p P := by
  constructor
  · intro _ _
    exact Ideal.Quotient.mk_surjective
  intro k hk _ _ t y hy hy0 he
  have hi := qdeg_le_norm F hy0 (show y ∈ P^k from he)
  rw [qdeg_pow (prime_above hP)] at hi
  have h := hi.trans (norm_upper b (mem_ball.mp hy))
  rw [mul_add] at h
  obtain ⟨h1,_,h2⟩ := residue_size hp hP
  refine ⟨h1.trans ((Nat.le_mul_of_pos_left _ hk).trans h),
    fun ha => (h2 ha).trans ((Nat.le_mul_of_pos_left _ hk).trans h), ?_⟩
  intro i hi
  have ha := (Nat.mul_le_mul hi h1).trans h
  have hb := Nat.le_mul_of_pos_right (2*i) hp.1.natDegree_pos
  rw [add_mul] at ha
  omega

lemma full_comparison (b : Basis (Fin d) F[X] A) (hd : 0 < d)
    (he : d * (r + complexity b) ≤ K) (he' : K ≤ d * (r + complexity b) + d)
    (hr : complexity b ≤ r) :
    Close (expected F A K) (K * Fintype.card F ^ K)
      ((cost F A d (d*complexity b) 2 (d*complexity b+d) * (2*Fintype.card F+1) + d) *
        Fintype.card F ^ K) := by
  have hdg (x : A) (hx : x ∈ ball b r) :
      (Algebra.norm F[X] (LinearMap.id (R := F[X]) x + offset b r)).natDegree =
        d * (r + complexity b) := by
    rw [LinearMap.id_apply, add_comm]
    exact norm_offset b hd (mem_ball.mp hx)
  have hz (x : A) (hx : x ∈ ball b r) : LinearMap.id (R := F[X]) x + offset b r ≠ 0 := by
    intro h
    have h1 := hdg x hx
    rw [h, Algebra.norm_zero, natDegree_zero] at h1
    exact (Nat.mul_pos hd (show 0 < r + complexity b by unfold complexity; omega)).ne h1
  have hu (x : A) (hx : x ∈ ball b r) :
      (Algebra.norm F[X] (LinearMap.id (R := F[X]) x + offset b r)).natDegree ≤ 2 * (d*r) := by
    rw [hdg x hx, mul_add]
    have := Nat.mul_le_mul_left d hr
    omega
  have hl : d * r ≤ K := (Nat.mul_le_mul_left d (Nat.le_add_right r _)).trans he
  have hg : K ≤ d*r + (d*complexity b+d) := by rwa [mul_add, add_assoc] at he'
  have hh := (family_comparison hd (by decide) (full_conditions b (offset b r)) hz hu hl hg).symm
  have hv (x : A) (hx : x ∈ ball b r) :
      small K (Algebra.norm F[X] (LinearMap.id (R := F[X]) x + offset b r)) = d * (r + complexity b) :=
    (small_eq ((hdg x hx).trans_le he)).trans (hdg x hx)
  rw [sum_congr rfl hv, sum_const, smul_eq_mul, card_ball, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel hl, mul_comm (Fintype.card F ^ K)] at hh
  rw [add_mul]
  apply hh.trans
  exact ⟨(Nat.mul_le_mul_right _ he).trans (Nat.le_add_right ..),
    (Nat.mul_le_mul_right _ he').trans_eq (by rw [add_mul])⟩

lemma expected_bound (b : Basis (Fin d) F[X] A) (hd : 0 < d) :
    ∃ L : ℕ, ∀ᶠ K in atTop,
      Close (expected F A K) (K * Fintype.card F ^ K) (L * Fintype.card F ^ K) := by
  refine ⟨cost F A d (d*complexity b) 2 (d*complexity b+d) * (2*Fintype.card F+1) + d, ?_⟩
  filter_upwards [eventually_ge_atTop ((2*complexity b)*d)] with K hK
  have hh := (Nat.le_div_iff_mul_le hd).mpr hK
  have he : K/d-complexity b + complexity b = K/d := Nat.sub_add_cancel (by omega)
  apply full_comparison b hd (r := K/d - complexity b)
  · rw [he]; exact Nat.mul_div_le .. 
  · rw [he]
    have := Nat.mod_lt K hd
    have := Nat.mod_add_div K d
    omega
  · omega

end
end LCResearch

/-
6. Apply the comparison to aQ minus an integral multiple of a root.
A fixed conductor clears the difference between the generated order
and the integral closure. This controls the reduction maps even when
the chosen polynomial is not monic.
-/

namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical Topology
noncomputable section

variable {F : Type} [Field F] [Fintype F] {p a c : F[X]}
variable {A : Type} [CommRing A] [IsDedekindDomain A]
    [Algebra F[X] A] [Module.Finite F[X] A] [Module.Free F[X] A]
    [Algebra F A] [IsScalarTower F F[X] A]
variable {P : Ideal A} {θ : A} {k : ℕ}

def Conductor (c : F[X]) (θ : A) : Prop :=
  ∀ z : A, ∃ g : F[X][X], aeval θ g = algebraMap F[X] A c * z

def times (A : Type) [CommRing A] [Algebra F[X] A] (a : F[X]) : F[X] →ₗ[F[X]] A :=
  (Algebra.linearMap F[X] A).comp (LinearMap.mulLeft F[X] a)

def translate (a : F[X]) (θ : A) (n : ℕ) := times A a (X ^ n) - θ

omit [Fintype F] [IsDedekindDomain A] [Module.Finite F[X] A] [Module.Free F[X] A]
    [Algebra F A] [IsScalarTower F F[X] A] in
lemma times_apply (A : Type) [CommRing A] [Algebra F[X] A] (a x : F[X]) :
    times A a x = algebraMap F[X] A (a*x) := rfl

omit [Fintype F] [Module.Finite F[X] A] [Module.Free F[X] A]
    [Algebra F A] [IsScalarTower F F[X] A] in
lemma inv_base (hp : goodPrime p) (hP : P ∈ above A p) (ha : a ≠ 0)
    (hl : a.natDegree < p.natDegree) (k : ℕ) :
    ∃ v : F[X], algebraMap F[X] (A ⧸ P^k) (v*a) = 1 := by
  have hcop := hp.1.coprime_iff_not_dvd.mpr
    (show ¬ p ∣ a from fun h => hl.not_ge (natDegree_le_of_dvd h ha))
  obtain ⟨s,v,he⟩ := hcop.pow_left (m := k)
  have h0 : algebraMap F[X] A p ∈ P := by
    rw [← Ideal.mem_under, ← under_above hp hP]
    exact Ideal.mem_span_singleton.mpr dvd_rfl
  have hh : algebraMap F[X] (A ⧸ P^k) (p^k) = 0 := by
    change Ideal.Quotient.mk (P^k) (algebraMap F[X] A (p^k)) = 0
    rw [map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow h0 k
  have h1 := congrArg (algebraMap F[X] (A ⧸ P^k)) he
  rw [map_add, map_mul _ s, hh, mul_zero, zero_add, map_one] at h1
  exact ⟨v,h1⟩

omit [Fintype F] [Module.Finite F[X] A] [Module.Free F[X] A]
    [Algebra F A] [IsScalarTower F F[X] A] in
lemma hit_onto (hp : goodPrime p) (hP : P ∈ above A p) (hc : c ≠ 0)
    (hgen : Conductor c θ) (hl : c.natDegree < p.natDegree)
    {v : F[X]} (hh : algebraMap F[X] A v - θ ∈ P^k) : baseOnto F (P^k) := by
  let π := Ideal.Quotient.mkₐ F[X] (P^k)
  have hθ : π θ = algebraMap F[X] (A ⧸ P^k) v := by
    rw [← π.commutes]
    exact (Ideal.Quotient.eq.mpr hh).symm
  obtain ⟨s,hs⟩ := inv_base hp hP hc hl k
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective F[X] (P^k) z
  obtain ⟨g,hg⟩ := hgen x
  have h1 := congrArg π hg
  rw [← aeval_algHom_apply, hθ, aeval_algebraMap_apply, coe_aeval_eq_eval, map_mul, π.commutes] at h1
  refine ⟨s * g.eval v, ?_⟩
  rw [map_mul, h1, ← mul_assoc, ← map_mul, hs, one_mul]

omit [Module.Free F[X] A] [IsScalarTower F F[X] A] in
lemma onto_deg {I : Ideal A} (hI : I ≠ ⊥) (ho : baseOnto F I) {z : F[X]}
    (hz : z ≠ 0) (he : algebraMap F[X] A z ∈ I) :
    qdeg F I ≤ z.natDegree := by
  let g := algebraMap F[X] (A ⧸ I)
  have hh (x : F[X]) (hx : x ∈ principal z) : g x = 0 := by
    obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton.mp hx
    have h0 : g z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr he
    rw [map_mul, h0, zero_mul]
  have hsurj := Ideal.Quotient.lift_surjective_of_surjective (principal z) hh ho
  have := poly_fin_quot F
  have : Finite (F[X] ⧸ principal z) := Ring.HasFiniteQuotients.finiteQuotient (pr_ne hz)
  have hle := Nat.card_le_card_of_surjective _ hsurj
  rw [card_A F hI, card_A F (pr_ne hz)] at hle
  have ha := (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp hle
  exact ha.trans_eq finrank_quotient_span_eq_natDegree

def inputCost (a c : F[X]) := 2*c.natDegree + a.natDegree

lemma input_conditions (ha : a ≠ 0) (hc : c ≠ 0) (hgen : Conductor c θ)
    {D : ℕ} (hD : finrank F[X] A ≤ D) (n : ℕ)
    (p : F[X]) (hp : goodPrime p) (P : Ideal A) (hP : P ∈ above A p) :
    conditions (Basis.singleton (Fin 1) F[X]) (times A a) (translate a θ n)
      (inputCost a c) D p P := by
  have hd : 0 < finrank F[X] A := Module.finrank_pos
  have hpr := prime_above hP
  have hm := hp.1.natDegree_pos
  have hl := (residue_size hp hP).1
  constructor
  · intro h ho w
    obtain ⟨s,hs⟩ := inv_base hp hP ha (by unfold inputCost at h; omega) 1
    rw [pow_one] at hs
    obtain ⟨v, rfl⟩ := ho w
    refine ⟨s*v, ?_⟩
    change algebraMap F[X] (A ⧸ P) (a*(s*v)) = _
    rw [← mul_assoc, mul_comm a s, map_mul, hs, one_mul]
  intro k hk x hx t y hy hy0 he
  have hZ : a*y ≠ 0 := mul_ne_zero ha hy0
  have he' : algebraMap F[X] A (a*y) ∈ P^k := he
  have hny : y.natDegree < t := (natDegree_lt_iff_degree_lt hy0).mpr
    (by simpa using mem_ball.mp hy 0)
  have hmul := Nat.mul_le_mul_left k hl
  have hg (i : ℕ) (hle : 2+D*i ≤ k) : 2*p.natDegree+i ≤ k*p.natDegree := by
    have hh := Nat.mul_le_mul_right p.natDegree hle
    have h1 := Nat.le_mul_of_pos_right (D*i) hm
    have h2 := Nat.le_mul_of_pos_left i (hd.trans_le hD)
    rw [add_mul] at hh
    omega
  have hv : algebraMap F[X] A (a*x + a*X^n) - θ ∈ P^k := by
    rw [map_add, add_sub_assoc]
    exact hx
  unfold inputCost
  rw [one_mul]
  by_cases hgood : c.natDegree < p.natDegree
  · have ho := hit_onto hp hP hc hgen hgood hv
    have hb := onto_deg (pow_ne_zero k hpr.ne_zero) ho hZ he'
    rw [qdeg_pow hpr, natDegree_mul ha hy0] at hb
    have h1 := Nat.le_mul_of_pos_left p.natDegree hk
    have hn : baseOnto F P := by
      have h := hit_onto hp hP hc hgen hgood (k := 1) (v := a*x + a*X^n)
        (by rw [pow_one]; exact Ideal.pow_le_self hk.ne' hv)
      rwa [pow_one] at h
    exact ⟨by omega, fun h => (h hn).elim, fun i hi => by have := hg i hi; omega⟩
  · have hne : algebraMap F[X] A (a*y) ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective F[X] A)).mpr hZ
    have hb := qdeg_le_norm F hne he'
    rw [qdeg_pow hpr, Algebra.norm_algebraMap, natDegree_pow, natDegree_mul ha hy0] at hb
    refine ⟨by omega, fun _ => by omega, ?_⟩
    intro i hi
    have h1 := Nat.le_mul_of_pos_right k hm
    have h2 := Nat.mul_le_mul_right i hD
    have h3 : finrank F[X] A * i ≤ finrank F[X] A * (a.natDegree + y.natDegree) := by omega
    have h4 := Nat.le_of_mul_le_mul_left h3 hd
    omega

end
end LCResearch

namespace LCResearch
open Polynomial Filter Finset UniqueFactorizationMonoid
open scoped Topology Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F] {n : ℕ} {f : F[X][X]}

lemma input_eval_degrees (hd : 0 < f.natDegree) :
    ∀ᶠ n : ℕ in atTop, ∀ u ∈ inputs F n,
    (f.eval u).natDegree = f.leadingCoeff.natDegree + f.natDegree * n := by
  filter_upwards [eventually_gt_atTop (height f)] with n hn u hu
  have he := (mem_inputs.mp hu).2
  rw [eval_deg hd (by rwa [he]), he]

lemma input_eval_bound (hd : 0 < f.natDegree) :
    ∀ᶠ n : ℕ in atTop, ∀ u ∈ inputs F n, (f.eval u).natDegree ≤ (f.natDegree + 1) * n := by
  filter_upwards [input_eval_degrees hd, eventually_ge_atTop f.leadingCoeff.natDegree]
    with n he hn u hu
  rw [he _ hu, add_mul, one_mul]
  omega

lemma values_ne_zero (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    ∀ z ∈ values f n, z ≠ 0 := by
  intro z hz
  obtain ⟨u, _, rfl⟩ := mem_image.mp hz
  exact eval_ne_zero hf hd _

def size (F : Type) [Fintype F] (n : ℕ) : ℝ := (n : ℝ) * (Fintype.card F : ℝ) ^ n

omit [Field F] in
lemma size_pos [Nonempty F] (hn : 0 < n) : 0 < size F n := by
  unfold size; positivity

lemma input_deg_limit (hd : 0 < f.natDegree) :
    Tendsto (fun n : ℕ => ((∑ u ∈ inputs F n, (f.eval u).natDegree : ℕ) : ℝ) /
      size F n) atTop (𝓝 (f.natDegree : ℝ)) := by
  have h : Tendsto (fun n : ℕ => ((f.leadingCoeff.natDegree : ℝ) / n + f.natDegree))
      atTop (𝓝 (f.natDegree : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (f.leadingCoeff.natDegree : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ)) |>.add_const (f.natDegree : ℝ)
  apply h.congr'
  filter_upwards [input_eval_degrees hd, eventually_gt_atTop 0] with n he hn
  rw [sum_congr rfl he, sum_const, smul_eq_mul, card_inputs]
  simp only [size, Nat.cast_mul, Nat.cast_pow, Nat.cast_add]
  have hp : 0 < (Fintype.card F : ℝ) := by positivity
  field_simp

omit [Field F] in
lemma size_negligible [Nonempty F] {a : ℕ → ℕ} (C : ℕ)
    (h : ∀ᶠ n : ℕ in atTop, a n ≤ C * Fintype.card F ^ n) :
    Tendsto (fun n => (a n : ℝ) / size F n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (C : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall fun n => by dsimp [size]; positivity
  filter_upwards [h, eventually_gt_atTop 0] with n hn hn'
  unfold size
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := (Nat.cast_le (α := ℝ)).mpr hn
  rw [Nat.cast_mul, Nat.cast_pow] at hh
  exact (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg n)).trans_eq (by ring)

lemma small_lcm_limit (hf : Irreducible f) (hd : 2 ≤ f.natDegree) (b : ℕ) :
    Tendsto (fun n : ℕ => (small (n+b) ((values f n).lcm id) : ℝ) /
      size F n) atTop (𝓝 0) := by
  apply size_negligible (4 * (f.natDegree + 1) * (Fintype.card F ^ (b+1)))
  filter_upwards [input_eval_bound (f := f) (by omega)] with n hn
  rw [mul_assoc, ← pow_add, show b + 1 + n = n + b + 1 by omega]
  apply small_lcm (values_ne_zero hf hd)
  intro z hz
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
  exact (hn u hu).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

def large (n : ℕ) (z : F[X]) := z.natDegree - small n z

lemma sum_large {s : Finset F[X]} (n : ℕ) :
    ((∑ z ∈ s, large n z : ℕ) : ℝ) =
       ((∑ z ∈ s, z.natDegree : ℕ) : ℝ) - ((∑ z ∈ s, small n z : ℕ) : ℝ) := by
  simp only [Nat.cast_sum, large, Nat.cast_sub (small_le _ _), sum_sub_distrib]

def SmallEstimate (f : F[X][X]) (b : ℕ) : Prop :=
    Tendsto (fun n : ℕ => ((∑ u ∈ inputs F n, small (n+b) (f.eval u) : ℕ) : ℝ) /
      size F n) atTop (𝓝 1)

lemma large_limit (hd : 0 < f.natDegree) {b : ℕ} (hm : SmallEstimate f b) :
    Tendsto (fun n : ℕ => (symmetries f).card *
      ((∑ z ∈ values f n, large (n + b) z : ℕ) : ℝ) / size F n)
      atTop (𝓝 ((f.natDegree : ℝ) - 1)) := by
  have h := weighted_limit hd (fun n z => large (n+b) z) (f.natDegree + 1) (by
    filter_upwards [input_eval_bound hd] with n hn u hu
    exact (Nat.sub_le _ _).trans (hn _ hu))
  have hi := (input_deg_limit hd).sub hm
  have hl := hi.sub h
  rw [sub_zero] at hl
  apply hl.congr'
  filter_upwards with n
  simp only [size, large, Nat.cast_sum, Nat.cast_sub (small_le _ _), sum_sub_distrib, sub_div]
  ring

lemma restored_limit (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    {b : ℕ} (hm : SmallEstimate f b) :
    Tendsto (fun n : ℕ =>
      (((values f n).lcm id).natDegree + (loss (values f n) (n + b) : ℝ)) /
        ((f.natDegree - 1 : ℝ) * n * (Fintype.card F : ℝ) ^ n / (symmetries f).card))
      atTop (𝓝 1) := by
  have h0 : 0 < f.natDegree := by omega
  have h1 : (f.natDegree : ℝ) - 1 ≠ 0 := by
    have h' : (2 : ℝ) ≤ f.natDegree := by exact_mod_cast hd
    linarith
  have h := ((large_limit h0 hm).add
    ((small_lcm_limit hf hd b).const_mul ((symmetries f).card : ℝ))).div_const
      ((f.natDegree : ℝ) - 1)
  rw [mul_zero, add_zero, div_self h1] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he := congrArg (Nat.cast : ℕ → ℝ) (restored_exact (s := values f n) (values_ne_zero hf hd) (n+b))
  simp only [Nat.cast_add] at he
  rw [sum_large]
  have h2 : (0 : ℝ) < (symmetries f).card := by exact_mod_cast symmetries_pos h0
  have h3 : 0 < (Fintype.card F : ℝ) := by positivity
  have ha := eq_sub_of_add_eq he
  rw [ha, size]
  field_simp
  ring

end
end LCResearch

namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical Topology
noncomputable section

variable {F : Type} [Field F] [Fintype F] {f : F[X][X]}
variable {A : Type} [CommRing A] [IsDedekindDomain A]
    [Algebra F[X] A] [Module.Finite F[X] A] [Module.Free F[X] A]
    [Algebra F A] [IsScalarTower F F[X] A]

lemma input_sum (n : ℕ) (w : F[X] → ℕ) :
    ∑ u ∈ inputs F n, w u = ∑ x ∈ ball (Basis.singleton (Fin 1) F[X]) n, w (X^n+x) := by
  have hb : ball (Basis.singleton (Fin 1) F[X]) n = box F n := by
    ext u; simp [mem_ball, mem_box]
  rw [hb, inputs, sum_image (add_right_injective (X^n : F[X])).injOn]

def normValue (a : F[X]) (θ : A) (Q : F[X]) : F[X] :=
  Algebra.norm F[X] (times A a Q - θ)

lemma norm_average {a c : F[X]} (ha : a ≠ 0) (hc : c ≠ 0) {θ : A} (hgen : Conductor c θ)
    {D : ℕ} (hD : finrank F[X] A ≤ D)
    (hb : ∀ᶠ n : ℕ in atTop, ∀ Q ∈ inputs F n,
      normValue a θ Q ≠ 0 ∧ (normValue a θ Q).natDegree ≤ D*n)
    (g : ℕ) :
    ∃ M : ℕ, ∀ᶠ n : ℕ in atTop,
      Close (∑ Q ∈ inputs F n, small (n+g) (normValue a θ Q)) (n * Fintype.card F ^ n)
        (M * Fintype.card F ^ n) := by
  have hd : 0 < finrank F[X] A := Module.finrank_pos
  obtain ⟨L,hL⟩ := expected_bound (Module.finBasis F[X] A) hd
  let q := Fintype.card F
  let W := cost F A 1 (inputCost a c) D g * (2*q+1)
  refine ⟨W+L+g, ?_⟩
  filter_upwards [hb, (tendsto_add_atTop_nat g).eventually hL] with n hn he
  change Close (expected F A (n+g)) _ _ at he
  let b := Basis.singleton (Fin 1) F[X]
  have heq (x : F[X]) : times A a x + translate a θ n = times A a (X^n + x) - θ := by
    rw [translate, map_add]; abel
  have hmem (x : F[X]) (hx : x ∈ ball b n) : X^n+x ∈ inputs F n :=
    mem_image.mpr ⟨x, mem_box.mpr (by simpa [b] using mem_ball.mp hx 0), rfl⟩
  have hz (x : F[X]) (hx : x ∈ ball b n) : times A a x + translate a θ n ≠ 0 := by
    rw [heq]
    exact Algebra.norm_ne_zero_iff.mp (hn _ (hmem x hx)).1
  have hu (x : F[X]) (hx : x ∈ ball b n) :
      (Algebra.norm F[X] (times A a x + translate a θ n)).natDegree ≤ D * (1*n) := by
    rw [heq, one_mul]
    exact (hn _ (hmem x hx)).2
  have h := family_comparison (by decide : 0 < 1) (hd.trans_le hD)
    (input_conditions ha hc hgen hD n) hz hu
    (show 1*n ≤ n+g by omega) (show n+g ≤ 1*n+g by omega)
  have h' := h.trans he
  rw [one_mul, Nat.add_sub_cancel_left] at h'
  simp only [heq] at h'
  have ht : Close (q ^ g * ∑ Q ∈ inputs F n, small (n+g) (normValue a θ Q))
      ((n+g) * q^(n+g)) ((W+L) * q^(n+g)) := by
    rw [input_sum, add_mul (W)]
    exact h'
  have hfin : Close (q ^ g * ∑ Q ∈ inputs F n, small (n+g) (normValue a θ Q))
      (n*q^(n+g)) ((W+L+g)*q^(n+g)) := by
    rw [add_mul (W+L)]
    apply ht.trans
    rw [add_mul]; unfold Close; omega
  have hq : 0 < q^g := pow_pos Fintype.card_pos _
  unfold Close at hfin ⊢
  rw [pow_add] at hfin
  exact ⟨Nat.le_of_mul_le_mul_left (by
    simpa only [mul_add, mul_assoc, mul_comm, mul_left_comm] using hfin.1) hq,
    Nat.le_of_mul_le_mul_left (by
    simpa only [mul_add, mul_assoc, mul_comm, mul_left_comm] using hfin.2) hq⟩

lemma small_of_bound {g M : ℕ}
    (h : ∀ᶠ n : ℕ in atTop, Close (∑ u ∈ inputs F n, small (n+g) (f.eval u))
      (n * Fintype.card F ^ n) (M * Fintype.card F ^ n)) : SmallEstimate f g := by
  have ht : Tendsto (fun n : ℕ => (M : ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  unfold SmallEstimate
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h, eventually_gt_atTop 0, ht.eventually (gt_mem_nhds hε)] with n hh hn he
  rw [Real.dist_eq, abs_lt]
  have hs := size_pos (F := F) hn
  have ha := (Nat.cast_le (α := ℝ)).mpr hh.1
  have hb := (Nat.cast_le (α := ℝ)).mpr hh.2
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at ha hb
  have hu : (M : ℝ) * (Fintype.card F : ℝ)^n < ε * size F n := by
    unfold size
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity : 0 < (n : ℝ))).mp he)
      (by positivity)
  change _ ≤ size F n + _ at ha
  change size F n ≤ _ at hb
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hs]
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hs]
    linarith

lemma small_from_norm (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (a c h j : F[X]) (θ : A) (ha : a ≠ 0) (hc : c ≠ 0)
    (hh : h ≠ 0) (hj : j ≠ 0) (hgen : Conductor c θ)
    (he : ∀ Q : F[X], h * normValue a θ Q = j * f.eval Q) (g : ℕ) :
    SmallEstimate f g := by
  have hz (Q : F[X]) : normValue a θ Q ≠ 0 := by
    intro hzero
    have h0 := he Q
    rw [hzero, mul_zero] at h0
    exact mul_ne_zero hj (eval_ne_zero hf hd Q) h0.symm
  let D := finrank F[X] A + (j.natDegree + (f.natDegree + 1))
  have hD : finrank F[X] A ≤ D := Nat.le_add_right _ _
  have hb : ∀ᶠ n : ℕ in atTop, ∀ Q ∈ inputs F n,
      normValue a θ Q ≠ 0 ∧ (normValue a θ Q).natDegree ≤ D*n := by
    filter_upwards [input_eval_bound (f := f) (by omega), eventually_gt_atTop 0]
      with n hn hn0 Q hQ
    have hv := congrArg natDegree (he Q)
    rw [natDegree_mul hh (hz Q), natDegree_mul hj (eval_ne_zero hf hd Q)] at hv
    refine ⟨hz Q, ?_⟩
    have hv' := hn _ hQ
    have ha' := Nat.le_mul_of_pos_right j.natDegree hn0
    unfold D
    rw [add_mul, add_mul]
    omega
  obtain ⟨M,hM⟩ := norm_average ha hc hgen hD hb g
  apply small_of_bound (M := (h.natDegree + j.natDegree) + M)
  filter_upwards [hM] with n hn
  have he' (Q : F[X]) (_ : Q ∈ inputs F n) :
      Close (small (n+g) (f.eval Q)) (small (n+g) (normValue a θ Q))
        (h.natDegree + j.natDegree) := by
    have hw := congrArg (small (n+g)) (he Q)
    rw [small_mul hh (hz Q), small_mul hj (eval_ne_zero hf hd Q)] at hw
    have := small_le (n+g) h
    have := small_le (n+g) j
    unfold Close; omega
  have ht := (close_sum he').trans hn
  rw [sum_const, smul_eq_mul, card_inputs, mul_comm (Fintype.card F ^ n)] at ht
  rwa [add_mul (h.natDegree+j.natDegree)]

end
end LCResearch

/-
7. Finiteness of the integral closure for the general finite extension.
Use a fixed Frobenius power into the separable part. The norm identity
for the generating root then yields small_estimate for every offset.
-/

namespace LCResearch
open Polynomial Module
open scoped Classical
noncomputable section

lemma finite_of_finite_post {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [IsNoetherianRing R] [Algebra R S] (φ : S →+* T) (hi : Function.Injective φ)
    (hf : (φ.comp (algebraMap R S)).Finite) : Module.Finite R S := by
  let := (φ.comp (algebraMap R S)).toAlgebra
  have : Module.Finite R T := hf
  let g : S →ₐ[R] T := { φ with commutes' := fun _ => rfl }
  exact Module.Finite.of_injective g.toLinearMap hi

lemma iterFrob_finite (F : Type) [Field F] [Fintype F] (p n : ℕ)
    [ExpChar F p] [ExpChar F[X] p] : (iterateFrobenius F[X] p n).Finite := by
  let g := iterateFrobenius F[X] p n
  apply RingHom.finite_iff_isIntegral_and_finiteType.mpr
  constructor
  · intro x
    let := g.toAlgebra
    change IsIntegral F[X] x
    apply IsIntegral.of_pow (expChar_pow_pos F p n)
    change g.IsIntegralElem _
    rw [← iterateFrobenius_def p n]
    exact g.isIntegralElem_map
  · apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap F F[X])
    have h : (iterateFrobenius F[X] p n).comp (algebraMap F F[X]) =
        (algebraMap F F[X]).comp (iterateFrobenius F p n) := by
      ext a
      simp only [RingHom.comp_apply, iterateFrobenius_def, map_pow]
    rw [h]
    apply RingHom.FiniteType.comp
    · exact RingHom.finiteType_algebraMap.mpr inferInstance
    · apply RingHom.FiniteType.of_surjective
      exact Finite.surjective_of_injective (iterateFrobenius F p n).injective

lemma closure_finite (F K L : Type) [Field F] [Fintype F] [Field K] [Field L]
    [Algebra F[X] K] [IsFractionRing F[X] K] [Algebra K L] [Algebra F[X] L]
    [IsScalarTower F[X] K L] [FiniteDimensional K L] :
    Module.Finite F[X] (integralClosure F[X] L) := by
  let E := separableClosure K L
  have : IsScalarTower F[X] E L := IsScalarTower.to₁₃₄ F[X] K E L
  obtain ⟨p, hp⟩ := ExpChar.exists F
  have : ExpChar F[X] p := expChar_of_injective_ringHom (C_injective (R := F)) p
  have : ExpChar K p := expChar_of_injective_algebraMap (IsFractionRing.injective F[X] K) p
  have : ExpChar E p := expChar_of_injective_algebraMap (algebraMap K E).injective p
  let n := IsPurelyInseparable.exponent E L
  let g := IsPurelyInseparable.iterateFrobenius E L p (n := n) le_rfl
  let B := integralClosure F[X] E
  let A := integralClosure F[X] L
  have hmem (x : A) : g x.val ∈ B := by
    apply IsIntegral.tower_bot (algebraMap E L).injective
    unfold g
    rw [IsPurelyInseparable.algebraMap_iterateFrobenius]
    exact (show IsIntegral F[X] x.val from x.property).pow _
  let φ : A →+* B := (g.comp A.val.toRingHom).codRestrict B hmem
  apply finite_of_finite_post φ (fun x y h => Subtype.ext (g.injective (congrArg Subtype.val h)))
  have he : φ.comp (algebraMap F[X] A) =
      (algebraMap F[X] B).comp (iterateFrobenius F[X] p n) := by
    apply RingHom.ext
    intro x
    apply Subtype.ext
    change g (algebraMap F[X] L x) = algebraMap F[X] E (iterateFrobenius F[X] p n x)
    rw [IsScalarTower.algebraMap_apply F[X] E L, iterateFrobenius_def, map_pow]
    exact IsPurelyInseparable.iterateFrobenius_algebraMap L p le_rfl _
  rw [he]
  exact RingHom.Finite.comp
    (RingHom.finite_algebraMap.mpr (IsIntegralClosure.finite F[X] K E B))
    (iterFrob_finite F p n)

lemma closure_dedekind (F K L : Type) [Field F] [Fintype F] [Field K] [Field L]
    [Algebra F[X] K] [IsFractionRing F[X] K] [Algebra K L] [Algebra F[X] L]
    [IsScalarTower F[X] K L] [FiniteDimensional K L] :
    IsDedekindDomain (integralClosure F[X] L) := by
  let A := integralClosure F[X] L
  have : Module.Finite F[X] A := closure_finite F K L
  have : IsFractionRing A L := IsIntegralClosure.isFractionRing_of_finite_extension F[X] K L A
  have : Algebra.IsIntegral F[X] A := IsIntegralClosure.isIntegral_algebra F[X] L
  have : IsNoetherianRing A := isNoetherianRing_iff.mpr
    (isNoetherian_of_tower F[X] (inferInstance : IsNoetherian F[X] A))
  exact { (inferInstance : IsNoetherianRing A), Ring.DimensionLEOne.of_isIntegral F[X] A,
      (isIntegrallyClosed_iff L).mpr fun {x} hx =>
        ⟨IsIntegralClosure.mk' A x (isIntegral_trans (R := F[X]) _ hx),
          IsIntegralClosure.algebraMap_mk' _ _ _⟩ with : IsDedekindDomain A }

end
end LCResearch

namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical Topology
noncomputable section

variable {F : Type} [Field F] {f : F[X][X]}

lemma norm_power_basis {K L : Type} [Field K] [Field L] [Algebra K L]
    (b : PowerBasis K L) (t : K) :
    Algebra.norm K (algebraMap K L t - b.gen) = (minpoly K b.gen).eval t := by
  rw [Algebra.norm_eq_matrix_det b.basis, map_sub, AlgHom.commutes,
    ← charpoly_leftMulMatrix b, Matrix.eval_charpoly]
  rfl

lemma norm_root {K : Type} [Field K] {p : K[X]} [Fact (Irreducible p)]
    (hp : Irreducible p) (t : K) :
    p.leadingCoeff * Algebra.norm K (algebraMap K (AdjoinRoot p) t - AdjoinRoot.root p)
      = p.eval t := by
  have hb := norm_power_basis (AdjoinRoot.powerBasis hp.ne_zero) t
  rw [AdjoinRoot.minpoly_powerBasis_gen, AdjoinRoot.powerBasis_gen, eval_mul, eval_C] at hb
  rw [hb, mul_left_comm, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hp.ne_zero), mul_one]

section

variable {K L : Type} [Field K] [Field L] [Algebra F[X] K] [IsFractionRing F[X] K]
    [Algebra K L] [Algebra F[X] L] [IsScalarTower F[X] K L]

lemma clear_poly {α : L} (hα : Algebra.adjoin K {α} = ⊤)
    {a : F[X]} (ha : a ≠ 0) (x : L) :
    ∃ s : F[X], s ≠ 0 ∧ ∃ g : F[X][X],
      aeval (algebraMap F[X] L a * α) g = algebraMap F[X] L s * x := by
  have hx : x ∈ Algebra.adjoin K {α} := hα.symm ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl : x = α := hx
    exact ⟨a, ha, X, aeval_X _⟩
  | algebraMap r =>
    obtain ⟨u,v,hv,he⟩ := IsFractionRing.div_surjective F[X] r
    have hv' := nonZeroDivisors.ne_zero hv
    have hn := (map_ne_zero_iff (algebraMap F[X] K)
      (IsFractionRing.injective F[X] K)).mpr hv'
    refine ⟨v, hv', C u, ?_⟩
    rw [aeval_C, IsScalarTower.algebraMap_apply F[X] K L,
      IsScalarTower.algebraMap_apply F[X] K L v, ← map_mul, mul_comm _ r,
      ← (div_eq_iff hn).mp he]
  | add x y _ _ hx hy =>
    obtain ⟨u,hu,g,hg⟩ := hx
    obtain ⟨v,hv,h,hh⟩ := hy
    refine ⟨u*v, mul_ne_zero hu hv, g*C v + h*C u, ?_⟩
    rw [map_add, map_mul, map_mul, hg, hh, aeval_C, aeval_C, map_mul]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨u,hu,g,hg⟩ := hx
    obtain ⟨v,hv,h,hh⟩ := hy
    refine ⟨u*v, mul_ne_zero hu hv, g*h, ?_⟩
    rw [map_mul, hg, hh, map_mul]
    ring

variable {A : Type} [CommRing A] [Algebra F[X] A] [Module.Finite F[X] A]
  [Module.Free F[X] A] [Algebra A L] [IsScalarTower F[X] A L] [IsIntegralClosure A F[X] L]

lemma find_conductor {α : L} (hα : Algebra.adjoin K {α} = ⊤)
    {a : F[X]} (ha : a ≠ 0) {θ : A}
    (hθ : algebraMap A L θ = algebraMap F[X] L a * α) :
    ∃ c : F[X], c ≠ 0 ∧ Conductor c θ := by
  let b := Module.finBasis F[X] A
  have hrepr (i : Fin (finrank F[X] A)) : ∃ s : F[X], s ≠ 0 ∧
      ∃ g : F[X][X], aeval θ g = algebraMap F[X] A s * b i := by
    obtain ⟨s,hs,g,hg⟩ := clear_poly hα ha (algebraMap A L (b i))
    refine ⟨s,hs,g,?_⟩
    apply IsIntegralClosure.algebraMap_injective A F[X] L
    rw [← aeval_algebraMap_apply, hθ, hg, map_mul, ← IsScalarTower.algebraMap_apply]
  choose s hs g hg using hrepr
  let c := ∏ i, s i
  have hd (i) : s i ∣ c := Finset.dvd_prod_of_mem s (mem_univ i)
  choose t ht using hd
  refine ⟨c, Finset.prod_ne_zero_iff.mpr fun i _ => hs i, ?_⟩
  intro z
  refine ⟨∑ i, C ((b.repr z) i * t i) * g i, ?_⟩
  conv_rhs => rw [← b.sum_repr z, Finset.mul_sum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, aeval_C, hg, Algebra.smul_def, ht i, map_mul, map_mul]
  ring

end

section

variable {K L : Type} [Field K] [Field L] [Algebra F[X] K] [IsFractionRing F[X] K]
    [Algebra K L] [Algebra F[X] L] [IsScalarTower F[X] K L] [FiniteDimensional K L]
variable {A : Type} [CommRing A] [IsDedekindDomain A] [Algebra F[X] A] [Module.Finite F[X] A]
  [Module.Free F[X] A] [Algebra A L] [IsScalarTower F[X] A L] [IsIntegralClosure A F[X] L]
  [Algebra.IsIntegral F[X] A]

lemma identify_norm {α : L} {a : F[X]} {θ : A}
    (hθ : algebraMap A L θ = algebraMap F[X] L a * α)
    (he : ∀ t : K, (f.map (algebraMap F[X] K)).leadingCoeff *
        Algebra.norm K (algebraMap K L t - α) = (f.map (algebraMap F[X] K)).eval t)
    (Q : F[X]) :
    f.leadingCoeff * normValue a θ Q = a ^ finrank K L * f.eval Q := by
  have hi := IsFractionRing.injective F[X] K
  have h := he (algebraMap F[X] K Q)
  rw [leadingCoeff_map_of_injective hi, eval_map_apply] at h
  have ht : algebraMap A L (times A a Q - θ) =
      algebraMap K L (algebraMap F[X] K a) *
        (algebraMap K L (algebraMap F[X] K Q) - α) := by
    rw [times_apply, map_sub, hθ, ← IsScalarTower.algebraMap_apply F[X] A L,
      ← IsScalarTower.algebraMap_apply F[X] K L, ← IsScalarTower.algebraMap_apply F[X] K L,
      map_mul, mul_sub]
  apply hi
  rw [map_mul, map_mul, map_pow, normValue, ← Algebra.intNorm_eq_norm,
    Algebra.algebraMap_intNorm (L := L), ht, map_mul, Algebra.norm_algebraMap, mul_left_comm, h]

end

end
end LCResearch

namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical Topology
noncomputable section

variable {F : Type} [Field F] [Fintype F] {f : F[X][X]}

set_option maxHeartbeats 900000 in
lemma small_extension {K L : Type} [Field K] [Field L] [Algebra F[X] K]
    [IsFractionRing F[X] K] [Algebra K L] [Algebra F[X] L] [IsScalarTower F[X] K L]
    [FiniteDimensional K L] (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    {α : L} (hα : Algebra.adjoin K {α} = ⊤)
    (he : ∀ t : K, (f.map (algebraMap F[X] K)).leadingCoeff *
        Algebra.norm K (algebraMap K L t - α) = (f.map (algebraMap F[X] K)).eval t)
    (g : ℕ) : SmallEstimate f g := by
  let A := integralClosure F[X] L
  have : Module.Finite F[X] A := closure_finite F K L
  have : IsDedekindDomain A := closure_dedekind F K L
  have : Algebra.IsIntegral F[X] A := IsIntegralClosure.isIntegral_algebra F[X] L
  have : IsTorsionFree F[X] L := by
    rw [Module.isTorsionFree_iff_algebraMap_injective, IsScalarTower.algebraMap_eq F[X] K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective F[X] K)
  have : IsTorsionFree F[X] A := IsIntegralClosure.isTorsionFree F[X] L
  have : Free F[X] A := Module.free_of_finite_type_torsion_free'
  let : Algebra F A := Algebra.compHom A (algebraMap F F[X])
  have : IsScalarTower F F[X] A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨a,ha,hia⟩ := exists_integral_multiples F[X] K ({α} : Finset L)
  let θ : A := IsIntegralClosure.mk' A (a • α) (hia α (mem_singleton_self α))
  have hθ : algebraMap A L θ = algebraMap F[X] L a * α := by
    unfold θ
    rw [IsIntegralClosure.algebraMap_mk', Algebra.smul_def]
  obtain ⟨c,hc,hgen⟩ := find_conductor hα ha hθ
  exact small_from_norm hf hd a c f.leadingCoeff (a ^ finrank K L) θ ha hc
    (leadingCoeff_ne_zero.mpr hf.ne_zero) (pow_ne_zero _ ha) hgen (identify_norm hθ he) g

set_option maxHeartbeats 800000 in
lemma small_estimate (hf : Irreducible f) (hd : 2 ≤ f.natDegree) (g : ℕ) :
    SmallEstimate f g := by
  let K := FractionRing F[X]
  let p := f.map (algebraMap F[X] K)
  have hp : Irreducible p :=
    ((hf.isPrimitive (by omega)).irreducible_iff_irreducible_map_fraction_map (K := K)).mp hf
  have : Fact (Irreducible p) := ⟨hp⟩
  let L := AdjoinRoot p
  have : FiniteDimensional K L := (AdjoinRoot.powerBasis hp.ne_zero).finite
  exact small_extension hf hd (AdjoinRoot.adjoinRoot_eq_top (f := p)) (norm_root hp) g

end
end LCResearch

/-
8. Reduction to counting primes.
Above the cutoff a prime can divide at most d distinct values, each
with bounded order. Thus the lost degree is negligible exactly when
the number of shared primes is o(q^n).
-/

namespace LCResearch
open Filter Polynomial Finset UniqueFactorizationMonoid
open scoped Classical Topology
noncomputable section

variable {F : Type} [Field F] {n : ℕ} {s : Finset F[X]} {p : F[X]}

lemma shared_good (hp : p ∈ shared s n) : goodPrime p := by
  obtain ⟨z,_,h⟩ := mem_biUnion.mp (mem_filter.mp hp).1
  have hm := Multiset.mem_toFinset.mp h
  exact ⟨irreducible_of_normalized_factor _ hm, normalize_normalized_factor _ hm⟩

lemma loss_ge_count (hs : ∀ z ∈ s, z ≠ 0) (n : ℕ) :
    (shared s n).card * n ≤ loss s n := by
  rw [← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro p hp
  have hpr := shared_good hp
  obtain ⟨_, hdeg, z, hz, w, hw, hne, hz', hw'⟩ := mem_filter.mp hp
  obtain ⟨a,ha,hmax⟩ := Finset.sup_mem_of_nonempty (f := fun z => ord p z) ⟨z,hz⟩
  have hb : ∃ b ∈ s.erase a, 0 < ord p b := by
    by_cases h : z = a
    · exact ⟨w, mem_erase.mpr ⟨h ▸ Ne.symm hne, hw⟩,
        ord_pos.mpr ((mem_normalizedFactors_iff' (hs w hw)).mpr ⟨hpr.1,hpr.2,hw'⟩)⟩
    · exact ⟨z, mem_erase.mpr ⟨h,hz⟩,
        ord_pos.mpr ((mem_normalizedFactors_iff' (hs z hz)).mpr ⟨hpr.1,hpr.2,hz'⟩)⟩
  obtain ⟨b, hb, hb'⟩ := hb
  have ht := hb'.trans_le (single_le_sum (f := fun z => ord p z) (fun _ _ => Nat.zero_le _) hb)
  rw [← add_sum_erase _ _ ha, ← hmax, Nat.add_sub_cancel_left]
  exact hdeg.le.trans (Nat.le_mul_of_pos_left _ ht)

variable [Fintype F] {f : F[X][X]}

lemma input_roots (hf : f ≠ 0) (hp : goodPrime p) (hn : n < p.natDegree)
    (hc : f.leadingCoeff.natDegree < p.natDegree) :
    ((inputs F n).filter fun u => p ∣ f.eval u).card ≤ f.natDegree := by
  have hm := (Ideal.isPrime_of_prime (pr_prime hp.1.prime)).isMaximal (pr_ne hp.1.ne_zero)
  let K := F[X] ⧸ principal p
  let _ : Field K := Ideal.Quotient.field (principal p)
  let π : F[X] →+* K := Ideal.Quotient.mk _
  have hπ (z : F[X]) : π z = 0 ↔ p ∣ z :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hg : f.map π ≠ 0 := by
    intro h
    have he := congrArg (fun u : K[X] => u.coeff f.natDegree) h
    simp only [coeff_map, coeff_zero] at he
    exact hc.not_ge (natDegree_le_of_dvd ((hπ _).mp he) (leadingCoeff_ne_zero.mpr hf))
  refine le_trans (Finset.card_le_card_of_injOn (t := (f.map π).roots.toFinset) π ?_ ?_)
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le))
  · intro u hu
    rw [mem_coe, Multiset.mem_toFinset, mem_roots hg, IsRoot, eval_map_apply, hπ]
    exact (mem_filter.mp hu).2
  · intro u hu v hv he
    have hu' := (mem_inputs.mp (mem_filter.mp hu).1).2
    have hv' := (mem_inputs.mp (mem_filter.mp hv).1).2
    by_contra hne
    have h : p ∣ u-v := (hπ _).mp (by rw [map_sub, he, sub_self])
    have hle := (natDegree_le_of_dvd h (sub_ne_zero.mpr hne)).trans (natDegree_sub_le u v)
    omega

lemma value_roots (hf : f ≠ 0) (hp : goodPrime p) (hn : n < p.natDegree)
    (hc : f.leadingCoeff.natDegree < p.natDegree) :
    ((values f n).filter fun z => p ∣ z).card ≤ f.natDegree := by
  rw [values, Finset.filter_image]
  exact card_image_le.trans (input_roots hf hp hn hc)

omit [Fintype F] in
lemma sum_ord_le_card (s : Finset F[X]) (p : F[X]) :
    (∑ z ∈ s, ord p z) ≤ (s.filter fun z => p ∣ z).card * s.sup (fun z => ord p z) := by
  calc
    _ = ∑ z ∈ s.filter (fun z => p ∣ z), ord p z := by
      rw [sum_filter]
      exact sum_congr rfl fun z _ => by split <;> [rfl; exact ord_eq_zero ‹_›]
    _ ≤ ∑ _ ∈ s.filter (fun z => p ∣ z), s.sup (fun z => ord p z) :=
      sum_le_sum fun z hz => le_sup (f := fun z => ord p z) (mem_filter.mp hz).1
    _ = _ := by rw [sum_const, smul_eq_mul]

lemma loss_le_count (hf : Irreducible f) (hd : 2 ≤ f.natDegree) (b : ℕ) :
    ∀ᶠ n : ℕ in atTop, loss (values f n) (n+b) ≤
      (shared (values f n) (n+b)).card * (f.natDegree * ((f.natDegree + 1) * n)) := by
  filter_upwards [eventually_ge_atTop f.leadingCoeff.natDegree,
    input_eval_bound (f := f) (by omega)] with n hn hdeg
  rw [← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro p hp
  have hd' := (mem_filter.mp hp).2.1
  have hr := value_roots (f := f) (n := n) hf.ne_zero (shared_good hp) (by omega) (by omega)
  obtain ⟨_,_,z,hz,_⟩ := mem_filter.mp hp
  obtain ⟨a,ha,hmax⟩ := Finset.sup_mem_of_nonempty (f := fun z => ord p z) ⟨z,hz⟩
  have hle := (sum_ord_le_card (values f n) p).trans (Nat.mul_le_mul_right _ hr)
  refine (Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans hle)).trans ?_
  rw [mul_assoc, ← hmax]
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  exact Nat.mul_le_mul_left _ ((ord_deg_le _ _).trans (hdeg u hu))

end
end LCResearch

namespace LCResearch
open Filter Polynomial Finset
open scoped Classical Topology
noncomputable section

variable {F : Type} [Field F] [Fintype F] {f : F[X][X]}

def collisionRate (f : F[X][X]) (b n : ℕ) : ℝ :=
  ((shared (values f n) (n+b)).card : ℝ) / (Fintype.card F : ℝ) ^ n

def threshold (f : F[X][X]) (n : ℕ) : ℝ :=
  (f.natDegree - 1 : ℝ) * n * (Fintype.card F : ℝ) ^ n / (symmetries f).card

lemma loss_equiv_card (hf : Irreducible f) (hd : 2 ≤ f.natDegree) (b : ℕ) :
    Tendsto (fun n : ℕ => (loss (values f n) (n+b) : ℝ) / size F n) atTop (𝓝 0) ↔
      Tendsto (collisionRate f b) atTop (𝓝 0) := by
  constructor
  · intro h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun n => by unfold collisionRate; positivity) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have ht := loss_ge_count (values_ne_zero (n := n) hf hd) (n+b)
    have ha := (Nat.mul_le_mul_left _ (Nat.le_add_right n b)).trans ht
    have hb := (Nat.cast_le (α := ℝ)).mpr ha
    rw [Nat.cast_mul] at hb
    unfold collisionRate size
    have hq : 0 < (Fintype.card F : ℝ) := by positivity
    field_simp
    exact hb
  · intro h
    have ht := h.mul_const ((f.natDegree : ℝ) * (f.natDegree + 1))
    rw [zero_mul] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun n => by unfold size; positivity) ?_
    filter_upwards [eventually_gt_atTop 0, loss_le_count hf hd b] with n hn hle
    have hb := (Nat.cast_le (α := ℝ)).mpr hle
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hb
    unfold collisionRate size
    have hq : 0 < (Fintype.card F : ℝ) := by positivity
    field_simp
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hb

lemma loss_equiv_scaled (hf : Irreducible f) (hd : 2 ≤ f.natDegree) (b : ℕ) :
    Tendsto (fun n : ℕ => (loss (values f n) (n+b) : ℝ) / threshold f n) atTop (𝓝 0) ↔
      Tendsto (collisionRate f b) atTop (𝓝 0) := by
  have ht : 0 < (symmetries f).card := symmetries_pos (by omega)
  have h1 : 0 < (f.natDegree : ℝ) - 1 := by
    have h' : (2 : ℝ) ≤ f.natDegree := by exact_mod_cast hd
    linarith
  have hs : 0 < ((f.natDegree : ℝ) - 1) / (symmetries f).card := by positivity
  have he (n : ℕ) : threshold f n = size F n * (((f.natDegree : ℝ) - 1) /
      (symmetries f).card) := by unfold threshold size; ring
  simp only [he, ← div_div, ← loss_equiv_card hf hd b]
  constructor
  · intro h
    have h' := h.mul_const (((f.natDegree : ℝ) - 1) / (symmetries f).card)
    simpa only [div_mul_cancel₀ _ hs.ne', zero_mul] using h'
  · intro h
    simpa only [zero_div] using h.div_const (((f.natDegree : ℝ) - 1) / (symmetries f).card)

lemma main_equiv_count (hf : Irreducible f) (hd : 2 ≤ f.natDegree) {b : ℕ}
    (hm : SmallEstimate f b) :
    Tendsto (fun n : ℕ => (((values f n).lcm id).natDegree : ℝ) / threshold f n) atTop (𝓝 1) ↔
      Tendsto (collisionRate f b) atTop (𝓝 0) := by
  have h := restored_limit hf hd hm
  rw [← loss_equiv_scaled hf hd b]
  constructor
  · intro ht
    simpa only [threshold, add_div, add_sub_cancel_left, sub_self] using h.sub ht
  · intro ht
    simpa only [threshold, add_div, add_sub_cancel_right, sub_zero] using h.sub ht

end
end LCResearch

namespace LCResearch
open Polynomial Finset Filter UniqueFactorizationMonoid
open scoped Classical Topology
noncomputable section

variable {F : Type} [Field F] {f : F[X][X]} {p u v : F[X]}

def largeDivisors (n : ℕ) (z : F[X]) :=
  (normalizedFactors z).toFinset.filter fun p => n < p.natDegree

end
end LCResearch

/-
9. The normalized Carlitz polynomials E_m.
They are F-linear, kill polynomials of degree below m and take the
value one on every monic polynomial of degree m. The large-prime
support estimate forces transcendence of a single evaluation sequence
by pulling a possible relation back through this recurrence.
-/

namespace LCResearch
open Polynomial Finset Filter
open scoped Classical Topology
noncomputable section

variable (F : Type) [Field F] [Fintype F] {L : Type} [Field L] [Algebra F L]

def car (t : L) : ℕ → L →ₗ[F] L
  | 0 => LinearMap.id
  | m+1 =>
    (t ^ (Fintype.card F ^ (m+1)) - t)⁻¹ •
      (((FiniteField.frobeniusAlgHom F L).toLinearMap - LinearMap.id).comp (car t m))

def longOrbit {A : Type} [CommRing A] (t : A) (n : ℕ) : Prop :=
  ∀ i : ℕ, i ≤ n → 0 < i → t ^ (Fintype.card F ^ i) - t ≠ 0

variable {F} {t : L} {m n : ℕ}

lemma car_zero (t a : L) : car F t 0 a = a := rfl

lemma car_succ (m : ℕ) (t a : L) :
    car F t (m+1) a = ((car F t m a) ^ Fintype.card F - car F t m a) /
      (t ^ (Fintype.card F ^ (m+1)) - t) := by
  rw [div_eq_mul_inv, mul_comm]
  rfl

lemma car_shift (ho : longOrbit F t (m+1)) (a : L) :
    car F t (m+1) (t*a) = t ^ (Fintype.card F ^ (m+1)) * car F t (m+1) a +
      car F t m a := by
  induction m with
  | zero =>
    rw [car_succ, car_succ, car_zero, car_zero, mul_pow, pow_one]
    have h := ho 1 le_rfl (by decide)
    rw [pow_one] at h
    field_simp
    ring
  | succ m ih =>
    have h1 := ho (m+1) (Nat.le_succ _) (Nat.succ_pos _)
    have h2 := ho (m+1+1) le_rfl (Nat.succ_pos _)
    have he := ih (fun i hi => ho i (hi.trans (Nat.le_succ _)))
    have hq (x y : L) : (x + y) ^ Fintype.card F = x ^ Fintype.card F + y ^ Fintype.card F :=
      map_add (FiniteField.frobeniusAlgHom F L) x y
    rw [car_succ (m+1), he, car_succ (m+1), hq, mul_pow, ← pow_mul, ← pow_succ]
    have hh : (car F t m a) ^ Fintype.card F =
        car F t (m+1) a * (t ^ (Fintype.card F ^ (m+1)) - t) + car F t m a :=
      sub_eq_iff_eq_add.mp ((eq_div_iff h1).mp (car_succ m t a)).symm
    rw [hh]
    field_simp
    ring

lemma car_const (t : L) (c : F) (n : ℕ) :
    car F t (n+1) (algebraMap F L c) = 0 := by
  induction n with
  | zero =>
    rw [car_succ, car_zero, ← map_pow, FiniteField.pow_card, sub_self, zero_div]
  | succ n ih =>
    rw [car_succ (n+1), ih, zero_pow Fintype.card_pos.ne', sub_self, zero_div]

lemma car_monomial (ho : longOrbit F t n) (c : F) (hm : m ≤ n) :
    car F t n (algebraMap F L c * t^m) = if m = n then algebraMap F L c else 0 := by
  induction n generalizing m with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hm
    simp [car_zero]
  | succ n ih =>
    induction m with
    | zero => simp [car_const]
    | succ m ih' =>
      rw [pow_succ', mul_left_comm, car_shift ho, ih' (by omega),
        ih (fun i hi => ho i (hi.trans (Nat.le_succ _))) (by omega), if_neg (by omega : m ≠ n+1),
        mul_zero, zero_add]
      simp

lemma car_aeval (ho : longOrbit F t n) (Q : F[X]) (hQ : Q.natDegree ≤ n) :
    car F t n (aeval t Q) = algebraMap F L (Q.coeff n) := by
  conv_lhs => rw [Q.as_sum_range_C_mul_X_pow]
  rw [map_sum, map_sum]
  have he (i : ℕ) (hi : i ∈ range (Q.natDegree + 1)) :
      car F t n (aeval t (C (Q.coeff i) * X^i)) =
      if i = n then algebraMap F L (Q.coeff i) else 0 := by
    rw [map_mul, aeval_C, map_pow, aeval_X]
    exact car_monomial ho _ (by have := mem_range.mp hi; omega)
  rw [sum_congr rfl he, sum_ite_eq']
  split
  · rfl
  · rename_i h
    rw [coeff_eq_zero_of_natDegree_lt (by simp at h; omega), map_zero]

lemma car_monic (ho : longOrbit F t n) {Q : F[X]} (hQ : Q.Monic) (hn : Q.natDegree = n) :
    car F t n (aeval t Q) = 1 := by
  rw [car_aeval ho Q hn.le, ← hn, coeff_natDegree, hQ, map_one]

lemma car_lt (ho : longOrbit F t n) {Q : F[X]} (hn : Q.natDegree < n) :
    car F t n (aeval t Q) = 0 := by
  rw [car_aeval ho Q hn.le, coeff_eq_zero_of_natDegree_lt hn, map_zero]

omit [Algebra F L] in
lemma long_orbit_map (π : F[X] →+* L) (hi : Function.Injective π) (n : ℕ) :
    longOrbit F (π X) n := by
  intro i _ hi'
  rw [← map_pow, ← map_sub]
  exact (map_ne_zero_iff π hi).mpr (FiniteField.X_pow_card_pow_sub_X_ne_zero F hi'.ne'
    Fintype.one_lt_card)

lemma long_orbit_prime {P : F[X]} (hp : Irreducible P) (hn : n < P.natDegree) :
    longOrbit F (Ideal.Quotient.mk (Ideal.span ({P} : Set F[X])) X) n := by
  intro i hi hi'
  rw [← map_pow, ← map_sub, ne_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    ← Nat.card_eq_fintype_card]
  intro h
  exact (hi.trans_lt hn).not_ge (Nat.le_of_dvd hi' (hp.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X h))

end
end LCResearch

namespace LCResearch
open Filter Polynomial Finset UniqueFactorizationMonoid
open scoped Classical Topology
noncomputable section

variable {F : Type} [Field F] [Fintype F] {f : F[X][X]} {n b : ℕ}

def Covers (f : F[X][X]) (n b : ℕ) (w : F[X]) : Prop :=
  ∀ Q ∈ inputs F n, ∀ p : F[X], Irreducible p → n+b < p.natDegree →
    p ∣ f.eval Q → p ∣ w

lemma cover_sum {z w : F[X]} (hw : w ≠ 0) (n : ℕ)
    (h : ∀ p : F[X], Irreducible p → n < p.natDegree → p ∣ z → p ∣ w) :
    large n z ≤ ∑ p ∈ largeDivisors n w, ord p z * p.natDegree := by
  rw [large, Nat.sub_le_iff_le_add]
  let t := largeDivisors n w
  have hd : Disjoint t (ps F n) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (mem_filter.mp h1).2.not_ge (mem_ps.mp h2).2
  rw [small, ← sum_union hd]
  refine (sum_ord_deg (z := z) _ ?_).symm.le
  intro p hp
  have hi := irreducible_of_normalized_factor p hp
  have hn := normalize_normalized_factor p hp
  by_cases hle : p.natDegree ≤ n
  · exact mem_union.mpr (.inr (mem_ps.mpr ⟨⟨hi,hn⟩, hle⟩))
  · have ht := lt_of_not_ge hle
    exact mem_union.mpr (.inl (mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
      ((mem_normalizedFactors_iff' hw).mpr
        ⟨hi,hn,h p hi ht (dvd_of_mem_normalizedFactors hp)⟩),ht⟩))

lemma support_bound (hf : Irreducible f) {w : F[X]} (hw : w ≠ 0)
    (hn : f.leadingCoeff.natDegree ≤ n)
    (hb : ∀ u ∈ inputs F n, (f.eval u).natDegree ≤ (f.natDegree+1)*n)
    (hw' : Covers f n b w) :
    ∑ z ∈ values f n, large (n+b) z ≤ (f.natDegree*(f.natDegree+1)) * w.natDegree := by
  have h (z : F[X]) (hz : z ∈ values f n) :
      large (n+b) z ≤ ∑ p ∈ largeDivisors (n+b) w, ord p z * p.natDegree := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    exact cover_sum hw _ (hw' u hu)
  refine (sum_le_sum h).trans ?_
  rw [sum_comm]
  refine le_trans ?_ (Nat.mul_le_mul_left _ (sum_ord_deg_le w (largeDivisors (n+b) w)))
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hp',hpdeg⟩ := mem_filter.mp hp
  have hm := Multiset.mem_toFinset.mp hp'
  have hpg : goodPrime p := ⟨irreducible_of_normalized_factor p hm, normalize_normalized_factor p hm⟩
  have hr := value_roots (f := f) (n := n) hf.ne_zero hpg (by omega) (by omega)
  have hmax : (values f n).sup (fun z => ord p z) ≤ f.natDegree + 1 := by
    apply Finset.sup_le_iff.mpr
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < p.natDegree)
    exact (ord_deg_le _ _).trans ((hb u hu).trans (Nat.mul_le_mul_left _ (by omega)))
  rw [← sum_mul, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (((sum_ord_le_card _ _).trans
    (Nat.mul_le_mul hr hmax)).trans (Nat.le_mul_of_pos_right _ (ord_pos.mpr hm)))

lemma support_eventual (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (hm : SmallEstimate f b) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ w : F[X], w ≠ 0 → Covers f n b w →
      D * Fintype.card F ^ n < w.natDegree := by
  let d := f.natDegree
  let M := (symmetries f).card * (d*(d+1)) * D
  have h1 : 0 < (f.natDegree : ℝ) - 1 := by
    have h : (2 : ℝ) ≤ f.natDegree := by exact_mod_cast hd
    linarith
  have ht := large_limit (show 0 < f.natDegree by omega) hm
  have hs := size_negligible (F := F) (a := fun n => M * Fintype.card F ^ n) M
    (Eventually.of_forall fun _ => le_rfl)
  filter_upwards [hs.eventually_lt ht h1, eventually_ge_atTop f.leadingCoeff.natDegree,
    input_eval_bound (f := f) (by omega)] with n hh hn hb w hw hc
  by_contra! hle
  apply hh.not_ge
  apply div_le_div_of_nonneg_right _ (by unfold size; positivity)
  rw [← Nat.cast_mul]
  apply Nat.cast_le.mpr
  have h := (support_bound hf hw hn hb hc).trans (Nat.mul_le_mul_left _ hle)
  unfold M d
  simpa only [mul_assoc] using Nat.mul_le_mul_left (symmetries f).card h

end
end LCResearch

namespace LCResearch
open Polynomial Finset Filter
open scoped Classical Topology
noncomputable section

variable {F : Type} [Field F] [Fintype F] {n : ℕ}
variable {L : Type} [Field L] [Algebra F L]

def pull : ℕ → F[X][X] → F[X][X]
  | 0, W => W
  | m+1, W => pull m ((W.scaleRoots (X ^ (Fintype.card F ^ (m+1)) - X)).comp
      (X ^ Fintype.card F - X))

lemma pull_eval (π : F[X] →+* L) (ho : longOrbit F (π X) n) (W : F[X][X]) (a : L) :
    eval₂ π a (pull n W) = 0 ↔ eval₂ π (car F (π X) n a) W = 0 := by
  induction n generalizing W with
  | zero => rfl
  | succ m ih =>
    let d : F[X] := X ^ (Fintype.card F ^ (m+1)) - X
    have hn : π d ≠ 0 := by
      unfold d
      rw [map_sub, map_pow]
      exact ho _ le_rfl (Nat.succ_pos _)
    have he : (car F (π X) m a) ^ Fintype.card F - car F (π X) m a =
        π d * car F (π X) (m+1) a := by
      rw [car_succ]
      have hh : π d = (π X) ^ (Fintype.card F ^ (m+1)) - π X := by
        rw [show d = X ^ (Fintype.card F ^ (m+1)) - X from rfl, map_sub, map_pow]
      rw [← hh, mul_div_cancel₀ _ hn]
    rw [pull, ih (fun i hi => ho _ (hi.trans (Nat.le_succ _))), eval₂_comp, eval₂_sub,
      eval₂_pow, eval₂_X, he, scaleRoots_eval₂_mul]
    exact mul_eq_zero.trans (or_iff_right (pow_ne_zero _ hn))

lemma pull_cover {f W : F[X][X]} (h : f ∣ pull (n+1) W) : Covers f n 1 (W.eval 0) := by
  intro Q hQ p hp hn hdiv
  have hm := (Ideal.isPrime_of_prime (pr_prime hp.prime)).isMaximal (pr_ne hp.ne_zero)
  let K := F[X] ⧸ principal p
  let _ : Field K := Ideal.Quotient.field (principal p)
  let π := Ideal.Quotient.mkₐ F (principal p)
  let ρ : F[X] →+* K := π.toRingHom
  have hπ (z : F[X]) : ρ z = 0 ↔ p ∣ z :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have ho : longOrbit F (ρ X) (n+1) := long_orbit_prime hp hn
  have hz : ρ ((pull (n+1) W).eval Q) = 0 :=
    (hπ _).mpr (hdiv.trans (map_dvd (evalRingHom Q) h))
  have he : car F (ρ X) (n+1) (ρ Q) = 0 := by
    have hq := car_lt ho (Q := Q) ((mem_inputs.mp hQ).2.trans_lt (Nat.lt_succ_self n))
    change car F (π X) _ (aeval (π X) Q) = 0 at hq
    rw [aeval_algHom_apply π, aeval_X_left_apply] at hq
    exact hq
  rw [← eval₂_at_apply, pull_eval ρ ho, he, ← map_zero ρ, eval₂_at_apply] at hz
  exact (hπ _).mp hz

variable {K : Type} [Field K] [Algebra F[X] K] [IsFractionRing F[X] K]
    [Algebra K L] [Algebra F[X] L] [IsScalarTower F[X] K L]

include K in
omit [Fintype F] [Algebra F L] in
lemma irreducible_dvd_eval {f g : F[X][X]} (hf : Irreducible f) (hd : 0 < f.natDegree)
    {a : L} (ha : aeval a f = 0) (hg : aeval a g = 0) : f ∣ g := by
  have hpr := hf.isPrimitive hd.ne'
  rw [hpr.dvd_iff_fraction_map_dvd_fraction_map K]
  have hpf := (hpr.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hf
  have hh (u : F[X][X]) :
      aeval a (u.map (algebraMap F[X] K)) = aeval a u := by
    rw [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq, aeval_def]
  by_contra hn
  obtain ⟨x,y,he⟩ := hpf.coprime_iff_not_dvd.mpr hn
  have h := congrArg (aeval a) he
  rw [map_add, map_mul, map_mul, hh, hh, ha, hg, mul_zero, mul_zero, zero_add, map_one] at h
  exact zero_ne_one h

include K in
lemma no_small_relation {f : F[X][X]} (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (hsm : SmallEstimate f 1) {a : L} (ha : aeval a f = 0) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ W : F[X][X], W.eval 0 ≠ 0 →
      (W.eval 0).natDegree ≤ D * Fintype.card F ^ n →
      aeval (car F (algebraMap F[X] L X) n a) W ≠ 0 := by
  have hi : Function.Injective (algebraMap F[X] L) := by
    rw [IsScalarTower.algebraMap_eq F[X] K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective F[X] K)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (support_eventual hf hd hsm (D * Fintype.card F))
  filter_upwards [eventually_ge_atTop (N+1)] with m hm
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hn := hN n (by omega)
  intro W hw hdeg h
  rw [aeval_def, ← pull_eval _ (long_orbit_map _ hi (n+1)), ← aeval_def] at h
  have hc := pull_cover (irreducible_dvd_eval (K := K) hf (by omega) ha h)
  apply (hn (W.eval 0) hw hc).not_ge
  rw [mul_assoc, mul_comm (Fintype.card F), ← pow_succ]
  exact hdeg

end
end LCResearch

/-
10. Algebra for interpolation with multiplicities.
Work in a quotient with a nilpotent increment t. A backwards recurrence
gives monic equations of degree q^k. Reducing powers adds at most j
to each auxiliary exponent in the coefficient of t^j.
-/

namespace LCResearch
open Finset Module
open scoped Classical
noncomputable section

variable {C A I : Type} [Field C] [CommRing A] [Algebra C A] [Fintype I]

def jetMon (w : I → A) (e : I → ℕ) := ∏ i, (w i) ^ e i

lemma jetMon_add (w : I → A) (e d : I → ℕ) :
    jetMon w (fun i => e i + d i) = jetMon w e * jetMon w d := by
  simp only [jetMon, pow_add, prod_mul_distrib]

def Rewrites (C : Type) [Field C] [Algebra C A] (t : A) (w : I → A) (Q : ℕ) (x : A) : Prop :=
  x^Q ∈ Submodule.span C {v : A | ∃ a < Q, ∃ j : ℕ, ∃ e : I → ℕ,
    (∀ i, e i ≤ j) ∧ v = t^j * x^a * jetMon w e}

variable {t x y : A} {w : I → A} {Q r B : ℕ}

lemma span_replace {S : Set A} {U : Submodule C A} {z v : A}
    (hz : z ∈ Submodule.span C S)
    (h : ∀ a ∈ S, v * a ∈ U) : v * z ∈ U := by
  induction hz using Submodule.span_induction with
  | mem a ha => exact h a ha
  | zero => rw [mul_zero]; exact U.zero_mem
  | add a b _ _ ha hb => rw [mul_add]; exact U.add_mem ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact U.smul_mem c ha

lemma reduce_power (hx : Rewrites C t w Q x) (V : Submodule C A) (v : A)
    (h : ∀ (a j : ℕ) (e : I → ℕ), a < Q → (∀ i, e i < B+j) →
      t^j * x^a * v * jetMon w e ∈ V) (a j : ℕ) (e : I → ℕ) (he : ∀ i, e i < B+j) :
    t^j * x^a * v * jetMon w e ∈ V := by
  induction a using Nat.strong_induction_on generalizing j e with
  | h a ih =>
    by_cases ha : a < Q
    · exact h _ _ _ ha he
    have hle := le_of_not_gt ha
    have eq : t^j * x^a * v * jetMon w e =
        (t^j * x^(a-Q) * v * jetMon w e) * x^Q := by
      rw [show x^a = x^(a-Q)*x^Q by rw [← pow_add, Nat.sub_add_cancel hle]]
      ring
    rw [eq]
    refine span_replace hx ?_
    rintro z ⟨b,hb,l,d,hd,rfl⟩
    have hd' (i : I) : e i + d i < B + (j+l) := by
      have := he i
      have := hd i
      omega
    have ht := ih (a-Q+b) (by omega) (j+l) (fun i => e i+d i) hd'
    rw [pow_add, pow_add, jetMon_add] at ht
    convert ht using 1
    ring

def generators (t x y : A) (w : I → A) (r Q B : ℕ)
    (i : Fin r × Fin Q × Fin Q × (I → Fin (B+r))) : A :=
  t^i.1.val * x^i.2.1.val * y^i.2.2.1.val * jetMon w (fun l => (i.2.2.2 l).val)

lemma reduce_both (ht : t^r = 0) (hx : Rewrites C t w Q x) (hy : Rewrites C t w Q y)
    (a b j : ℕ) (e : I → ℕ) (he : ∀ i, e i < B+j) :
    t^j * x^a * y^b * jetMon w e ∈
      Submodule.span C (Set.range (generators t x y w r Q B)) := by
  apply reduce_power hx _ _ _ a j e he
  intro u k l hu hl
  rw [mul_right_comm (t^k)]
  apply reduce_power hy _ _ _ b k l hl
  intro v m d hv hd
  by_cases hm : m < r
  · rw [mul_right_comm (t^m)]
    apply Submodule.subset_span
    exact ⟨(⟨m,hm⟩,⟨u,hu⟩,⟨v,hv⟩,fun i => ⟨d i, (hd i).trans_le (Nat.add_le_add_left hm.le _)⟩), rfl⟩
  · rw [pow_eq_zero_of_le (le_of_not_gt hm) ht, zero_mul, zero_mul, zero_mul]
    exact Submodule.zero_mem _

def monFamily (x y : A) (w : I → A) (N B : ℕ) (i : Fin N × Fin N × (I → Fin B)) : A :=
  x^i.1.val * y^i.2.1.val * jetMon w (fun l => (i.2.2 l).val)

end
end LCResearch

namespace LCResearch
open Finset Module Polynomial
open scoped Classical
noncomputable section

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A] [Fintype I]

def jetRing (K : Type) [Field K] [Algebra K A] (t : A) (w : I → A) : Subalgebra K A := by
  let S : Set A := {v | ∃ j : ℕ, ∃ e : I → ℕ, (∀ i, e i ≤ j) ∧ v = t^j * jetMon w e}
  let V := Submodule.span K S
  apply V.toSubalgebra
  · exact Submodule.subset_span ⟨0,fun _ => 0, fun _ => le_rfl, by simp [jetMon]⟩
  · intro x y hx hy
    refine span_replace hy ?_
    intro a ha
    rw [mul_comm]
    refine span_replace hx ?_
    rintro b ⟨k,d,hd,rfl⟩
    obtain ⟨j,e,he,rfl⟩ := ha
    refine Submodule.subset_span ⟨j+k,fun i => e i + d i,fun i => Nat.add_le_add (he i) (hd i),?_⟩
    rw [pow_add, jetMon_add]; ring

variable {t x y : A} {w : I → A}

lemma jetRing_t (K : Type) [Field K] [Algebra K A] (t : A) (w : I → A) :
    t ∈ jetRing K t w :=
  Submodule.subset_span ⟨1,fun _ => 0, fun _ => Nat.zero_le _, by simp [jetMon]⟩

lemma jetRing_tw (K : Type) [Field K] [Algebra K A] (t : A) (w : I → A) (i : I) :
    t * w i ∈ jetRing K t w := by
  refine Submodule.subset_span ⟨1,fun j => if j = i then 1 else 0, fun j => by by_cases hj : j = i <;> simp [hj],?_⟩
  simp [jetMon, apply_ite, Finset.prod_ite_eq']

lemma rewrites_monic {P : (jetRing K t w)[X]} (hm : P.Monic) (he : aeval x P = 0) :
    Rewrites K t w P.natDegree x := by
  let V := Submodule.span K {v : A | ∃ a < P.natDegree, ∃ j : ℕ, ∃ e : I → ℕ,
    (∀ i, e i ≤ j) ∧ v = t^j * x^a * jetMon w e}
  have hh : ∑ i ∈ range P.natDegree, x^i * (P.coeff i).val ∈ V := by
    apply Submodule.sum_mem
    intro i hi
    have hc := (P.coeff i).property
    refine span_replace (show (P.coeff i).val ∈ Submodule.span K
      {v | ∃ j : ℕ, ∃ e : I → ℕ, (∀ i, e i ≤ j) ∧ v = t^j * jetMon w e} from hc) ?_
    rintro v ⟨j,e,h,rfl⟩
    exact Submodule.subset_span ⟨i,mem_range.mp hi,j,e,h, by ring⟩
  have he' : (∑ i ∈ range P.natDegree, x^i * (P.coeff i).val) + x^P.natDegree = 0 := by
    conv_lhs =>
      lhs
      arg 2
      ext i
      rw [mul_comm]
    conv_lhs => rhs; rw [← one_mul (x^_), ← map_one (algebraMap (jetRing K t w) A), ← hm, ← coeff_natDegree]
    conv_rhs => rw [← he]
    conv_rhs => arg 2; rw [P.as_sum_range_C_mul_X_pow, sum_range_succ]
    simp only [map_add, map_sum, map_mul, aeval_C, map_pow, aeval_X]
    rfl
  have hpow := eq_neg_of_add_eq_zero_right he'
  change x ^ P.natDegree ∈ V
  rw [hpow]
  exact V.neg_mem hh

variable {R : Type} [CommRing R] [Nontrivial R] [Algebra R A]

lemma monic_comp_nat {P Q : R[X]} (hp : P.Monic) (hq : Q.Monic) :
    (P.comp Q).natDegree = P.natDegree * Q.natDegree :=
  natDegree_comp_eq_of_mul_ne_zero (by simp [hp.leadingCoeff,hq.leadingCoeff])

lemma backward_monic {q k : ℕ} (hq : 1 < q) (z : ℕ → A)
    (d : ℕ → R) (h : ∀ i < k, (z i)^q - z i = algebraMap R A (d i) * z (i+1))
    (he : z k = 1) :
    ∃ P : R[X], P.Monic ∧ P.natDegree = q^k ∧ aeval (z 0) P = 0 := by
  induction k generalizing z d with
  | zero =>
    exact ⟨X - C 1, monic_X_sub_C _, by rw [natDegree_X_sub_C, pow_zero], by simp [he]⟩
  | succ k ih =>
    obtain ⟨P,hP,hdeg,hz⟩ := ih (fun i => z (i+1)) (fun i => d (i+1))
      (fun i hi => h _ (Nat.succ_lt_succ hi)) he
    let Q : R[X] := X^q - X
    have hQ : Q.Monic := monic_X_pow_sub (by simp [hq])
    have hdeg' : Q.natDegree = q := by
      unfold Q
      rw [natDegree_sub_eq_left_of_natDegree_lt (by simp [hq]), natDegree_X_pow]
    have hm := (monic_scaleRoots_iff (d 0)).mpr hP
    refine ⟨(P.scaleRoots (d 0)).comp Q, hm.comp hQ (by omega), ?_, ?_⟩
    · rw [monic_comp_nat hm hQ, natDegree_scaleRoots, hdeg, hdeg', pow_succ]
    · rw [aeval_comp]
      have h0 : aeval (z 0) Q = algebraMap R A (d 0) * z (0+1) := by
        simpa [Q] using h 0 (Nat.succ_pos _)
      rw [h0]
      exact scaleRoots_aeval_eq_zero hz

lemma shifted_monic {P : R[X]} (hm : P.Monic) (c : R) (x : A)
    (he : aeval (x + algebraMap R A c) P = 0) :
    ∃ Q : R[X], Q.Monic ∧ Q.natDegree = P.natDegree ∧ aeval x Q = 0 := by
  refine ⟨P.comp (X+C c), hm.comp_X_add_C c, ?_, ?_⟩
  · rw [monic_comp_nat hm (monic_X_add_C c), natDegree_X_add_C, mul_one]
  · rw [aeval_comp, map_add, aeval_X, aeval_C, he]

section

variable [Nontrivial A] {q k : ℕ}

def JetChain (K : Type) [Field K] [Algebra K A] (t : A) (w : I → A) (q k : ℕ) (x : A) :=
  ∃ z : ℕ → A, z k = 1 ∧ z 0 - x ∈ jetRing K t w ∧
    ∀ i < k, ∃ d ∈ jetRing K t w, z i ^ q - z i = d * z (i+1)

lemma chain_rewrites (hq : 1 < q) (hc : JetChain K t w q k x) :
    Rewrites K t w (q^k) x := by
  obtain ⟨z,hz,h0,h⟩ := hc
  let S := jetRing K t w
  have hd (i : ℕ) : ∃ d : S, i < k → z i ^ q - z i = algebraMap S A d * z (i+1) := by
    by_cases hi : i < k
    · obtain ⟨d,hd,he⟩ := h i hi
      exact ⟨⟨d,hd⟩,fun _ => he⟩
    · exact ⟨0,fun he => False.elim (hi he)⟩
  choose d hd' using hd
  obtain ⟨P,hP,hdeg,he⟩ := backward_monic hq z d hd' hz
  let c : S := ⟨z 0 - x,h0⟩
  have hx : x + algebraMap S A c = z 0 := by
    change x + (z 0 - x) = z 0
    abel
  obtain ⟨Q,hQ,hQ',hQ''⟩ := shifted_monic hP c x (by rwa [hx])
  rw [← hdeg, ← hQ']
  exact rewrites_monic hQ hQ''

end
end
end LCResearch

/-
11. A field of sequences modulo eventual equality.
Rescale the recurrences at infinity. The convergent expansions and
uniqueness give analytic traces near zero. Every nonzero element is
therefore nonzero at all sufficiently large indices, as needed when
counting primes on a full tail.
-/

namespace LCResearch
open Filter Topology Finset
open scoped Classical NNReal
noncomputable section

variable {V : Type} [AddCommGroup V]

def mahlerC {q : ℕ} (hq : 1 < q) (D P : V → V) (c : V) (n : ℕ) : V :=
  if _hn : n = 0 then c else
    let a := mahlerC hq D P c (n/q)
    if n % q = 0 then a else if n % q = 1 then D a + P a else 0
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) hq

variable {q : ℕ} {hq : 1 < q} {D P : V → V} {c : V}

lemma mahlerC_zero (hq : 1 < q) (D P : V → V) (c : V) : mahlerC hq D P c 0 = c := by
  rw [mahlerC, dif_pos rfl]

lemma mahlerC_terms (hq : 1 < q) (D P : V → V) (c : V) (m : ℕ) :
    mahlerC hq D P c m =
      (if m % q = 0 then mahlerC hq D P c (m/q) else 0) +
      (if m % q = 1 then D (mahlerC hq D P c (m/q)) + P (mahlerC hq D P c (m/q)) else 0) := by
  by_cases hm : m = 0
  · simp [hm]
  conv_lhs => rw [mahlerC, dif_neg hm]
  by_cases h : m % q = 0 <;> simp [h]

section
variable {A : Type} [NormedAddCommGroup A] [IsUltrametricDist A]
variable {H J : A → A} {a : A} {C : ℝ}

lemma mahlerC_estimate (hq : 1 < q) (hC : 1 ≤ C) (hc : ‖a‖ ≤ C)
    (hH : ∀ z, ‖H z‖ ≤ C * ‖z‖) (hJ : ∀ z, ‖J z‖ ≤ ‖z‖ ^ q) (n : ℕ) :
    ‖mahlerC hq H J a n‖ ≤ C ^ (q*n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simpa only [hn, mahlerC_zero, mul_zero, zero_add, pow_one] using hc
    have hlt := Nat.div_lt_self (show 0 < n by omega) hq
    have hi := ih (n/q) hlt
    have hnn : 0 ≤ C := by linarith
    conv_lhs => arg 1; rw [mahlerC, dif_neg hn]
    dsimp only
    split
    · exact hi.trans (pow_le_pow_right₀ hC (by gcongr))
    · split
      · rename_i hn1
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · refine ((hH _).trans (mul_le_mul_of_nonneg_left hi hnn)).trans ?_
          rw [← pow_succ']
          apply pow_le_pow_right₀ hC
          nlinarith
        · refine ((hJ _).trans (pow_le_pow_left₀ (norm_nonneg _) hi _)).trans ?_
          rw [← pow_mul]
          apply pow_le_pow_right₀ hC
          have hh := Nat.mod_add_div n q
          rw [hn1] at hh
          nlinarith [congrArg (q * ·) hh]
      · rw [norm_zero]
        exact pow_nonneg hnn _

end

end
end LCResearch

namespace LCResearch
open Filter Topology Finset
open scoped Classical NNReal
noncomputable section

variable {V : Type} [NormedAddCommGroup V] {q : ℕ}

lemma insert_sum {f : ℕ → V} {a : V} (h : HasSum f a) {j : ℕ} (hj : j < q) :
    HasSum (fun i : ℕ => if i%q = j then f (i/q) else 0) a := by
  have hq : 0 < q := Nat.zero_le _ |>.trans_lt hj
  have hi : Function.Injective (fun i : ℕ => j + q*i) :=
    fun _ _ he => Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel he)
  rw [← hi.hasSum_iff]
  · simpa only [Function.comp_def, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj,
      Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hj, zero_add, if_true] using h
  · intro m hm
    exact if_neg (fun h' => hm ⟨m/q, by dsimp; rw [← h', Nat.mod_add_div]⟩)

variable {K : Type} [NontriviallyNormedField K] [NormedSpace K V]
variable {D P : V →+ V} {C : ℝ} {c : V}

lemma mahler_sum_eq (hq : 1 < q) (hD : Continuous D) (hP : Continuous P)
    (hs : ∀ y : K, ∀ a : V, D (y • a) = y • D a)
    (hf : ∀ y : K, ∀ a : V, P (y • a) = y^q • P a)
    {x : K} {u v : V}
    (hu : HasSum (fun i => x ^ i • mahlerC hq D P c i) u)
    (hv : HasSum (fun i => (x^q) ^ i • mahlerC hq D P c i) v) :
    u = v + x • (D v + P u) := by
  have h0 := insert_sum hv (Nat.zero_lt_of_lt hq)
  have h1 := insert_sum (((hv.map D hD).add (hu.map P hP)).const_smul x) hq
  refine hu.unique ((h0.add h1).congr_fun ?_)
  intro i
  simp only [Function.comp_apply, hs, hf, ← pow_mul,
    show i / q * q = q * (i/q) from mul_comm _ _]
  conv_lhs => rhs; rw [mahlerC_terms]
  rw [smul_add]
  congr 1
  · by_cases hi : i % q = 0
    · simp only [hi, if_true]
      rw [show q*(i/q) = i by simpa [hi] using Nat.mod_add_div i q]
    · simp only [hi, if_false, smul_zero]
  · by_cases hi : i % q = 1
    · simp only [hi, if_true, ← smul_add, smul_smul, ← pow_succ']
      rw [show q*(i/q)+1 = i by rw [add_comm]; simpa [hi] using Nat.mod_add_div i q]
    · simp only [hi, if_false, smul_zero]

lemma geometric_coeff {a : ℕ → V} {B C : ℝ} (hB : 0 < B) (_hC : 0 ≤ C)
    (h : ∀ n, ‖a n‖ ≤ C * B^n) {x : K} (hx : ‖x‖ * B < 1) [CompleteSpace V] :
    Summable (fun i => x^i • a i) := by
  refine Summable.of_norm_bounded (g := fun n => C * (‖x‖*B)^n)
    ((summable_geometric_of_lt_one (by positivity) hx).mul_left _) ?_
  intro n
  rw [norm_smul, norm_pow, mul_pow]
  refine (mul_le_mul_of_nonneg_left (h n) (by positivity : 0 ≤ ‖x‖^n)).trans_eq ?_
  ring

lemma scalar_analytic [CompleteSpace K] {a : ℕ → K} {B C : ℝ} (hB : 0 < B)
    (h : ∀ n, ‖a n‖ ≤ C * B^n) :
    AnalyticAt K (fun x : K => ∑' n, x^n * a n) 0 := by
  let p := FormalMultilinearSeries.ofScalars K a
  let r : ℝ≥0 := ⟨B⁻¹, by positivity⟩
  have hr : 0 < r := by change (0:ℝ) < B⁻¹; positivity
  have hh : (r : ENNReal) ≤ p.radius := by
    apply p.le_radius_of_bound C
    intro n
    change ‖FormalMultilinearSeries.ofScalars K a n‖ * (B⁻¹)^n ≤ C
    rw [FormalMultilinearSeries.ofScalars_norm]
    refine (mul_le_mul_of_nonneg_right (h n) (by positivity : 0 ≤ (B⁻¹)^n)).trans_eq ?_
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hB.ne', one_pow, mul_one]
  have hr' : 0 < p.radius := lt_of_lt_of_le (by exact_mod_cast hr) hh
  have he : (fun x : K => ∑' n, x^n * a n) = p.sum := by
    ext x
    change _ = FormalMultilinearSeries.ofScalarsSum a x
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    apply tsum_congr
    intro n
    exact mul_comm _ _
  rw [he]
  exact (p.hasFPowerSeriesOnBall hr').analyticAt

end
end LCResearch

namespace LCResearch
open Filter Topology
open scoped Classical
noncomputable section

variable {K V : Type} [NontriviallyNormedField K] [NormedAddCommGroup V]
    [NormedSpace K V] [IsUltrametricDist V]
variable {q : ℕ} {D P : V →+ V} {C : ℝ} {c : V} {w : ℕ → K} {u v : ℕ → V}

def MahlerStep (w : ℕ → K) (u : ℕ → V) (D P : V →+ V) :=
  ∀ᶠ m : ℕ in atTop, u m = u (m+1) + w m • (D (u (m+1)) + P (u m))

omit [IsUltrametricDist V] in
lemma step_difference (hu : MahlerStep w u D P) (hv : MahlerStep w v D P) :
    MahlerStep w (u-v) D P := by
  filter_upwards [hu,hv] with m h1 h2
  simp only [Pi.sub_apply, map_sub]
  conv_lhs => rw [h1, h2, add_sub_add_comm, ← smul_sub, add_sub_add_comm]

lemma step_zero (hq : 1 < q) (hC : 1 ≤ C) (hD : ∀ x, ‖D x‖ ≤ C * ‖x‖)
    (hP : ∀ x, ‖P x‖ ≤ ‖x‖ ^ q)
    (hu : MahlerStep w u D P) (hw : Tendsto w atTop (𝓝 0)) (hlim : Tendsto u atTop (𝓝 0)) :
    ∀ᶠ m : ℕ in atTop, u m = 0 := by
  have hw' : Tendsto (fun m => ‖w m‖ * C) atTop (𝓝 0) := by
    simpa using hw.norm.mul_const C
  have hn : ∀ᶠ n : ℕ in atTop, ‖u n‖ ≤ ‖u (n+1)‖ := by
    filter_upwards [hu, hw'.eventually (gt_mem_nhds zero_lt_one),
      hlim.norm.eventually (gt_mem_nhds (by simp : ‖(0:V)‖ < 1))] with m he hx hl
    change ‖w m‖ * C < 1 at hx
    change ‖u m‖ < 1 at hl
    by_contra! hh
    have hm : 0 < ‖u m‖ := lt_of_le_of_lt (norm_nonneg _) hh
    have hm' : ‖D (u (m+1)) + P (u m)‖ ≤ C * ‖u m‖ := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        ((hD _).trans (mul_le_mul_of_nonneg_left hh.le (by linarith))) ?_)
      exact (hP _).trans ((pow_le_of_le_one hm.le hl.le (by omega : q ≠ 0)).trans
        (le_mul_of_one_le_left hm.le hC))
    have hz : ‖w m • (D (u (m+1)) + P (u m))‖ < ‖u m‖ := by
      rw [norm_smul]
      refine (mul_le_mul_of_nonneg_left hm' (norm_nonneg _)).trans_lt ?_
      rw [← mul_assoc]
      exact mul_lt_of_lt_one_left hm hx
    have hc := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hh hz)
    exact hc.ne (congrArg norm he.symm)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hn
  filter_upwards [eventually_ge_atTop N] with m hm
  by_contra hne
  have hr : ∀ᶠ n : ℕ in atTop, ‖u m‖ ≤ ‖u n‖ := by
    filter_upwards [eventually_ge_atTop m] with n hmn
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n h ih => exact ih.trans (hN n (hm.trans h))
  exact (norm_pos_iff.mpr hne).not_ge (by simpa using ge_of_tendsto hlim.norm hr)

lemma step_unique (hq : 1 < q) (hC : 1 ≤ C) (hD : ∀ x, ‖D x‖ ≤ C * ‖x‖)
    (hP : ∀ x, ‖P x‖ ≤ ‖x‖ ^ q)
    (hu : MahlerStep w u D P) (hv : MahlerStep w v D P) (hw : Tendsto w atTop (𝓝 0))
    (hu' : Tendsto u atTop (𝓝 c)) (hv' : Tendsto v atTop (𝓝 c)) :
    u =ᶠ[atTop] v := by
  have hlim : Tendsto (u-v) atTop (𝓝 0) := by simpa using! hu'.sub hv'
  filter_upwards [step_zero hq hC hD hP (step_difference hu hv) hw hlim] with m hm
  exact sub_eq_zero.mp hm

end
end LCResearch

namespace LCResearch
open Filter Topology
open scoped Classical
noncomputable section
variable {K I : Type} [NontriviallyNormedField K] [CompleteSpace K] [Fintype I]
  [IsUltrametricDist K] {q : ℕ}

lemma analytic_step (hq : 1 < q) (D P : (I → K) →+ (I → K))
    (hD : Continuous D) (hP : Continuous P)
    (hs : ∀ y : K, ∀ a, D (y • a) = y • D a)
    (hf : ∀ y : K, ∀ a, P (y • a) = y^q • P a)
    {C : ℝ} (hC : 1 ≤ C) (hd : ∀ x, ‖D x‖ ≤ C * ‖x‖)
    (hp : ∀ x, ‖P x‖ ≤ ‖x‖ ^ q)
    {w : ℕ → K} {u : ℕ → I → K} {c : I → K}
    (hw : Tendsto w atTop (𝓝 0)) (hwq : ∀ n, w (n+1) = w n ^ q)
    (hu : MahlerStep w u D P) (hlim : Tendsto u atTop (𝓝 c)) (i : I) :
    ∃ f : K → K, AnalyticAt K f 0 ∧ ∀ᶠ n in atTop, u n i = f (w n) := by
  let M := max C ‖c‖
  have hM : 1 ≤ M := hC.trans (le_max_left _ _)
  have hMp : 0 < M := by linarith
  let a := mahlerC hq D P c
  have ha (j : ℕ) : ‖a j‖ ≤ M * (M^q)^j := by
    rw [← pow_mul, ← pow_succ']
    exact mahlerC_estimate hq hM (le_max_right _ _) (fun z =>
      (hd z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) hp j
  let Y (x : K) := ∑' j : ℕ, x^j • a j
  have hY : ∀ᶠ x : K in 𝓝 0, HasSum (fun j : ℕ => x ^ j • a j) (Y x) := by
    have ht : Tendsto (fun x : K => ‖x‖ * M^q) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_norm.tendsto (0 : K)).mul_const (M^q)
    filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with x hx
    exact (geometric_coeff (by positivity) hMp.le ha hx).hasSum
  let f (i : I) (x : K) := ∑' n : ℕ, x^n * a n i
  have hf' (i : I) : AnalyticAt K (f i) 0 :=
    scalar_analytic (B := M^q) (C := M) (by positivity) fun n =>
      (norm_le_pi_norm (a n) i).trans (ha n)
  have hi (i : I) : ∀ᶠ x : K in 𝓝 0, Y x i = f i x := by
    filter_upwards [hY] with x hx
    have hmap := hx.map (Pi.evalAddMonoidHom (fun _ : I => K) i) (continuous_apply i)
    exact hmap.tsum_eq.symm
  have h0 : Tendsto (fun n => Y (w n)) atTop (𝓝 c) := by
    apply tendsto_pi_nhds.mpr
    intro j
    have hh : f j 0 = c j := by
      simp [f, a, zero_pow_eq, mahlerC_zero]
    have h := ((hf' j).continuousAt.tendsto).comp hw
    rw [hh] at h
    exact h.congr' (EventuallyEq.symm (hw.eventually (hi j)))
  have hm : MahlerStep w (fun n => Y (w n)) D P := by
    filter_upwards [hw.eventually hY, (tendsto_add_atTop_nat 1).eventually (hw.eventually hY)]
      with n h1 h2
    change HasSum (fun j : ℕ => (w (n+1))^j • a j) (Y (w (n+1))) at h2
    conv at h2 => arg 1; rw [hwq]
    exact mahler_sum_eq hq hD hP hs hf h1 h2
  refine ⟨f i,hf' i,?_⟩
  filter_upwards [step_unique hq hC hd hp hu hm hw hlim h0, hw.eventually (hi i)]
    with n hn hi'
  exact (congrFun hn i).trans hi'

end
end LCResearch

namespace LCResearch
open Filter Topology
open scoped Classical
noncomputable section

variable {d : ℝ} {q : ℕ}

lemma growth_below_one (hq : 1 < q) (hd : 1 < d)
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (h : ∀ᶠ n in atTop, d^(q^n) * f (n+1) ≤ max (f n) (f n ^ q)) :
    ∀ᶠ n in atTop, f n ≤ 1 := by
  have hd0 := zero_lt_one.trans hd
  have hq0 := Nat.zero_lt_of_lt hq
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and h)
  have hb : ∃ n ≥ N, f n ≤ 1 := by
    by_contra! hc
    have hin (k : ℕ) : (d^k)^(q^k) * f (N+k) ≤ f N ^ (q^k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        obtain ⟨_,hs⟩ := hN (N+k) (Nat.le_add_right _ _)
        rw [max_eq_right (le_self_pow₀ (hc _ (Nat.le_add_right _ _)).le (by omega))] at hs
        have aux := pow_le_pow_left₀
          (mul_nonneg (by positivity) (hf _)) ih q
        rw [mul_pow, ← pow_mul (d^k), ← pow_mul (f N), ← pow_succ] at aux
        rw [← Nat.add_assoc, pow_succ d, mul_pow, mul_assoc]
        refine le_trans ?_ aux
        have hn1 : 1 ≤ N := (hN N le_rfl).1
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ hd.le (Nat.pow_le_pow_right hq0 (by omega : k+1 ≤ N+k)))
            (hf _)).trans hs) (by positivity)
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (f N) hd
    have hl := pow_lt_pow_left₀ hk (hf _) (pow_ne_zero k hq0.ne')
    exact hl.not_ge ((le_mul_of_one_le_right (by positivity)
      (hc (N+k) (Nat.le_add_right _ _)).le).trans (hin k))
  obtain ⟨n,hn,hf'⟩ := hb
  filter_upwards [eventually_ge_atTop n] with m hm
  induction m,hm using Nat.le_induction with
  | base => exact hf'
  | succ m h ih =>
    refine (le_mul_of_one_le_left (hf _) (one_le_pow₀ (n := q^m) hd.le)).trans
      ((hN m (hn.trans h)).2.trans ?_)
    exact max_le ih (pow_le_one₀ (hf m) ih)

end
end LCResearch

namespace LCResearch
open Filter Topology
open scoped Classical
noncomputable section

variable {K V : Type} [NontriviallyNormedField K] [NormedAddCommGroup V]
    [NormedSpace K V] [IsUltrametricDist V]
variable {q : ℕ} {D P : V →+ V} {C : ℝ} {w b : ℕ → K} {u : ℕ → V}

lemma step_max (hD : ∀ x, ‖D x‖ ≤ C * ‖x‖)
    (hP : ∀ x, ‖P x‖ ≤ ‖x‖ ^ q)
    (hu : MahlerStep w u D P) (hw : Tendsto w atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ‖u (n+1)‖ ≤ max ‖u n‖ (‖w n‖ * ‖u n‖ ^ q) := by
  have ht : Tendsto (fun n => ‖w n‖ * C) atTop (𝓝 0) := by simpa using hw.norm.mul_const C
  filter_upwards [hu, ht.eventually (gt_mem_nhds zero_lt_one)] with n he hn
  change ‖w n‖ * C < 1 at hn
  by_contra! hh
  obtain ⟨h,h'⟩ := max_lt_iff.mp hh
  have hm : 0 < ‖u (n+1)‖ := lt_of_le_of_lt (norm_nonneg _) h
  have h1 : ‖w n • (D (u (n+1)) + P (u n))‖ < ‖u (n+1)‖ := by
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max _ _)
      (norm_nonneg _)).trans_lt ?_
    rw [mul_max_of_nonneg _ _ (norm_nonneg _)]
    refine max_lt ((mul_le_mul_of_nonneg_left (hD _) (norm_nonneg _)).trans_lt ?_)
      ((mul_le_mul_of_nonneg_left (hP _) (norm_nonneg _)).trans_lt h')
    rw [← mul_assoc]
    exact mul_lt_of_lt_one_left hm hn
  have h2 := congrArg norm he
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne',
    max_eq_left h1.le] at h2
  exact h.ne h2

lemma step_bounded (hq : 1 < q) (hD : ∀ x, ‖D x‖ ≤ C * ‖x‖)
    (hP : ∀ x, ‖P x‖ ≤ ‖x‖ ^ q)
    (hu : MahlerStep w u D P) (hw : Tendsto w atTop (𝓝 0))
    (hb : ∀ n, b n ≠ 0) (hbw : ∀ n, b (n+1) = b n * w n)
    (hbq : ∀ n, b (n+1) = b n ^ q)
    {d : ℝ} (hd : 1 < d) (hdw : ∀ n, d^(q^n)*‖w n‖ = 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop, ‖u n‖ ≤ M := by
  let f (n : ℕ) := ‖b n‖ * ‖u n‖
  have h1 := step_max hD hP hu hw
  have h2 (n : ℕ) : ‖b n‖ * max ‖u n‖ (‖w n‖ * ‖u n‖^q) = max (f n) (f n^q) := by
    dsimp [f]
    rw [mul_max_of_nonneg _ _ (norm_nonneg _), ← mul_assoc, ← norm_mul, ← hbw,
      hbq, norm_pow, mul_pow]
  have h3 : ∀ᶠ n in atTop, f n ≤ 1 := by
    apply growth_below_one hq hd f (fun n => by unfold f; positivity)
    filter_upwards [h1] with n hn
    rw [← h2]
    change d^(q^n) * (‖b (n+1)‖ * ‖u (n+1)‖) ≤ _
    rw [hbw, norm_mul, mul_comm ‖b n‖, ← mul_assoc, ← mul_assoc, hdw, one_mul]
    exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)
  have h4 : ∀ᶠ n in atTop, ‖u (n+1)‖ ≤ ‖u n‖ := by
    filter_upwards [h1,h3] with n hn hn'
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (hb n))
    refine (mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans ?_
    rw [h2]
    exact max_le le_rfl (pow_le_of_le_one (by unfold f; positivity) hn' (by omega))
  obtain ⟨N,hN⟩ := eventually_atTop.mp h4
  refine ⟨‖u N‖, norm_nonneg _, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n h ih => exact (hN n h).trans ih

lemma step_cauchy (hC : 1 ≤ C) (hD : ∀ x, ‖D x‖ ≤ C * ‖x‖)
    (hP : ∀ x, ‖P x‖ ≤ ‖x‖ ^ q)
    (hu : MahlerStep w u D P) (hw : Tendsto w atTop (𝓝 0))
    {M : ℝ} (hb : ∀ᶠ n in atTop, ‖u n‖ ≤ M) :
    CauchySeq u := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  have ht : Tendsto (fun n => ‖w n‖ * max (C*M) (M^q)) atTop (𝓝 0) := by
    simpa using hw.norm.mul_const (max (C*M) (M^q))
  have h : ∀ᶠ n in atTop, dist (u (n+1)) (u n) < ε := by
    filter_upwards [hu, hb, (tendsto_add_atTop_nat 1).eventually hb,
      ht.eventually (gt_mem_nhds hε)] with n he h1 h2 h3
    rw [dist_comm, dist_eq_norm, he, add_sub_cancel_left, norm_smul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) h3
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max
      ((hD _).trans (mul_le_mul_of_nonneg_left h2 (by linarith)))
      ((hP _).trans (pow_le_pow_left₀ (norm_nonneg _) h1 _)))
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨N,?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simpa using hε
  | succ n hh ih => exact (dist_triangle_max _ _ _).trans_lt (max_lt (hN n hh) ih)

end
end LCResearch

namespace LCResearch
open Filter Topology
open scoped Classical
noncomputable section

variable {K I : Type} [NontriviallyNormedField K] [CompleteSpace K] [Fintype I]
  [IsUltrametricDist K] {q : ℕ}
  {w b : ℕ → K} {X : ℕ → I → K}
  {D P : (I → K) →+ (I → K)}

omit [CompleteSpace K] [IsUltrametricDist K] in
lemma step_rescale (hs : ∀ y : K, ∀ a, D (y • a) = y • D a)
    (hf : ∀ y : K, ∀ a, P (y • a) = y^q • P a)
    (hb : ∀ n, b n ≠ 0) (hbw : ∀ n, b (n+1) = b n * w n)
    (hbq : ∀ n, b (n+1) = b n ^ q)
    (hX : ∀ᶠ n in atTop, w n • X n =
      X (n+1) + w n • (D (X (n+1)) + P (X n))) :
    MahlerStep w (fun n => (b n)⁻¹ • X n) D P := by
  filter_upwards [hX] with n hn
  apply (smul_right_injective _ (hb (n+1)))
  simp only [hs, hf, inv_pow, ← hbq, ← smul_add]
  rw [smul_add, smul_inv_smul₀ (hb _), smul_comm (b (n+1)) (w n),
    smul_inv_smul₀ (hb _), hbw, mul_comm, mul_smul, smul_inv_smul₀ (hb _)]
  exact hn

lemma analytic_recurrence (hq : 1 < q)
    (hD : Continuous D) (hP : Continuous P)
    (hs : ∀ y : K, ∀ a, D (y • a) = y • D a)
    (hf : ∀ y : K, ∀ a, P (y • a) = y^q • P a)
    {C : ℝ} (hC : 1 ≤ C) (hd : ∀ x, ‖D x‖ ≤ C * ‖x‖)
    (hp : ∀ x, ‖P x‖ ≤ ‖x‖ ^ q)
    (hb : ∀ n, b n ≠ 0) (hbw : ∀ n, b (n+1) = b n * w n)
    (hbq : ∀ n, b (n+1) = b n ^ q)
    (hw : Tendsto w atTop (𝓝 0)) (hwq : ∀ n, w (n+1) = w n ^ q)
    {d : ℝ} (hd' : 1 < d) (hdw : ∀ n, d^(q^n)*‖w n‖ = 1)
    (hX : ∀ᶠ n in atTop, w n • X n =
      X (n+1) + w n • (D (X (n+1)) + P (X n))) (i : I) :
    ∃ f : K → K, AnalyticAt K f 0 ∧ ∀ᶠ n in atTop, X n i = b n * f (w n) := by
  have hu := step_rescale hs hf hb hbw hbq hX
  obtain ⟨M,_,hM⟩ := step_bounded hq hd hp hu hw hb hbw hbq hd' hdw
  obtain ⟨c,hc⟩ := cauchySeq_tendsto_of_complete (step_cauchy hC hd hp hu hw hM)
  obtain ⟨f,hf',he⟩ := analytic_step hq D P hD hP hs hf hC hd hp hw hwq hu hc i
  refine ⟨f, hf', ?_⟩
  filter_upwards [he] with n hn
  change (b n)⁻¹ * X n i = _ at hn
  rw [← hn, mul_inv_cancel_left₀ (hb _)]

end
end LCResearch

namespace LCResearch
open Filter Topology
open scoped Classical
noncomputable section

variable {K L : Type} [NontriviallyNormedField K] [Field L]

def traceRing (π : L →+* K) (b : ℕ → K) : Subring (Germ (atTop : Filter ℕ) L) where
  carrier := {g | ∃ (a : ℕ → L) (f : K → K), ↑a = g ∧ MeromorphicAt f 0 ∧
    ∀ᶠ n in atTop, π (a n) = f (b n)}
  zero_mem' := by
    refine ⟨0, fun _ => 0, rfl, MeromorphicAt.const _ _, ?_⟩
    simp
  one_mem' := by
    refine ⟨1, fun _ => 1, rfl, MeromorphicAt.const _ _, ?_⟩
    simp
  add_mem' := by
    rintro _ _ ⟨a,f,rfl,hf,ha⟩ ⟨c,g,rfl,hg,hc⟩
    refine ⟨a+c,f+g,rfl,hf.add hg,?_⟩
    filter_upwards [ha,hc] with n hn hm
    simp only [Pi.add_apply,map_add,hn,hm]
  mul_mem' := by
    rintro _ _ ⟨a,f,rfl,hf,ha⟩ ⟨c,g,rfl,hg,hc⟩
    refine ⟨a*c,f*g,rfl,hf.mul hg,?_⟩
    filter_upwards [ha,hc] with n hn hm
    simp only [Pi.mul_apply,map_mul,hn,hm]
  neg_mem' := by
    rintro _ ⟨a,f,rfl,hf,ha⟩
    refine ⟨-a,-f,rfl,hf.neg,?_⟩
    filter_upwards [ha] with n hn
    simp only [Pi.neg_apply,map_neg,hn]

variable {π : L →+* K} {b : ℕ → K}

lemma trace_const (π : L →+* K) (b : ℕ → K) (c : L) :
    (↑(fun _ : ℕ => c) : Germ atTop L) ∈ traceRing π b :=
  ⟨_,fun _ => π c,rfl,MeromorphicAt.const _ _,Eventually.of_forall (fun _ => rfl)⟩

lemma trace_iff (a : ℕ → L) : (↑a : Germ atTop L) ∈ traceRing π b ↔
    ∃ f : K → K, MeromorphicAt f 0 ∧ ∀ᶠ n in atTop, π (a n) = f (b n) := by
  constructor
  · rintro ⟨a',f,ha,hf,h⟩
    refine ⟨f,hf,?_⟩
    filter_upwards [Germ.coe_eq.mp ha,h] with n hn hn'
    exact (congrArg π hn.symm).trans hn'
  · rintro ⟨f,hf,h⟩
    exact ⟨a,f,rfl,hf,h⟩

lemma trace_dichotomy (hb : Tendsto b atTop (𝓝[≠] 0)) {a : ℕ → L}
    (ha : (↑a : Germ atTop L) ∈ traceRing π b) :
    (∀ᶠ n in atTop, a n = 0) ∨ (∀ᶠ n in atTop, a n ≠ 0) := by
  obtain ⟨f,hf,he⟩ := (trace_iff _).mp ha
  rcases hf.eventually_eq_zero_or_eventually_ne_zero with h|h
  · left
    filter_upwards [hb.eventually h,he] with n hn hn'
    exact π.injective (by rw [map_zero,hn',hn])
  · right
    filter_upwards [hb.eventually h,he] with n hn hn'
    exact fun hz => hn (by rw [← hn',hz,map_zero])

lemma trace_isField (π : L →+* K) (hb : Tendsto b atTop (𝓝[≠] 0)) :
    IsField (traceRing π b) where
  exists_pair_ne := ⟨0,1,zero_ne_one⟩
  mul_comm := mul_comm
  mul_inv_cancel := by
    rintro ⟨g,hg⟩ hn
    induction g using Germ.inductionOn with | _ a =>
      rcases trace_dichotomy hb hg with h|h
      · exact (hn (Subtype.ext ((Germ.coe_eq (f := a) (g := 0)).mpr h))).elim
      have hi : (↑(a⁻¹) : Germ atTop L) ∈ traceRing π b := by
        obtain ⟨f,hf,he⟩ := (trace_iff _).mp hg
        refine (trace_iff _).mpr ⟨f⁻¹,hf.inv,?_⟩
        filter_upwards [he] with n hne
        simp only [Pi.inv_apply, map_inv₀, hne]
      refine ⟨⟨_,hi⟩, Subtype.ext ?_⟩
      apply (Germ.coe_eq (f := a * a⁻¹) (g := 1)).mpr
      filter_upwards [h] with n hn'
      exact mul_inv_cancel₀ hn'

def sequenceShift (L : Type) [Field L] :
    Germ (atTop : Filter ℕ) L →+* Germ (atTop : Filter ℕ) L where
  toFun g := g.compTendsto _ (tendsto_add_atTop_nat 1)
  map_one' := rfl
  map_zero' := rfl
  map_add' g h := Germ.inductionOn₂ g h fun _ _ => rfl
  map_mul' g h := Germ.inductionOn₂ g h fun _ _ => rfl

lemma trace_shift {q : ℕ} (hq : 0 < q) (hw : ∀ n, b (n+1) = b n^q)
    {g : Germ (atTop : Filter ℕ) L} (hg : g ∈ traceRing π b) :
    sequenceShift L g ∈ traceRing π b := by
  obtain ⟨a,f,rfl,hf,h⟩ := hg
  let p (x : K) := x^q
  have hp : AnalyticAt K p 0 := analyticAt_id.pow _
  have hf' : MeromorphicAt f (p 0) := by simpa [p,zero_pow hq.ne'] using hf
  refine ⟨fun n => a (n+1),f ∘ p,rfl,hf'.comp_analyticAt hp,?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h] with n hn
  exact hn.trans (congrArg f (hw _))

def traceShift (π : L →+* K) {q : ℕ} (hq : 0 < q) (hw : ∀ n, b (n+1) = b n^q) :
    (traceRing π b) →+* (traceRing π b) :=
  ((sequenceShift L).comp (traceRing π b).subtype).codRestrict
    (traceRing π b) (fun g => trace_shift hq hw g.property)

end
end LCResearch

namespace LCResearch
open Filter Topology
open scoped Classical
noncomputable section

variable {K L I : Type} [NontriviallyNormedField K] [Field L]

def coord {A : Type} [Zero A] (x : I → A) (i : Option I) : A := i.elim 0 x

def jetD (t : K) (S : I → Option I) : (I → K) →+ (I → K) where
  toFun x i := t * x i + coord x (S i)
  map_zero' := by ext i; cases S i <;> simp [coord]
  map_add' x y := by
    ext i
    cases h : S i <;> simp [coord,h,mul_add,add_add_add_comm]

def jetP (φ : K →+* K) (R : I → Option I) : (I → K) →+ (I → K) where
  toFun x i := φ (coord x (R i))
  map_zero' := by ext i; cases R i <;> simp [coord]
  map_add' x y := by ext i; cases h : R i <;> simp [coord,h]

variable {q : ℕ} {φ : K →+* K} {t : K} {R S : I → Option I}

lemma jetD_smul (y : K) (x : I → K) :
    jetD t S (y • x) = y • jetD t S x := by
  ext i
  cases h : S i <;> simp [jetD,coord,h,mul_add,mul_left_comm]

lemma jetP_smul (hφ : ∀ x, φ x = x^q) (y : K) (x : I → K) :
    jetP φ R (y • x) = y^q • jetP φ R x := by
  ext i
  cases h : R i <;> simp [jetP,coord,h,map_mul,← hφ]

lemma jetD_continuous : Continuous (jetD t S) := by
  apply continuous_pi
  intro i
  cases h : S i <;> simp [jetD, coord, h] <;> fun_prop

lemma jetP_continuous (hφ : ∀ x, φ x = x^q) : Continuous (jetP φ R) := by
  apply continuous_pi
  intro i
  cases h : R i <;> simp [jetP, coord, h, hφ] <;> fun_prop

variable [Fintype I]

lemma jetD_bound [IsUltrametricDist K] (ht : 1 ≤ ‖t‖) (x : I → K) :
    ‖jetD t S x‖ ≤ ‖t‖ * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (norm_nonneg _)
  · refine le_trans ?_ (le_mul_of_one_le_left (norm_nonneg x) ht)
    cases S i with
    | none => exact norm_zero.trans_le (norm_nonneg _)
    | some j => exact norm_le_pi_norm x j

lemma jetP_bound (hφ : ∀ x, φ x = x^q) (x : I → K) :
    ‖jetP φ R x‖ ≤ ‖x‖ ^ q := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  change ‖φ (coord x (R i))‖ ≤ _
  rw [hφ,norm_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  cases R i with
  | none => exact norm_zero.trans_le (norm_nonneg _)
  | some j => exact norm_le_pi_norm x j

end
end LCResearch

namespace LCResearch
open Filter Topology
open scoped Classical
noncomputable section

variable {K L I : Type} [NontriviallyNormedField K] [Field L]
variable {q : ℕ} {φ : K →+* K} {t : L} {R S : I → Option I}

def geoOrbit {A : Type} [Monoid A] (q : ℕ) (c : A) (n : ℕ) := c^(q^n)

lemma geo_pow {A : Type} [Monoid A] (c : A) (q n : ℕ) :
    geoOrbit q c (n+1) = geoOrbit q c n ^ q := by
  rw [geoOrbit,geoOrbit,pow_succ,pow_mul]

lemma geo_tendsto (hq : 1 < q) {c : K} (hc : c ≠ 0) (hc' : ‖c‖ < 1) :
    Tendsto (geoOrbit q c) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (fun n => pow_ne_zero _ hc)⟩
  exact (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc').comp
    (tendsto_pow_atTop_atTop_of_one_lt hq)

lemma geo_mul (hφ : ∀ x, φ x = x^q) {a c : K} (ha : a * c = -1) (n : ℕ) :
    geoOrbit q a n * geoOrbit q c n = -1 := by
  induction n with
  | zero => simpa [geoOrbit] using ha
  | succ n ih => rw [geo_pow,geo_pow,← mul_pow,← hφ,ih,map_neg,map_one]

lemma map_coord (π : L →+* K) (v : I → L) (j : Option I) :
    π (coord v j) = coord (π ∘ v) j := by cases j <;> simp [coord]

lemma jettrace_step (π : L →+* K) (hφ : ∀ x, φ x = x^q)
    {a : K} (ha : π t * a = -1)
    {X : ℕ → I → L}
    (hX : ∀ᶠ n in atTop, ∀ i : I, (geoOrbit q t (n+1) - t) * X (n+1) i =
      coord (X n) (R i) ^ q - X n i + coord (X (n+1)) (S i)) :
    ∀ᶠ n in atTop, geoOrbit q a (n+1) • (π ∘ X n) =
      (π ∘ X (n+1)) + geoOrbit q a (n+1) •
       (jetD (π t) S (π ∘ X (n+1)) + jetP φ R (π ∘ X n)) := by
  filter_upwards [hX] with n hn
  ext i
  have he := congrArg π (hn i)
  simp only [map_mul,map_pow,map_add,map_sub,map_coord,geoOrbit] at he
  simp only [Pi.smul_apply,smul_eq_mul,Function.comp_apply,Pi.add_apply,jetD,
    AddMonoidHom.coe_mk,ZeroHom.coe_mk,jetP,hφ]
  have hw := geo_mul hφ ha (n+1)
  unfold geoOrbit at *
  linear_combination (a^(q^(n+1))) * he - π (X (n+1) i) * hw

variable [CompleteSpace K] [IsUltrametricDist K] [Fintype I]

lemma jets_trace (π : L →+* K) (hq : 1 < q) (hφ : ∀ x, φ x = x^q)
    {c : K} (hc : c ≠ 0) (hc' : ‖c‖ < 1)
    (ht : 1 ≤ ‖π t‖) (ha : π t * c^(q-1) = -1)
    {X : ℕ → I → L}
    (hX : ∀ᶠ n in atTop, ∀ i : I, (geoOrbit q t (n+1) - t) * X (n+1) i =
      coord (X n) (R i) ^ q - X n i + coord (X (n+1)) (S i))
    (i : I) :
    (↑(fun n => X n i) : Germ atTop L) ∈ traceRing π (geoOrbit q c) := by
  let b n := geoOrbit q c (n+1)
  let w n := geoOrbit q (c^(q-1)) (n+1)
  have hw (n : ℕ) : w n = b n ^ (q-1) := by
    dsimp [w, b, geoOrbit]
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hb (n : ℕ) : b n ≠ 0 := pow_ne_zero _ hc
  have hbq (n : ℕ) : b (n+1) = b n ^ q := geo_pow _ _ _
  have hbw (n : ℕ) : b (n+1) = b n * w n := by
    rw [hbq,hw,← pow_succ',Nat.sub_add_cancel (by omega)]
  have hwq (n : ℕ) : w (n+1) = w n^q := geo_pow _ _ _
  have hw' : ‖w 0‖ < 1 := by
    rw [hw,norm_pow]
    refine pow_lt_one₀ (norm_nonneg _) ?_ (by omega : q-1 ≠ 0)
    dsimp [b,geoOrbit]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hc' (by positivity)
  have hw0 : w 0 ≠ 0 := by rw [hw]; exact pow_ne_zero _ (hb _)
  have htw (n : ℕ) : w n = geoOrbit q (w 0) n := by
    induction n with
    | zero => simp [geoOrbit]
    | succ n ih => rw [hwq,ih,geo_pow]
  have hd : 1 < ‖w 0‖⁻¹ := (one_lt_inv₀ (norm_pos_iff.mpr hw0)).mpr hw'
  have hdw (n : ℕ) : (‖w 0‖⁻¹)^(q^n) * ‖w n‖ = 1 := by
    rw [htw n,geoOrbit,norm_pow,← mul_pow,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0),one_pow]
  have hlim : Tendsto w atTop (𝓝 0) := by
    exact (tendsto_nhdsWithin_iff.mp (geo_tendsto hq hw0 hw')).1.congr (fun n => (htw n).symm)
  obtain ⟨f,hf,he⟩ := analytic_recurrence hq jetD_continuous (jetP_continuous hφ)
    jetD_smul (jetP_smul hφ) ht (jetD_bound ht) (jetP_bound hφ)
    hb hbw hbq hlim hwq hd hdw (jettrace_step π hφ ha hX) i
  let g (x : K) := (x^q)^(q-1)
  have hg : AnalyticAt K g 0 := (analyticAt_id.pow _).pow _
  have hf' : AnalyticAt K f (g 0) := by
    simpa [g,zero_pow (show q ≠ 0 by omega),zero_pow (show q-1 ≠ 0 by omega)] using hf
  refine (trace_iff _).mpr ⟨fun x => x^q * f (g x),
    ((analyticAt_id.pow q).mul (hf'.comp hg)).meromorphicAt,?_⟩
  filter_upwards [he] with n hn
  change π (X n i) = b n * f (w n) at hn
  rw [hn, hw]
  dsimp [g,b]
  rw [geo_pow]

end
end LCResearch

namespace LCResearch
open Filter Topology UniformSpace WithZero NNReal
open scoped Classical
noncomputable section

lemma ultra_of_iso {F E : Type} [NormedField F] [NormedField E]
    [IsUltrametricDist F] (ι : F →+* E) (h : ∀ x, ‖ι x‖ = ‖x‖) :
    IsUltrametricDist E := by
  apply isUltrametricDist_iff_forall_norm_natCast_le_one.mpr
  intro n
  rw [← map_natCast ι,h]
  exact IsUltrametricDist.norm_natCast_le_one F n

lemma ultra_complete (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] :
    IsUltrametricDist (Completion F) := by
  apply ultra_of_iso (Completion.coeRingHom : F →+* Completion F)
  intro x
  exact Completion.norm_coe x

abbrev nontrivial_completion (F : Type) [NontriviallyNormedField F] :
    NontriviallyNormedField (Completion F) where
  toNormedField := inferInstance
  non_trivial := by
    obtain ⟨x,hx⟩ := NontriviallyNormedField.non_trivial (α := F)
    exact ⟨(x : Completion F), by rw [Completion.norm_coe]; exact hx⟩

lemma ultra_closed (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] :
    ∃ (E : Type) (_ : NontriviallyNormedField E), IsUltrametricDist E ∧ IsAlgClosed E ∧
      ∃ ι : F →+* E, ∀ x, ‖ι x‖ = ‖x‖ := by
  let K := Completion F
  let : NontriviallyNormedField K := nontrivial_completion F
  let : IsUltrametricDist K := ultra_complete F
  let E := AlgebraicClosure K
  let := spectralNorm.nontriviallyNormedField K E
  let ι := (algebraMap K E).comp (Completion.coeRingHom : F →+* K)
  have hi : ∀ x, ‖ι x‖ = ‖x‖ := by
    intro x
    change spectralNorm K E (algebraMap K E (x : Completion F)) = _
    rw [spectralNorm_extends, Completion.norm_coe]
  exact ⟨E, inferInstance, ultra_of_iso ι hi, inferInstance, ι, hi⟩

open scoped Valued in
lemma infty_embed (F : Type) [Field F] :
    ∃ (E : Type) (_ : NontriviallyNormedField E), IsUltrametricDist E ∧ IsAlgClosed E ∧
      ∃ ι : RatFunc F →+* E, 1 < ‖ι RatFunc.X‖ ∧
        ∀ x ≠ 0, ‖ι x‖ = ‖ι RatFunc.X‖ ^ RatFunc.intDegree x := by
  let : Valued (RatFunc F) ℤᵐ⁰ := RatFunc.inftyValued F
  let : Valuation.IsNontrivial (Valued.v : Valuation (RatFunc F) ℤᵐ⁰) :=
    inferInstanceAs (Valuation.IsNontrivial (RatFunc.inftyValuation F))
  let : Valuation.RankOne (Valued.v : Valuation (RatFunc F) ℤᵐ⁰) :=
    Valuation.IsRankOneDiscrete.rankOne _ (show (1 : ℝ≥0) < 2 by norm_num)
  have hx : 1 < ‖(RatFunc.X : RatFunc F)‖ := by
    rw [Valued.toNormedField.one_lt_norm_iff]
    change 1 < RatFunc.inftyValuation F RatFunc.X
    rw [RatFunc.inftyValuation.X, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    decide
  obtain ⟨E,nE,hu,hc,ι,hi⟩ := ultra_closed (RatFunc F)
  refine ⟨E,nE,hu,hc,ι,(hi _).symm ▸ hx,?_⟩
  intro x hx'
  rw [hi,hi,← norm_zpow]
  have he : Valued.v x = Valued.v ((RatFunc.X : RatFunc F)^x.intDegree) := by
    change RatFunc.inftyValuationDef F x = RatFunc.inftyValuation F _
    rw [RatFunc.inftyValuation_of_nonzero F hx', RatFunc.inftyValuation.X_zpow]
  exact le_antisymm (Valued.toNormedField.norm_le_iff.mpr he.le)
    (Valued.toNormedField.norm_le_iff.mpr he.ge)

lemma infty_extend (F L : Type) [Field F] [Field L]
    [Algebra (RatFunc F) L] [Algebra.IsAlgebraic (RatFunc F) L] :
    ∃ (E : Type) (_ : NontriviallyNormedField E), IsUltrametricDist E ∧ IsAlgClosed E ∧
      ∃ ι : L →+* E, 1 < ‖ι (algebraMap (RatFunc F) L RatFunc.X)‖ ∧
        ∀ x ≠ 0, ‖ι (algebraMap (RatFunc F) L x)‖ =
          ‖ι (algebraMap (RatFunc F) L RatFunc.X)‖ ^ RatFunc.intDegree x := by
  obtain ⟨E,nE,hu,hc,π,hπ,hn⟩ := infty_embed F
  let : Algebra (RatFunc F) E := π.toAlgebra
  let ι : L →ₐ[RatFunc F] E := IsAlgClosed.lift
  refine ⟨E,nE,hu,hc,ι.toRingHom,?_,?_⟩
  · rw [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,ι.commutes]
    exact hπ
  · intro x hx
    rw [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,ι.commutes,ι.commutes]
    exact hn _ hx

end
end LCResearch

namespace LCResearch
open Filter Topology UniformSpace
open scoped Classical
noncomputable section
variable {L K I : Type} [Field L] [NontriviallyNormedField K]
  {t : L} {q : ℕ}

def Recurrence (q : ℕ) (t : L) (R S : I → Option I) (X : ℕ → I → L) : Prop :=
  ∀ᶠ n in atTop, ∀ i : I, (geoOrbit q t (n+1) - t) * X (n+1) i =
    coord (X n) (R i) ^ q - X n i + coord (X (n+1)) (S i)

def OrbitField (q : ℕ) (t : L) (A : Subring (Germ (atTop : Filter ℕ) L)) : Prop :=
  IsField A ∧
  (∀ g ∈ A, sequenceShift L g ∈ A) ∧
  (∀ c : L, (↑(fun _ : ℕ => c) : Germ atTop L) ∈ A) ∧
  (↑(geoOrbit q t) : Germ atTop L) ∈ A ∧
  (∀ (I : Type) [Fintype I] (R S : I → Option I) (X : ℕ → I → L),
    Recurrence q t R S X → ∀ i, (↑(fun n => X n i) : Germ atTop L) ∈ A)

lemma trace_orbit (π : L →+* K) (_hq : 1 < q) {φ : K →+* K} (hφ : ∀ x, φ x = x^q)
    {c : K} (hc : c ≠ 0) (ha : π t * c^(q-1) = -1) :
    (↑(geoOrbit q t) : Germ atTop L) ∈ traceRing π (geoOrbit q c) := by
  have hh : AnalyticAt K (fun z : K => z ^ (q-1)) 0 := analyticAt_id.pow _
  refine (trace_iff _).mpr ⟨fun z => -(z^(q-1))⁻¹, hh.meromorphicAt.inv.neg, ?_⟩
  apply Eventually.of_forall
  intro n
  have ht := geo_mul hφ ha n
  unfold geoOrbit at *
  rw [map_pow]
  have hn : (c^(q^n))^(q-1) = (c^(q-1))^(q^n) := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  dsimp only
  rw [hn,← one_mul (((c^(q-1))^(q^n))⁻¹),← neg_mul,← ht, mul_inv_cancel_right₀]
  exact pow_ne_zero _ (pow_ne_zero _ hc)

lemma orbit_realized (F : Type) [Field F] [Fintype F] [Algebra F L]
    [IsUltrametricDist K] [CompleteSpace K]
    (π : L →+* K) (ht : 1 < ‖π t‖)
    {c : K} (ha : π t * c^(Fintype.card F - 1) = -1) :
    OrbitField (Fintype.card F) t (traceRing π (geoOrbit (Fintype.card F) c)) := by
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  have h1 : ‖π t‖ * ‖c‖^(q-1) = 1 := by
    rw [← norm_pow, ← norm_mul, ha, norm_neg, norm_one]
  have hc : c ≠ 0 := by
    intro he
    simp [he,zero_pow (by omega : q-1 ≠ 0)] at h1
  have hc' : ‖c‖ < 1 := by
    by_contra! hle
    exact ht.not_ge (h1 ▸ le_mul_of_one_le_right (norm_nonneg (π t))
      (one_le_pow₀ (n := q-1) hle))
  let : Algebra F K := (π.comp (algebraMap F L)).toAlgebra
  let φ := (FiniteField.frobeniusAlgHom F K).toRingHom
  have hφ (x : K) : φ x = x^q := rfl
  refine ⟨trace_isField π (geo_tendsto hq hc hc'),fun _ hg =>
    trace_shift (Nat.zero_lt_of_lt hq) (geo_pow c q) hg,trace_const _ _,
    trace_orbit π hq hφ hc ha, ?_⟩
  intro I _ R S X hX i
  exact jets_trace π hq hφ hc hc' ht.le ha hX i

lemma has_orbit_field (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L]
    [Algebra (RatFunc F) L] [Algebra.IsAlgebraic (RatFunc F) L] :
    ∃ A, OrbitField (Fintype.card F) (algebraMap (RatFunc F) L RatFunc.X) A := by
  obtain ⟨E,nE,hu,hc,ι,hι,_⟩ := infty_extend F L
  let t := algebraMap (RatFunc F) L RatFunc.X
  have hne : ι t ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hι)
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  obtain ⟨c,he⟩ := IsAlgClosed.exists_pow_nat_eq (-(ι t)⁻¹)
    (by omega : 0 < Fintype.card F - 1)
  let : NontriviallyNormedField (Completion E) := nontrivial_completion E
  let j : E →+* Completion E := Completion.coeRingHom
  have : IsUltrametricDist (Completion E) := ultra_complete E
  refine ⟨_, orbit_realized F (j.comp ι) ?_ (c := j c) ?_⟩
  · change 1 < ‖(ι t : Completion E)‖
    rw [Completion.norm_coe]
    exact hι
  · change j (ι t) * (j c)^_ = _
    rw [← map_pow, ← map_mul, he, mul_neg, mul_inv_cancel₀ hne, map_neg, map_one]

lemma orbit_nonzero {A : Subring (Germ (atTop : Filter ℕ) L)}
    (hA : IsField A) {a : ℕ → L} (ha : (Germ.ofFun a : Germ (atTop : Filter ℕ) L) ∈ A)
    (hne : (Germ.ofFun a : Germ (atTop : Filter ℕ) L) ≠ 0) :
    ∀ᶠ n in atTop, a n ≠ 0 := by
  obtain ⟨⟨b,hb⟩,he⟩ := hA.mul_inv_cancel
    (a := ⟨(Germ.ofFun a : Germ (atTop : Filter ℕ) L),ha⟩) (fun h => hne (congrArg Subtype.val h))
  have hh : (Germ.ofFun a : Germ (atTop : Filter ℕ) L) * b = 1 := congrArg Subtype.val he
  clear he hb
  induction b using Germ.inductionOn with | _ b =>
    have ht := (Germ.coe_eq (f := a*b) (g := 1)).mp hh
    filter_upwards [ht] with n hn
    change a n * b n = 1 at hn
    exact left_ne_zero_of_mul_eq_one hn

end
end LCResearch

/-
12. Kernels of iterated additive maps.
Construct compatible bases of the kernels. At a place where T has
large norm and Z is bounded, the norms of the basis elements separate
the terms far enough out in any fixed finite choice of coefficients.
-/

namespace LCResearch
open Filter Topology Finset
open scoped Classical
noncomputable section

variable {Q : ℝ} {J : Type}

lemma ratio_separated (hQ : 1 < Q) {u v : ℝ} (hu : 1 ≤ u) (hv : v < Q)
    {m n : ℕ} (hmn : m < n) :
    v / Q^n < u / Q^m := by
  have hq := zero_lt_one.trans hQ
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  calc
    _ < Q * Q^m := mul_lt_mul_of_pos_right hv (by positivity)
    _ = Q^(m+1) := (pow_succ' _ _).symm
    _ ≤ Q^n := pow_le_pow_right₀ hQ.le hmn
    _ ≤ u * Q^n := le_mul_of_one_le_left (by positivity) hu

lemma tail_separation [Finite J] (hQ : 1 < Q) (c u : J → ℝ)
    (hu : ∀ i, 1 ≤ u i) (hu' : ∀ i, u i < Q) :
    ∃ N : ℕ, ∀ (i j : J) (m n : ℕ), N ≤ m → N ≤ n →
      c i - u i / Q^m = c j - u j / Q^n → m = n ∧ u i = u j := by
  have hq := zero_lt_one.trans hQ
  have h (i j : J) :
      ∀ᶠ n : ℕ in atTop, c i < c j → c i < c j - u j / Q^n := by
    by_cases hc : c i < c j
    · have he : Tendsto (fun n : ℕ => c j - u j / Q^n) atTop (𝓝 (c j)) := by
        simpa using (tendsto_const_nhds (x := c j)).sub
          ((tendsto_const_nhds (x := u j)).div_atTop (tendsto_pow_atTop_atTop_of_one_lt hQ))
      exact (he.eventually (lt_mem_nhds hc)).mono (fun _ hn _ => hn)
    · exact Eventually.of_forall fun _ ht => (hc ht).elim
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_all.mpr fun i =>
    eventually_all.mpr fun j => h i j)
  refine ⟨N,?_⟩
  intro i j m n hm hn he
  have hi := zero_lt_one.trans_le (hu i)
  have hj := zero_lt_one.trans_le (hu j)
  have hc : c i = c j := by
    rcases lt_trichotomy (c i) (c j) with hl|hl|hl
    · have hh := hN n hn i j hl
      exact ((sub_lt_self _ (by positivity : 0 < u i / Q^m)).trans hh |>.ne he).elim
    · exact hl
    · have hh := hN m hm j i hl
      exact ((sub_lt_self _ (by positivity : 0 < u j / Q^n)).trans hh |>.ne he.symm).elim
  rw [hc,sub_right_inj] at he
  rcases lt_trichotomy m n with hl|hl|hl
  · exact ((ratio_separated hQ (hu i) (hu' j) hl).ne he.symm).elim
  · subst n
    exact ⟨rfl,(div_left_inj' (by positivity : Q^m ≠ 0)).mp he⟩
  · exact ((ratio_separated hQ (hu j) (hu' i) hl).ne he).elim

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

lemma sum_unequal {s : Finset J} {f : J → K}
    (h : ∀ i ∈ s, ∀ j ∈ s, f i ≠ 0 → ‖f i‖ = ‖f j‖ → i = j)
    (he : ∑ i ∈ s, f i = 0) : ∀ i ∈ s, f i = 0 := by
  by_contra! hc
  obtain ⟨i,hi,hne⟩ := hc
  obtain ⟨j,hj,hmax⟩ := s.exists_max_image (fun k => ‖f k‖) ⟨i,hi⟩
  have hj' := lt_of_lt_of_le (norm_pos_iff.mpr hne) (hmax _ hi)
  rw [← add_sum_erase s f hj,add_eq_zero_iff_neg_eq] at he
  by_cases hs : (s.erase j).Nonempty
  · obtain ⟨k,hk,hl⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
    rw [← he,norm_neg] at hl
    obtain ⟨hn,hs'⟩ := mem_erase.mp hk
    exact hn (h j hj k hs' (norm_pos_iff.mp hj') (le_antisymm hl (hmax _ hs'))).symm
  · rw [not_nonempty_iff_eq_empty.mp hs,sum_empty,neg_eq_zero] at he
    exact norm_pos_iff.mp hj' he

end
end LCResearch

namespace LCResearch
open Filter Topology Finset
open scoped Classical
noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {q : ℕ} {T Z x y : K} {w : ℕ → K}

lemma ultra_sub_norm (h : ‖x‖ ≠ ‖y‖) : ‖x-y‖ = max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg,IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
    (by simpa using h : ‖x‖ ≠ ‖-y‖),norm_neg]

lemma ultra_sub_bound (x y : K) : ‖x-y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max x (-y)

lemma wnorm_next (hq : 1 < q) (ht : 1 < ‖T‖) (hz : ‖Z‖ ≤ 1)
    (hx : 1 ≤ ‖x‖) (hx' : ‖x‖^(q-1) < ‖T‖) (h : y^q - y = Z*x^q - T*x) :
    ‖x‖ < ‖y‖ ∧ ‖y‖^q = ‖T‖ * ‖x‖ ∧ ‖y‖^(q-1) < ‖T‖ := by
  have hc : ‖x‖^q < ‖T‖ * ‖x‖ := by
    have hh := mul_lt_mul_of_pos_right hx' (zero_lt_one.trans_le hx)
    rwa [← pow_succ,Nat.sub_add_cancel (by omega)] at hh
  have he : ‖Z*x^q‖ < ‖T*x‖ := by
    rw [norm_mul,norm_pow,norm_mul]
    exact (mul_le_of_le_one_left (by positivity) hz).trans_lt hc
  have hh := congrArg norm h
  rw [ultra_sub_norm he.ne,max_eq_right he.le,norm_mul] at hh
  have hy : ‖x‖ < ‖y‖ := by
    by_contra! hle
    have hb := ultra_sub_bound (y^q) y
    rw [hh,norm_pow] at hb
    exact hc.not_ge (hb.trans (max_le (pow_le_pow_left₀ (norm_nonneg _) hle _)
      (hle.trans (le_self_pow₀ hx (by omega)))))
  have hy' : ‖y‖ < ‖y^q‖ := by
    rw [norm_pow]
    exact lt_self_pow₀ (hx.trans_lt hy) hq
  rw [ultra_sub_norm hy'.ne',max_eq_left hy'.le,norm_pow] at hh
  refine ⟨hy,hh,?_⟩
  apply lt_of_mul_lt_mul_right _ (norm_nonneg y)
  rw [← pow_succ,Nat.sub_add_cancel (by omega),hh]
  exact mul_lt_mul_of_pos_left hy (zero_lt_one.trans ht)

def TowerRow {A : Type} [Field A] (q : ℕ) (T Z : A) (w : ℕ → A) : Prop :=
  w 0 = 1 ∧ ∀ j, w (j+1) ^ q - w (j+1) = Z * w j ^ q - T * w j

lemma wnorm_eq (hq : 1 < q) (ht : 1 < ‖T‖) (hz : ‖Z‖ ≤ 1)
    (hw : TowerRow q T Z w) (n : ℕ) :
    1 ≤ ‖w n‖ ∧ ‖w n‖ < ‖w (n+1)‖ ∧ ‖w (n+1)‖ ^ q = ‖T‖ * ‖w n‖ := by
  have hh (m : ℕ) : 1 ≤ ‖w m‖ ∧ ‖w m‖^(q-1) < ‖T‖ := by
    induction m with
    | zero => simpa [hw.1] using ht
    | succ m ih =>
      obtain ⟨hi,_,hi'⟩ := wnorm_next hq ht hz ih.1 ih.2 (hw.2 m)
      exact ⟨ih.1.trans hi.le, hi'⟩
  obtain ⟨hi,he,_⟩ := wnorm_next hq ht hz (hh n).1 (hh n).2 (hw.2 n)
  exact ⟨(hh n).1,hi,he⟩

lemma wnorm_log (hq : 1 < q) (ht : 1 < ‖T‖) (hz : ‖Z‖ ≤ 1)
    (hw : TowerRow q T Z w) (n : ℕ) :
    ((q:ℝ)-1) * Real.log ‖w n‖ / Real.log ‖T‖ = 1 - 1 / (q:ℝ)^n := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast Nat.zero_lt_of_lt hq
  have ht0 := Real.log_pos ht
  induction n with
  | zero => simp [hw.1]
  | succ n ih =>
    obtain ⟨h,_,he⟩ := wnorm_eq hq ht hz hw n
    have hh := congrArg Real.log he
    rw [Real.log_pow, Real.log_mul (zero_lt_one.trans ht).ne'
      (zero_lt_one.trans_le h).ne'] at hh
    rw [pow_succ]
    field_simp at ih ⊢
    linear_combination (q:ℝ)^n * ((q:ℝ)-1) * hh + ih

end
end LCResearch

namespace LCResearch
open Filter Topology Finset
open scoped Classical
noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {q : ℕ} {T Z : K} {w : ℕ → K}

lemma wscore (hq : 1 < q) (ht : 1 < ‖T‖) (hz : ‖Z‖ ≤ 1)
    (hw : TowerRow q T Z w) {c : K} (hc : c ≠ 0) (m a : ℕ) :
    ((q:ℝ)-1) * Real.log ‖c * w m ^ a‖ / Real.log ‖T‖ =
      ((q:ℝ)-1) * Real.log ‖c‖ / Real.log ‖T‖ + a - a / (q:ℝ)^m := by
  have h := (wnorm_eq hq ht hz hw m).1
  rw [norm_mul,norm_pow,Real.log_mul (norm_ne_zero_iff.mpr hc)
    (pow_ne_zero a (zero_lt_one.trans_le h).ne'),Real.log_pow]
  linear_combination (a:ℝ) * wnorm_log hq ht hz hw m

def TailIndependent {A : Type} [Field A] (q : ℕ) (w : ℕ → A) : Prop :=
  ∀ S : Finset A, ∃ N : ℕ, ∀ (J : Type) (s : Finset J) (m d : J → ℕ) (f : J → A),
    Function.Injective (fun i => (m i,d i)) →
    (∀ i ∈ s, N ≤ m i ∧ 0 < d i ∧ d i < q ∧ f i ∈ S) →
    ∑ i ∈ s, f i * w (m i) ^ d i = 0 → ∀ i ∈ s, f i = 0

lemma w_tail (hq : 1 < q) (ht : 1 < ‖T‖) (hz : ‖Z‖ ≤ 1)
    (hw : TowerRow q T Z w) : TailIndependent q w := by
  intro S
  let I := S × {a : Fin q // 0 < a.val}
  let u (i : I) : ℝ := i.2.val.val
  let c (i : I) := ((q:ℝ)-1) * Real.log ‖i.1.val‖ / Real.log ‖T‖ + u i
  have hu (i : I) : 1 ≤ u i := by
    unfold u
    exact_mod_cast (show 1 ≤ i.2.val.val from i.2.property)
  have hu' (i : I) : u i < (q:ℝ) := by unfold u; exact_mod_cast i.2.val.isLt
  obtain ⟨N,hN⟩ := tail_separation (by exact_mod_cast hq : 1 < (q:ℝ)) c u hu hu'
  refine ⟨N,?_⟩
  intro J s m d f hinj hf he
  have hw' (m : ℕ) := norm_pos_iff.mp (zero_lt_one.trans_le (wnorm_eq hq ht hz hw m).1)
  have h : ∀ i ∈ s, ∀ j ∈ s, f i * w (m i) ^ (d i) ≠ 0 →
      ‖f i * w (m i) ^ (d i)‖ = ‖f j * w (m j) ^ (d j)‖ → i = j := by
    intro i hi j hj hn he'
    obtain ⟨him,hie,hiq,hif⟩ := hf i hi
    obtain ⟨hjm,hje,hjq,hjf⟩ := hf j hj
    have hn' : f j * w (m j) ^ (d j) ≠ 0 := norm_ne_zero_iff.mp
      (he' ▸ norm_ne_zero_iff.mpr hn)
    have h1 := wscore hq ht hz hw (left_ne_zero_of_mul hn) (m i) (d i)
    rw [he', wscore hq ht hz hw (left_ne_zero_of_mul hn')] at h1
    have h2 := hN (⟨⟨f i,hif⟩,⟨⟨(d i),hiq⟩,hie⟩⟩ : I)
      (⟨⟨f j,hjf⟩,⟨⟨(d j),hjq⟩,hje⟩⟩ : I) _ _ him hjm h1.symm
    exact hinj (Prod.ext h2.1 (Nat.cast_injective (R := ℝ) h2.2))
  intro i hi
  exact (mul_eq_zero.mp (sum_unequal h he i hi)).resolve_right (pow_ne_zero _ (hw' _))

end
end LCResearch

namespace LCResearch
open Filter Topology Polynomial
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {q : ℕ} {T Z : K} {w : ℕ → K}

lemma artin_solution [IsAlgClosed K] (hq : 1 < q) (a : K) :
    ∃ x : K, x^q-x = a := by
  let p : K[X] := X^q-X-C a
  have hd : p.natDegree = q := by
    have h1 : ((X:K[X])^q-X).natDegree = q := by
      rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa),natDegree_X_pow]
    rw [show p = X^q-X-C a from rfl,
      natDegree_sub_eq_left_of_natDegree_lt (by simp [h1]; omega),h1]
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root p (by
    intro he; have hh : p.natDegree ≤ 0 := natDegree_le_of_degree_le he.le; omega)
  exact ⟨x,by simpa [IsRoot,p,sub_eq_zero] using hx⟩

lemma tower_row_exists [IsAlgClosed K] (hq : 1 < q) (T Z : K) :
    ∃ w, TowerRow q T Z w := by
  choose f hf using artin_solution (K := K) hq
  let w (n : ℕ) := Nat.rec (motive := fun _ => K) 1 (fun _ x => f (Z*x^q - T*x)) n
  exact ⟨w,rfl,fun n => hf _⟩

def liftRow (Z : K) (w : ℕ → K) : ℕ → K
  | 0 => w 0
  | j+1 => w (j+1) + Z * liftRow Z w j

lemma tower_key (hw : TowerRow q T Z w) (j : ℕ) :
    w (j+1)^q-w (j+1) = (Z-T)*liftRow Z w j := by
  induction j with
  | zero => simp [hw.2,hw.1,liftRow]
  | succ j ih =>
    rw [hw.2,liftRow,mul_add,mul_left_comm (Z-T) Z,← ih]
    ring

lemma tower_lift {φ : K →+* K} (hφ : ∀ x, φ x = x^q) (hw : TowerRow q T Z w) :
    TowerRow q T (Z^q) (liftRow Z w) := by
  refine ⟨hw.1,fun j => ?_⟩
  rw [liftRow,← hφ (w (j+1)+_),map_add,hφ,hφ,mul_pow]
  have h := tower_key hw j
  linear_combination h

def tower (q : ℕ) (Z : K) (w : ℕ → K) : ℕ → ℕ → K
  | 0 => w
  | h+1 => liftRow (geoOrbit q Z (h+1)) (tower q Z w h)

lemma tower_isRow {φ : K →+* K} (hφ : ∀ x, φ x = x^q)
    (hw : TowerRow q T (Z^q) w) (h : ℕ) :
    TowerRow q T (geoOrbit q Z (h+1)) (tower q Z w h) := by
  induction h with
  | zero => simpa [tower,geoOrbit] using hw
  | succ h ih =>
    rw [tower, geo_pow _ _ (h+1)]
    exact tower_lift hφ ih

lemma tower_step {φ : K →+* K} (hφ : ∀ x, φ x = x^q)
    (hw : TowerRow q T (Z^q) w) (h j : ℕ) :
    tower q Z w h (j+1)^q - tower q Z w h (j+1) =
      (geoOrbit q Z (h+1) - T) * tower q Z w (h+1) j :=
  tower_key (tower_isRow hφ hw h) j

end
end LCResearch

namespace LCResearch
open Filter Topology Polynomial Finset
open scoped Classical
noncomputable section

variable (F : Type) [Field F] [Fintype F] {K : Type} [Field K] [Algebra F K]

def jump (T Z : K) : ℕ → K →ₗ[F] K
  | 0 => LinearMap.id
  | h+1 =>
    (geoOrbit (Fintype.card F) Z (h+1) - T)⁻¹ •
      (((FiniteField.frobeniusAlgHom F K).toLinearMap - LinearMap.id).comp (jump T Z h))

def FreeParam (T Z : K) :=
  ∀ h : ℕ, geoOrbit (Fintype.card F) Z (h+1) - T ≠ 0

lemma finite_fixed {x : K} (h : x ^ Fintype.card F = x) :
    ∃ c : F, algebraMap F K c = x := by
  let p := (X:K[X])^Fintype.card F - X
  have hp : p ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card
  have h0 (y : K) : y ∈ p.roots.toFinset ↔ y ^ Fintype.card F = y := by
    rw [Multiset.mem_toFinset,mem_roots hp]
    simp [IsRoot,p,sub_eq_zero]
  have he : univ.image (algebraMap F K) = p.roots.toFinset := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      obtain ⟨c,_,rfl⟩ := mem_image.mp hy
      rw [h0,← map_pow,FiniteField.pow_card]
    · rw [card_image_of_injective _ (algebraMap F K).injective, card_univ]
      exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
        (FiniteField.X_pow_card_sub_X_natDegree_eq K Fintype.one_lt_card).le)
  have hx := (h0 x).mpr h
  rw [← he] at hx
  obtain ⟨c,_,hc⟩ := mem_image.mp hx
  exact ⟨c,hc⟩

variable {F} {T Z : K} {w : ℕ → K} {h j : ℕ}

lemma jump_apply (T Z : K) (h : ℕ) (x : K) :
    jump F T Z (h+1) x = (jump F T Z h x ^ Fintype.card F - jump F T Z h x) /
      (geoOrbit (Fintype.card F) Z (h+1) - T) := by
  rw [div_eq_mul_inv,mul_comm]; rfl

lemma jump_diagonal (hf : FreeParam F T Z) (hw : TowerRow (Fintype.card F) T
    (Z^Fintype.card F) w) (h j : ℕ) :
    jump F T Z h (w (j+h)) = tower (Fintype.card F) Z w h j := by
  induction h generalizing j with
  | zero => rfl
  | succ h ih =>
    rw [jump_apply, show j+(h+1) = j+1+h by omega, ih,
      tower_step (φ := (FiniteField.frobeniusAlgHom F K).toRingHom) (fun _ => rfl) hw,
      mul_div_cancel_left₀ _ (hf h)]

lemma jump_one (hf : FreeParam F T Z)
    (hw : TowerRow (Fintype.card F) T (Z^Fintype.card F) w) (h : ℕ) :
    jump F T Z h (w h) = 1 := by
  have he := jump_diagonal hf hw h 0
  rw [zero_add] at he
  exact he.trans (tower_isRow (φ := (FiniteField.frobeniusAlgHom F K).toRingHom)
    (fun _ => rfl) hw h).1

lemma jump_vanish (hf : FreeParam F T Z)
    (hw : TowerRow (Fintype.card F) T (Z^Fintype.card F) w)
    (hj : j < h) : jump F T Z h (w j) = 0 := by
  induction h with
  | zero => omega
  | succ h ih =>
    rw [jump_apply]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hl|rfl
    · simp [ih hl,zero_pow Fintype.card_pos.ne']
    · simp [jump_one hf hw]

end
end LCResearch

namespace LCResearch
open Filter Topology Polynomial Finset
open scoped Classical
noncomputable section

variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K]
  {T Z : K} {w : ℕ → K} {h : ℕ}

def encoded (w : ℕ → K) (c : ℕ → F) (h : ℕ) : K := ∑ i ∈ range h, c i • w i

omit [Fintype F] in
lemma encode_step (w : ℕ → K) (c : ℕ → F) (h : ℕ) :
    encoded w c (h+1) = encoded w c h + c h • w h := sum_range_succ _ _

lemma encode_killed (hf : FreeParam F T Z)
    (hw : TowerRow (Fintype.card F) T (Z^Fintype.card F) w) (c : ℕ → F) (h : ℕ) :
    jump F T Z h (encoded w c h) = 0 := by
  rw [encoded,map_sum]
  exact sum_eq_zero fun j hj => by rw [map_smul, jump_vanish hf hw (mem_range.mp hj),smul_zero]

lemma encode_detect (hf : FreeParam F T Z)
    (hw : TowerRow (Fintype.card F) T (Z^Fintype.card F) w) (c : ℕ → F) (h : ℕ) :
    jump F T Z h (encoded w c (h+1)) = algebraMap F K (c h) := by
  rw [encode_step,map_add,encode_killed hf hw,map_smul,jump_one hf hw,zero_add,
    Algebra.smul_def,mul_one]

lemma encode_unique (hf : FreeParam F T Z)
    (hw : TowerRow (Fintype.card F) T (Z^Fintype.card F) w)
    {c d : ℕ → F} (he : encoded w c h = encoded w d h) :
    ∀ i < h, c i = d i := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hn := congrArg (jump F T Z h) he
    rw [encode_detect hf hw,encode_detect hf hw] at hn
    have hh := (algebraMap F K).injective hn
    rw [encode_step,encode_step,hh,add_left_inj] at he
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|rfl
    · exact ih he i h'
    · exact hh

lemma jump_kernel (hf : FreeParam F T Z)
    (hw : TowerRow (Fintype.card F) T (Z^Fintype.card F) w) {x : K} :
    jump F T Z h x = 0 ↔ ∃ c : ℕ → F, x = encoded w c h := by
  refine ⟨?_,?_⟩
  · intro he
    induction h generalizing x with
    | zero => exact ⟨0,by simpa [encoded,jump] using he⟩
    | succ h ih =>
      rw [jump_apply,div_eq_zero_iff] at he
      obtain ⟨c,hc⟩ := finite_fixed F (sub_eq_zero.mp (he.resolve_right (hf h)))
      have hx : jump F T Z h (x - c • w h) = 0 := by
        rw [map_sub,map_smul,jump_one hf hw,Algebra.smul_def,mul_one,hc,sub_self]
      obtain ⟨d,hd⟩ := ih hx
      refine ⟨Function.update d h c,?_⟩
      have hh : encoded w (Function.update d h c) h = encoded w d h := by
        refine sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (mem_range.mp hi).ne]
      rw [encode_step,hh,Function.update_self,← hd,sub_add_cancel]
  · rintro ⟨c,rfl⟩
    exact encode_killed hf hw _ _

end
end LCResearch

/-
13. Additive relations.
A polynomial of least degree vanishing on a subgroup gives an additive
relation by taking translation differences. Express its two axes in
a basis of additive operators adapted to polynomial multiplication.
-/

namespace LCResearch
open MvPolynomial
open scoped Classical
noncomputable section

variable {K I : Type} [Field K]

def translatePoly (v : I → K) : MvPolynomial I K →ₐ[K] MvPolynomial I K :=
  aeval (fun i => X i + C (v i))

lemma translate_C (v : I → K) (a : K) : translatePoly v (C a) = C a :=
  (translatePoly v).commutes _

lemma translate_X (v : I → K) (i : I) : translatePoly v (X i) = X i + C (v i) :=
  aeval_X _ _

lemma translate_eval (v u : I → K) (p : MvPolynomial I K) :
    eval u (translatePoly v p) = eval (u+v) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [translate_X,hp]

lemma translate_deg_monomial (v : I → K) (d : I →₀ ℕ) (c : K) :
    let p := monomial d c
    translatePoly v p - p = 0 ∨ (translatePoly v p - p).totalDegree < p.totalDegree := by
  apply induction_on_monomial (motive := fun p =>
    translatePoly v p - p = 0 ∨ (translatePoly v p - p).totalDegree < p.totalDegree)
  · intro a
    left
    rw [translate_C, sub_self]
  · intro p i ih
    by_cases hp : p = 0
    · simp [hp]
    right
    rw [map_mul,translate_X,totalDegree_mul_of_isDomain hp (X_ne_zero _),totalDegree_X]
    have he : translatePoly v p * (X i+C (v i)) - p * X i =
        (translatePoly v p - p) * (X i+C (v i)) + p * C (v i) := by ring
    rw [he]
    refine (totalDegree_add _ _).trans_lt (max_lt ?_ ((totalDegree_mul _ _).trans_lt
      (by simp)))
    rcases ih with he'|ht
    · simp [he']
    · refine (totalDegree_mul _ _).trans_lt ?_
      have h := totalDegree_add (X i : MvPolynomial I K) (C (v i))
      rw [totalDegree_X,totalDegree_C] at h
      omega

lemma translate_deg (v : I → K) {p : MvPolynomial I K} (hp : 0 < p.totalDegree) :
    (translatePoly v p - p).totalDegree < p.totalDegree := by
  have he : translatePoly v p - p =
      ∑ d ∈ p.support, (translatePoly v (monomial d (coeff d p)) - monomial d (coeff d p)) := by
    rw [Finset.sum_sub_distrib,← map_sum,← p.as_sum]
  rw [he]
  apply lt_of_le_of_lt _ (Nat.sub_lt hp (show 0 < 1 by decide))
  apply totalDegree_finsetSum_le
  intro d hd
  rcases translate_deg_monomial v d (coeff d p) with h|h
  · rw [h,totalDegree_zero]; exact Nat.zero_le _
  · have h' := (totalDegree_monomial_le d (coeff d p)).trans (le_totalDegree hd)
    omega

lemma minimal_additive {H : AddSubgroup (I → K)}
    (h : ∃ p : MvPolynomial I K, p ≠ 0 ∧ ∀ u ∈ H, eval u p = 0) :
    ∃ p : MvPolynomial I K, p ≠ 0 ∧ (∀ u ∈ H, eval u p = 0) ∧
      ∀ v u : I → K, eval (u+v) p = eval u p + eval v p := by
  have e : ∃ d : ℕ, ∃ p : MvPolynomial I K, p.totalDegree = d ∧ p ≠ 0 ∧
      ∀ u ∈ H, eval u p = 0 := by
    obtain ⟨p,hp,hz⟩ := h
    exact ⟨_,p,rfl,hp,hz⟩
  obtain ⟨p,hd,hp,hz⟩ := Nat.find_spec e
  have hm (f : MvPolynomial I K) (hf : f.totalDegree < p.totalDegree)
      (he : ∀ u ∈ H, eval u f = 0) : f = 0 := by
    by_contra hn
    exact (Nat.find_min e (hf.trans_eq hd)) ⟨f,rfl,hn,he⟩
  have hpos : 0 < p.totalDegree := by
    by_contra! hle
    have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hle)
    have h0 := hz 0 H.zero_mem
    rw [he,eval_C] at h0
    exact hp (by rw [he,h0,map_zero])
  have hi (v : I → K) (hv : v ∈ H) : translatePoly v p = p := by
    apply sub_eq_zero.mp
    refine hm _ (translate_deg v hpos) ?_
    intro u hu
    rw [map_sub,translate_eval,hz _ (H.add_mem hu hv),hz u hu,sub_zero]
  refine ⟨p,hp,hz,?_⟩
  intro v u
  have ht : translatePoly v p - p - C (eval v p) = 0 := by
    refine hm _ ((totalDegree_sub_C_le _ _).trans_lt (translate_deg v hpos)) ?_
    intro w hw
    rw [map_sub,map_sub,eval_C,translate_eval,add_comm w,← translate_eval,hi w hw,
      hz w hw,sub_zero,sub_self]
  have h' := congrArg (eval u) ht
  rw [map_sub,map_sub,translate_eval,eval_C,map_zero] at h'
  linear_combination h'

end
end LCResearch

namespace LCResearch
open Polynomial Finset
open scoped Classical
noncomputable section

variable {K I : Type} [Field K] {p q : ℕ}

def PolyAdd (A : K[X]) := ∀ x y : K, A.eval (x + y) = A.eval x + A.eval y

def axisPoly (P : MvPolynomial I K) (i : I) : K[X] :=
  MvPolynomial.eval₂Hom C (fun j => if j = i then X else 0) P

lemma axis_eval [DecidableEq I] (P : MvPolynomial I K) (i : I) (a : K) :
    (axisPoly P i).eval a = MvPolynomial.eval (Pi.single i a) P := by
  unfold axisPoly
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => rw [map_add,eval_add,hP,hQ,map_add]
  | mul_X P j hP =>
    rw [map_mul,eval_mul,hP,map_mul]
    by_cases h : j = i
    · subst j; simp
    · simp [h,Pi.single_eq_of_ne]

lemma split_additive [Fintype I] (P : MvPolynomial I K)
    (hP : ∀ v u, MvPolynomial.eval (u+v) P = MvPolynomial.eval u P + MvPolynomial.eval v P) :
    (∀ i, PolyAdd (axisPoly P i)) ∧
      ∀ u, MvPolynomial.eval u P = ∑ i, (axisPoly P i).eval (u i) := by
  have hz : MvPolynomial.eval 0 P = 0 :=
    add_left_cancel (by rw [← hP,zero_add,add_zero])
  let E : (I → K) →+ K :=
    { toFun := fun u => MvPolynomial.eval u P
      map_zero' := hz
      map_add' := fun u v => hP v u }
  constructor
  · intro i x y
    rw [axis_eval,axis_eval,axis_eval,Pi.single_add,hP]
  · intro u
    have he : ∑ i, Pi.single i (u i) = u := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    simp only [axis_eval]
    change E u = ∑ i, E (Pi.single i (u i))
    rw [← map_sum,he]

lemma additive_subgroup_relation [Fintype I] [Infinite K] {H : AddSubgroup (I → K)}
    (h : ∃ P : MvPolynomial I K, P ≠ 0 ∧ ∀ u ∈ H, MvPolynomial.eval u P = 0) :
    ∃ A : I → K[X], (∃ i, A i ≠ 0) ∧ (∀ i, PolyAdd (A i)) ∧
      ∀ u ∈ H, ∑ i, (A i).eval (u i) = 0 := by
  obtain ⟨P,hp,hz,he⟩ := minimal_additive h
  obtain ⟨ha,hs⟩ := split_additive P he
  refine ⟨axisPoly P,?_,ha,fun u hu => (hs u).symm.trans (hz u hu)⟩
  by_contra! h'
  apply hp
  apply MvPolynomial.funext
  intro u
  rw [hs]
  simp [h']

lemma polyAdd_zero {A : K[X]} (ha : PolyAdd A) : A.eval 0 = 0 :=
  add_left_cancel (by rw [← ha,zero_add,add_zero])

lemma polyAdd_hasse [Infinite K] {A : K[X]} (ha : PolyAdd A) {i : ℕ} (hi : 0 < i) :
    hasseDeriv i A = C (A.coeff i) := by
  apply Polynomial.funext
  intro x
  have he : taylor x A = A + C (A.eval x) := by
    apply Polynomial.funext
    intro y
    rw [taylor_eval,eval_add,eval_C,ha]
  rw [← taylor_coeff,he,coeff_add,coeff_C,if_neg hi.ne',add_zero,eval_C]

lemma polyAdd_support [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {A : K[X]} (ha : PolyAdd A) {j : ℕ} (hj : j ∈ A.support) : ∃ n : ℕ, j = p^n := by
  have hne := mem_support_iff.mp hj
  have hj' : 0 < j := Nat.pos_of_ne_zero (by
    intro h0
    apply hne
    rw [h0,coeff_zero_eq_eval_zero,polyAdd_zero ha])
  refine ⟨_,Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat (p := p) hj' ?_⟩
  intro i hi
  obtain ⟨hi',hi''⟩ := mem_Icc.mp hi
  have h := congrArg (fun P : K[X] => P.coeff (j-i)) (polyAdd_hasse ha hi')
  rw [hasseDeriv_coeff,Nat.sub_add_cancel (by omega),coeff_C,if_neg (by omega)] at h
  rw [Nat.modEq_zero_iff_dvd]
  exact (CharP.cast_eq_zero_iff K p _).mp ((mul_eq_zero.mp h).resolve_right hne)

end
end LCResearch

namespace LCResearch
open Polynomial Finset
open scoped Classical
noncomputable section

variable (F : Type) [Field F] [Fintype F] {K : Type} [Field K]

def jumpPoly (T Z : K) : ℕ → K[X]
  | 0 => X
  | h+1 =>
    C ((geoOrbit (Fintype.card F) Z (h+1) - T)⁻¹) *
      ((jumpPoly T Z h)^Fintype.card F - jumpPoly T Z h)

def basisOp (T Z : K) (h : ℕ) : ℕ → K[X]
  | 0 => jumpPoly F T Z h
  | i+1 => C (geoOrbit (Fintype.card F) Z h) * basisOp T Z h i + basisOp T Z (h-1) i

variable {F} {T Z : K} {w : ℕ → K} {h i : ℕ}

lemma basisOp_zero (F : Type) [Field F] [Fintype F] (T Z : K) (h : ℕ) :
    basisOp F T Z h 0 = jumpPoly F T Z h := by rw [basisOp]

lemma basisOp_succ (F : Type) [Field F] [Fintype F] (T Z : K) (h i : ℕ) :
    basisOp F T Z (h+1) (i+1) =
      C (geoOrbit (Fintype.card F) Z (h+1)) * basisOp F T Z (h+1) i + basisOp F T Z h i := by
  rw [basisOp,Nat.add_sub_cancel]

variable [Algebra F K]

lemma jumpPoly_eval (F : Type) [Field F] [Fintype F] [Algebra F K]
    (T Z : K) (h : ℕ) (x : K) :
    (jumpPoly F T Z h).eval x = jump F T Z h x := by
  induction h with
  | zero => simp [jumpPoly,jump]
  | succ h ih =>
    rw [jumpPoly,eval_mul,eval_C,eval_sub,eval_pow,ih,jump_apply,div_eq_mul_inv,mul_comm]

lemma basisOp_linear (F : Type) [Field F] [Fintype F] [Algebra F K]
    (T Z : K) (h i : ℕ) (x y : K) (c : F) :
    (basisOp F T Z h i).eval (x + c • y) =
      (basisOp F T Z h i).eval x + c • (basisOp F T Z h i).eval y := by
  induction i generalizing h with
  | zero => simp only [basisOp_zero,jumpPoly_eval,map_add,map_smul]
  | succ i ih =>
    simp only [basisOp,eval_add,eval_mul,eval_C,ih]
    simp only [Algebra.smul_def]
    ring

lemma basisOp_zero_eval (F : Type) [Field F] [Fintype F] [Algebra F K]
    (T Z : K) (h i : ℕ) :
    (basisOp F T Z h i).eval 0 = 0 := by
  simpa using basisOp_linear F T Z h i 0 0 1

lemma basisOp_on_tower (hf : FreeParam F T Z)
    (hw : TowerRow (Fintype.card F) T (Z^Fintype.card F) w) (hi : i ≤ h) (j : ℕ) :
    (basisOp F T Z h i).eval (w (j+h)) = tower (Fintype.card F) Z w h (j+i) := by
  induction i generalizing h j with
  | zero => rw [basisOp_zero,jumpPoly_eval,jump_diagonal hf hw,Nat.add_zero]
  | succ i ih =>
    cases h with
    | zero => omega
    | succ h =>
      rw [basisOp_succ,eval_add,eval_mul,eval_C,ih (by omega) j,
        show j+(h+1) = j+1+h by omega,ih (by omega) (j+1),
        show j+1+i = j+i+1 by omega, show j+(i+1) = j+i+1 by omega]
      simp only [tower,liftRow]
      rw [add_comm]

lemma basisOp_kills (hf : FreeParam F T Z)
    (hw : TowerRow (Fintype.card F) T (Z^Fintype.card F) w)
    {j : ℕ} (hi : i+j < h) : (basisOp F T Z h i).eval (w j) = 0 := by
  induction i generalizing h with
  | zero => rw [basisOp_zero,jumpPoly_eval,jump_vanish hf hw (by omega)]
  | succ i ih =>
    cases h with
    | zero => omega
    | succ h =>
      rw [basisOp_succ,eval_add,eval_mul,ih (by omega),ih (by omega),mul_zero,add_zero]

lemma basisOp_detect (hf : FreeParam F T Z)
    (hw : TowerRow (Fintype.card F) T (Z^Fintype.card F) w)
    {j : ℕ} (hi : i+j = h) : (basisOp F T Z h i).eval (w j) = 1 := by
  induction i generalizing h with
  | zero =>
    rw [zero_add] at hi
    rw [hi,basisOp_zero,jumpPoly_eval,jump_one hf hw]
  | succ i ih =>
    cases h with
    | zero => omega
    | succ h =>
      rw [basisOp_succ,eval_add,eval_mul,basisOp_kills hf hw (by omega),
        ih (by omega),mul_zero,zero_add]

end
end LCResearch

namespace LCResearch
open Polynomial Finset
open scoped Classical
noncomputable section

variable (F : Type) [Field F] [Fintype F] {K : Type} [Field K]

def enact (T Z : K) (h : ℕ) : K[X] →ₗ[K] K[X] :=
  lsum fun i => LinearMap.toSpanSingleton K K[X] (basisOp F T Z h i)

omit [Field F] in
lemma enact_sum (T Z : K) (h : ℕ) (P : K[X]) :
    enact F T Z h P = ∑ i ∈ P.support, C (P.coeff i) * basisOp F T Z h i := by
  change (P.sum fun i a => a • basisOp F T Z h i) = _
  simp [sum_def,smul_eq_C_mul]

omit [Field F] in
lemma enact_monomial (T Z : K) (h i : ℕ) (c : K) :
    enact F T Z h (monomial i c) = C c * basisOp F T Z h i := by
  change ((monomial i c).sum fun j a => a • basisOp F T Z h j) = _
  rw [sum_monomial_index _ _ (by simp),smul_eq_C_mul]

lemma enact_shift (T Z : K) (h : ℕ) (P : K[X]) :
    enact F T Z (h+1) ((X - C (geoOrbit (Fintype.card F) Z (h+1))) * P) =
      enact F T Z h P := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [mul_add,map_add,map_add,hp,hq]
  | monomial i c =>
    rw [sub_mul, map_sub, X_mul_monomial, C_mul_monomial,
      enact_monomial,enact_monomial,enact_monomial,basisOp_succ,map_mul]
    ring

def opSpace (T Z : K) (h : ℕ) : Submodule K K[X] :=
  (degreeLE K h).map (enact F T Z h)

variable {F} {T Z : K} {h i : ℕ} {P : K[X]}

omit [Field F] in
lemma mem_opSpace : P ∈ opSpace F T Z h ↔
    ∃ Q : K[X], Q.natDegree ≤ h ∧ enact F T Z h Q = P := by
  simp only [opSpace, Submodule.mem_map, mem_degreeLE, natDegree_le_iff_degree_le]

lemma opSpace_mono (F : Type) [Field F] [Fintype F] (T Z : K) :
    Monotone (opSpace F T Z) := by
  apply monotone_nat_of_le_succ
  intro n P hp
  obtain ⟨Q,hQ,rfl⟩ := mem_opSpace.mp hp
  refine mem_opSpace.mpr ⟨_,?_,enact_shift F T Z n Q⟩
  refine natDegree_mul_le.trans ?_
  rw [natDegree_X_sub_C]
  omega

lemma jump_mem_space (F : Type) [Field F] [Fintype F] (T Z : K) (hi : i ≤ h) :
    jumpPoly F T Z i ∈ opSpace F T Z h := by
  apply opSpace_mono F T Z hi
  refine mem_opSpace.mpr ⟨monomial 0 1, by simp, ?_⟩
  rw [enact_monomial,map_one,one_mul,basisOp_zero]

variable [Algebra F K]

lemma enact_eval (F : Type) [Field F] [Fintype F] (T Z : K) (h : ℕ) (P : K[X]) (x : K) :
    (enact F T Z h P).eval x =
    ∑ i ∈ P.support, P.coeff i * (basisOp F T Z h i).eval x := by
  rw [enact_sum,eval_finsetSum]
  simp only [eval_mul,eval_C]

lemma enact_nonzero (hf : FreeParam F T Z) {w : ℕ → K}
    (hw : TowerRow (Fintype.card F) T (Z^Fintype.card F) w)
    (hP : P ≠ 0) (hd : P.natDegree ≤ h) : enact F T Z h P ≠ 0 := by
  have he : (enact F T Z h P).eval (w (h-P.natDegree)) = P.leadingCoeff := by
    rw [enact_eval,Finset.sum_eq_single_of_mem _ (natDegree_mem_support_of_nonzero hP)]
    · rw [basisOp_detect hf hw (Nat.add_sub_of_le hd),mul_one]
      rfl
    · intro i hi hne
      have := le_natDegree_of_mem_supp i hi
      rw [basisOp_kills hf hw (by omega),mul_zero]
  intro hn
  rw [hn,eval_zero] at he
  exact hP (leadingCoeff_eq_zero.mp he.symm)

end
end LCResearch

namespace LCResearch
open Polynomial Finset
open scoped Classical
noncomputable section
variable (F : Type) [Field F] [Fintype F] {K : Type} [Field K]

def jumpSpace (T Z : K) (h : ℕ) :=
  Submodule.span K {P : K[X] | ∃ i ≤ h, P = jumpPoly F T Z i}

variable {F} {T Z : K} {h i : ℕ} {P : K[X]}

lemma sub_jumpSpace (F : Type) [Field F] [Fintype F] (T Z : K) (hi : i ≤ h) :
    jumpPoly F T Z i ∈ jumpSpace F T Z h :=
  Submodule.subset_span ⟨i,hi,rfl⟩

lemma jumpSpace_le (F : Type) [Field F] [Fintype F] (T Z : K) (h : ℕ) :
    jumpSpace F T Z h ≤ opSpace F T Z h := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,hi,rfl⟩
  exact jump_mem_space F T Z hi

omit [Field F] in
lemma jumpPoly_power (hf : FreeParam F T Z) (i : ℕ) :
    (jumpPoly F T Z i) ^ Fintype.card F =
      (geoOrbit (Fintype.card F) Z (i+1)-T) • jumpPoly F T Z (i+1) + jumpPoly F T Z i := by
  rw [smul_eq_C_mul,jumpPoly,← mul_assoc,← map_mul,mul_inv_cancel₀ (hf i),
    map_one,one_mul,sub_add_cancel]

variable [Algebra F K]

lemma jumpSpace_power (hf : FreeParam F T Z) (hP : P ∈ jumpSpace F T Z h) :
    P ^ Fintype.card F ∈ jumpSpace F T Z (h+1) := by
  unfold jumpSpace at hP
  induction hP using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨i,hi,rfl⟩ := hp
    rw [jumpPoly_power hf]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (sub_jumpSpace F T Z (by omega)))
      (sub_jumpSpace F T Z (by omega))
  | zero =>
    rw [zero_pow Fintype.card_pos.ne']
    exact Submodule.zero_mem _
  | add p r _ _ hp hr =>
    have he : (p+r)^Fintype.card F = p^Fintype.card F+r^Fintype.card F :=
      map_add (FiniteField.frobeniusAlgHom F K[X]) p r
    rw [he]
    exact Submodule.add_mem _ hp hr
  | smul a p _ hp =>
    rw [_root_.smul_pow]
    exact Submodule.smul_mem _ _ hp

lemma qpower_member (hf : FreeParam F T Z) (hi : i ≤ h) :
    (X:K[X])^(Fintype.card F ^ i) ∈ opSpace F T Z h := by
  refine opSpace_mono F T Z hi (jumpSpace_le F T Z i ?_)
  induction i with
  | zero =>
    rw [pow_zero,pow_one]
    exact sub_jumpSpace F T Z (le_refl 0)
  | succ i ih =>
    rw [pow_succ,pow_mul]
    exact jumpSpace_power hf (ih (by omega))

def assembleOps (F : Type) [Field F] [Fintype F] (T Z : K)
    (h p e : ℕ) (B : Fin e → K[X]) :=
  ∑ a : Fin e, (enact F T Z h (B a))^(p^a.val)

variable {p e : ℕ}

lemma assemble_add (F : Type) [Field F] [Fintype F] (T Z : K)
    (h p e : ℕ) [Fact p.Prime] [CharP K p] (A B : Fin e → K[X]) :
    assembleOps F T Z h p e (A+B) = assembleOps F T Z h p e A + assembleOps F T Z h p e B := by
  simp only [assembleOps,Pi.add_apply,map_add,add_pow_char_pow,Finset.sum_add_distrib]

lemma assemble_single (F : Type) [Field F] [Fintype F] (T Z : K)
    (h p e : ℕ) (hp : 0 < p) (a : Fin e) (A : K[X]) :
    assembleOps F T Z h p e (Pi.single a A) = (enact F T Z h A)^(p^a.val) := by
  unfold assembleOps
  rw [Finset.sum_eq_single a,Pi.single_eq_same]
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi,map_zero,zero_pow (by positivity)]
  · simp

end
end LCResearch

namespace LCResearch
open Polynomial Finset
open scoped Classical
noncomputable section

variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K] [IsAlgClosed K]
  {p e : ℕ} [Fact p.Prime] [CharP K p] {T Z : K} {h : ℕ}

omit [CharP K p] in
lemma monomial_rep (hf : FreeParam F T Z) (he : 0 < e) (hq : Fintype.card F = p^e)
    (c : K) (n : ℕ) (hn : n ≤ h) :
    ∃ B : Fin e → K[X], (∀ i, (B i).natDegree ≤ h) ∧
      assembleOps F T Z h p e B = monomial (p^n) c := by
  let a : Fin e := ⟨n%e,Nat.mod_lt _ he⟩
  have hp : p.Prime := Fact.out
  have hpos : 0 < p := hp.pos
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq c (by positivity : 0 < p^a.val)
  have hi := (Nat.div_le_self n e).trans hn
  obtain ⟨A,hA,ha⟩ := mem_opSpace.mp (qpower_member hf hi)
  refine ⟨Pi.single a (d • A),?_,?_⟩
  · intro i
    by_cases h' : i = a
    · subst i
      rw [Pi.single_eq_same]
      exact (natDegree_smul_le _ _).trans hA
    · rw [Pi.single_eq_of_ne h',natDegree_zero]
      exact Nat.zero_le _
  · rw [assemble_single _ _ _ _ _ _ hp.pos,map_smul,ha,smul_eq_C_mul,mul_pow,← map_pow,
      hd,← pow_mul, hq, ← pow_mul p, ← pow_add]
    have he' : e*(n/e)+a.val = n := Nat.div_add_mod _ _
    rw [he',C_mul_X_pow_eq_monomial]

lemma polyAdd_rep [Infinite K] (hf : FreeParam F T Z) (he : 0 < e)
    (hq : Fintype.card F = p^e) {A : K[X]} (ha : PolyAdd A) (hd : A.natDegree ≤ h) :
    ∃ B : Fin e → K[X], (∀ i, (B i).natDegree ≤ h) ∧
      assembleOps F T Z h p e B = A := by
  have hs (s : Finset ℕ) (hs : s ⊆ A.support) :
      ∃ B : Fin e → K[X], (∀ i, (B i).natDegree ≤ h) ∧
        assembleOps F T Z h p e B = ∑ j ∈ s, monomial j (A.coeff j) := by
    have hp : p.Prime := Fact.out
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0,by simp,?_⟩
      have hne (a : ℕ) := pow_ne_zero a hp.ne_zero
      simp [assembleOps,zero_pow (hne _)]
    | @insert j s hj ih =>
      obtain ⟨hj',hs'⟩ := Finset.insert_subset_iff.mp hs
      obtain ⟨n,rfl⟩ := polyAdd_support p ha hj'
      have hh : n ≤ h :=
        n.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left hp.two_le n).trans
          ((le_natDegree_of_mem_supp _ hj').trans hd))
      obtain ⟨B,hB,hb⟩ := ih hs'
      obtain ⟨D,hD,hd'⟩ := monomial_rep hf he hq (A.coeff (p^n)) n hh
      refine ⟨D+B,fun i => natDegree_add_le_of_degree_le (hD i) (hB i),?_⟩
      rw [assemble_add,hd',hb,sum_insert hj]
  obtain ⟨B,hB,hb⟩ := hs A.support (Finset.Subset.refl _)
  exact ⟨B,hB,hb.trans (sum_monomial_eq A)⟩

end
end LCResearch

/-
14. Recover ordinary polynomial identities from the kernel basis.
Choose a nonzero pair of finite digit expansions with sufficiently
many initial zeros. Separation of the tails forces identities for
the coefficient convolutions. Divide out a common polynomial factor.
-/

namespace LCResearch
open Polynomial Finset
open scoped Classical
noncomputable section

variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K]
  {T Z : K} {h i : ℕ} {w : ℕ → K}

def reading (w : ℕ → K) : K[X] →ₗ[K] K :=
  lsum fun i => LinearMap.toSpanSingleton K K (w i)

lemma readsum (w : ℕ → K) (P : K[X]) :
    reading w P = ∑ j ∈ P.support, P.coeff j * w j := rfl

lemma readmon (w : ℕ → K) (i : ℕ) (a : K) :
    reading w (monomial i a) = a * w i := by
  change (monomial i a).sum (fun j c => c * w j) = _
  exact sum_monomial_index _ _ (by simp)

def readF (w : ℕ → K) (P : F[X]) := reading w (P.map (algebraMap F K))

omit [Fintype F] in
lemma readF_add (w : ℕ → K) (P Q : F[X]) :
    readF w (P+Q) = readF w P + readF w Q := by
  rw [readF,Polynomial.map_add,map_add]; rfl

lemma basis_read (hf : FreeParam F T Z) (hw : TowerRow (Fintype.card F) T
    (Z^Fintype.card F) w) (N : ℕ) (P : F[X]) (hi : i ≤ h) :
    (basisOp F T Z h i).eval (readF (fun j => w (j+N+h)) P) =
      reading (fun j => tower (Fintype.card F) Z w h (j+N))
        (X^i * P.map (algebraMap F K)) := by
  have hlin (x y : K) : (basisOp F T Z h i).eval (x+y) =
      (basisOp F T Z h i).eval x + (basisOp F T Z h i).eval y := by
    simpa using basisOp_linear F T Z h i x y 1
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [readF_add,hlin,hp,hq,Polynomial.map_add,mul_add,map_add]
  | monomial j c =>
    have he : (basisOp F T Z h i).eval (c • w (j+N+h)) =
        c • tower (Fintype.card F) Z w h (j+i+N) := by
      have hh := basisOp_linear F T Z h i 0 (w (j+N+h)) c
      rw [zero_add,basisOp_zero_eval F,zero_add,basisOp_on_tower hf hw hi,
        show j+N+i = j+i+N by omega] at hh
      exact hh
    rw [readF,Polynomial.map_monomial,readmon,← Algebra.smul_def,he,Algebra.smul_def,
      X_pow_eq_monomial,monomial_mul_monomial,readmon,one_mul,add_comm i]

lemma enact_read (hf : FreeParam F T Z) (hw : TowerRow (Fintype.card F) T
    (Z^Fintype.card F) w) (N : ℕ) (P : F[X]) (A : K[X]) (hA : A.natDegree ≤ h) :
    (enact F T Z h A).eval (readF (fun j => w (j+N+h)) P) =
      reading (fun j => tower (Fintype.card F) Z w h (j+N))
        (A * P.map (algebraMap F K)) := by
  rw [enact_eval]
  conv_rhs =>
    rhs
    lhs
    rw [← sum_monomial_eq A,sum_def]
  rw [Finset.sum_mul,map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [basis_read hf hw N P ((le_natDegree_of_mem_supp i hi).trans hA),
    ← C_mul_X_pow_eq_monomial,mul_assoc,← smul_eq_C_mul,map_smul,smul_eq_mul]

lemma coeff_pool (F : Type) [Field F] [Fintype F] [Algebra F K] (P : K[X]) :
    ∃ S : Finset K, ∀ (a : F[X]) (i : ℕ), (P * a.map (algebraMap F K)).coeff i ∈ S := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨S,hs⟩ := hp
    obtain ⟨U,hu⟩ := hq
    refine ⟨(S ×ˢ U).image (fun z => z.1+z.2),fun a i => ?_⟩
    rw [add_mul,coeff_add]
    exact mem_image.mpr ⟨(_, _),mem_product.mpr ⟨hs a i,hu a i⟩,rfl⟩
  | monomial j c =>
    refine ⟨univ.image (fun d : F => c * algebraMap F K d),fun a i => ?_⟩
    by_cases hj : j ≤ i
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
      rw [add_comm j,coeff_monomial_mul,coeff_map]
      exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
    · rw [← C_mul_X_pow_eq_monomial,mul_assoc,coeff_C_mul,X_pow_mul,coeff_mul_X_pow',
        if_neg hj]
      exact mem_image.mpr ⟨0,mem_univ _,by rw [map_zero]⟩

end
end LCResearch

namespace LCResearch
open Polynomial Finset
open scoped Classical
noncomputable section
variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K]
  {T Z : K} {h : ℕ} {w : ℕ → K}

lemma coeff_pairs (F : Type) [Field F] [Fintype F] [Algebra F K]
    (P Q : K[X]) :
    ∃ S : Finset K, ∀ (a b : F[X]) (i : ℕ), (P * a.map (algebraMap F K) +
      Q * b.map (algebraMap F K)).coeff i ∈ S := by
  obtain ⟨S,hS⟩ := coeff_pool F P
  obtain ⟨U,hU⟩ := coeff_pool F Q
  refine ⟨(S ×ˢ U).image (fun z => z.1+z.2),fun a b i => ?_⟩
  rw [coeff_add]
  exact mem_image.mpr ⟨(_, _),mem_product.mpr ⟨hS a i,hU b i⟩,rfl⟩

variable {p e : ℕ} [Fact p.Prime] [CharP K p]

lemma coeff_blocks (F : Type) [Field F] [Fintype F] [Algebra F K]
    (p : ℕ) (A B : Fin e → K[X]) :
    ∃ S : Finset K, ∀ (a b : F[X]) (i : Fin e) (j : ℕ),
      ((A i * a.map (algebraMap F K) + B i * b.map (algebraMap F K)).coeff j)^(p^i.val) ∈ S := by
  choose s hs using fun i => coeff_pairs F (A i) (B i)
  refine ⟨univ.biUnion (fun i => (s i).image (fun z => z^(p^i.val))),?_⟩
  intro a b i j
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨_,hs i a b j,rfl⟩⟩

lemma tail_recover (ht : TailIndependent (p^e) w) (S : Finset K) :
    ∃ N : ℕ, ∀ P : Fin e → K[X],
      (∀ (i : Fin e) (j : ℕ), (P i).coeff j ^(p^i.val) ∈ S) →
      ∑ i, (reading (fun j => w (j+N)) (P i))^(p^i.val) = 0 → ∀ i, P i = 0 := by
  obtain ⟨N,hN⟩ := ht S
  refine ⟨N,?_⟩
  intro P hP he
  let s := univ.biUnion fun i => (P i).support
  have hs (i : Fin e) : (P i).support ⊆ s :=
    fun _ hj => mem_biUnion.mpr ⟨i,mem_univ _,hj⟩
  let f (x : Fin e × ℕ) := (P x.1).coeff x.2 ^ (p^x.1.val)
  have hh :
      ∑ x ∈ univ ×ˢ s, f x * w (x.2+N)^(p^x.1.val) = 0 := by
    rw [Finset.sum_product]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he
    have hr : reading (fun j => w (j+N)) (P i) =
        ∑ j ∈ s, (P i).coeff j * w (j+N) :=
      Polynomial.sum_eq_of_subset (fun j c => c * w (j+N)) (fun _ => zero_mul _) (hs i)
    rw [hr,sum_pow_char_pow]
    simp only [f,mul_pow]
  have hp : p.Prime := Fact.out
  have hinj : Function.Injective (fun x : Fin e × ℕ => (x.2+N,p^x.1.val)) := by
    intro x y h
    have he' := (Prod.mk.inj h)
    exact Prod.ext (Fin.ext ((pow_right_strictMono₀ hp.one_lt).injective he'.2))
      (Nat.add_right_cancel he'.1)
  have hz := hN _ _ _ _ f hinj (fun x _ => ⟨Nat.le_add_left _ _,by exact pow_pos hp.pos _,
    Nat.pow_lt_pow_of_lt hp.one_lt x.1.isLt,hP _ _⟩) hh
  intro i
  ext j
  rw [coeff_zero]
  by_contra hne
  have hj := hs i (mem_support_iff.mpr hne)
  exact (pow_ne_zero _ hne) (hz (i,j) (mem_product.mpr ⟨mem_univ _,hj⟩))

lemma detect_pair (hf : FreeParam F T Z)
    (hw : TowerRow (Fintype.card F) T (Z^Fintype.card F) w)
    (ht : TailIndependent (Fintype.card F) (tower (Fintype.card F) Z w h))
    (hq : Fintype.card F = p^e)
    (A B : Fin e → K[X]) (hA : ∀ i, (A i).natDegree ≤ h) (hB : ∀ i, (B i).natDegree ≤ h) :
    ∃ N : ℕ, ∀ (a b : F[X]),
      (assembleOps F T Z h p e A).eval (readF (fun j => w (j+N)) a) +
      (assembleOps F T Z h p e B).eval (readF (fun j => w (j+N)) b) = 0 →
      ∀ i, A i * a.map (algebraMap F K) + B i * b.map (algebraMap F K) = 0 := by
  obtain ⟨S,hS⟩ := coeff_blocks F p A B
  have ht' : TailIndependent (p^e) (tower (Fintype.card F) Z w h) := by
    rw [← hq]; exact ht
  obtain ⟨N,hN⟩ := tail_recover ht' S
  refine ⟨N+h,?_⟩
  intro a b he
  apply hN _ (hS a b)
  unfold assembleOps at he
  rw [eval_finsetSum,eval_finsetSum,← Finset.sum_add_distrib] at he
  refine Eq.trans (sum_congr rfl fun i _ => ?_) he
  rw [map_add,add_pow_char_pow,eval_pow,eval_pow]
  simp only [← Nat.add_assoc]
  rw [enact_read hf hw N a (A i) (hA i),enact_read hf hw N b (B i) (hB i)]

end
end LCResearch

namespace LCResearch
open Polynomial Finset
open scoped Classical
noncomputable section

variable {F K I : Type} [Field F] [Field K] [Algebra F K]
  {a b : F[X]} {A B : I → K[X]} {h : ℕ}

lemma line_factors (hne : a ≠ 0 ∨ b ≠ 0)
    (he : ∀ i, A i * a.map (algebraMap F K) + B i * b.map (algebraMap F K) = 0) :
    ∃ (c d : F[X]) (L : I → K[X]), (c ≠ 0 ∨ d ≠ 0) ∧
      (∀ i, A i = L i * c.map (algebraMap F K)) ∧
      (∀ i, B i = L i * d.map (algebraMap F K)) := by
  let g := GCDMonoid.gcd b (-a)
  have hg : g ≠ 0 := by
    rcases hne with h|h
    · exact gcd_ne_zero_of_right (neg_ne_zero.mpr h)
    · exact gcd_ne_zero_of_left h
  let c := b/g
  let d := -a/g
  have hc : g*c = b := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left _ _)
  have hd : g*d = -a := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right _ _)
  have hcd : c ≠ 0 ∨ d ≠ 0 := by
    by_contra! hn
    rw [hn.1,mul_zero] at hc
    rw [hn.2,mul_zero] at hd
    exact hne.elim (fun h => h (neg_eq_zero.mp hd.symm)) (fun h => h hc.symm)
  have hline (i : I) :
      A i * d.map (algebraMap F K) = B i * c.map (algebraMap F K) := by
    apply mul_left_cancel₀ (Polynomial.map_ne_zero hg : g.map (algebraMap F K) ≠ 0)
    rw [mul_left_comm,mul_left_comm _ (B i),← Polynomial.map_mul,← Polynomial.map_mul,
      hd,hc,Polynomial.map_neg]
    linear_combination -(he i)
  have hcop : IsCoprime c d := isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hg
  obtain ⟨r,s,hs⟩ := hcop.map (Polynomial.mapRingHom (algebraMap F K))
  change r * c.map (algebraMap F K) + s * d.map (algebraMap F K) = 1 at hs
  refine ⟨c,d,fun i => r*A i + s*B i,hcd,?_,?_⟩
  · intro i
    linear_combination -(A i)*hs + s*(hline i)
  · intro i
    linear_combination -(B i)*hs - r*(hline i)

lemma line_bound {c d : F[X]} {P : K[X]} (hne : c ≠ 0 ∨ d ≠ 0) (hp : P ≠ 0)
    (ha : (P * c.map (algebraMap F K)).natDegree ≤ h)
    (hb : (P * d.map (algebraMap F K)).natDegree ≤ h) :
    P.natDegree + max c.natDegree d.natDegree ≤ h := by
  have aux (a : F[X]) (ha' : a ≠ 0)
      (h' : (P * a.map (algebraMap F K)).natDegree ≤ h) :
      P.natDegree + a.natDegree ≤ h := by
    rwa [natDegree_mul hp (Polynomial.map_ne_zero ha'),
      natDegree_map_eq_of_injective (algebraMap F K).injective] at h'
  by_cases hc : c = 0
  · rw [hc,natDegree_zero,zero_max]
    exact aux _ (hne.resolve_left (not_not.mpr hc)) hb
  by_cases hd : d = 0
  · rw [hd,natDegree_zero,max_eq_left (Nat.zero_le _)]
    exact aux _ hc ha
  rw [add_max]
  exact max_le (aux _ hc ha) (aux _ hd hb)

lemma line_primitive (hne : a ≠ 0 ∨ b ≠ 0)
    (hn : ∃ i, A i ≠ 0 ∨ B i ≠ 0)
    (ha : ∀ i, (A i).natDegree ≤ h) (hb : ∀ i, (B i).natDegree ≤ h)
    (he : ∀ i, A i * a.map (algebraMap F K) + B i * b.map (algebraMap F K) = 0) :
    ∃ (u l : ℕ) (c d : F[X]) (L : I → K[X]), u+l = h ∧ (c ≠ 0 ∨ d ≠ 0) ∧
      c.natDegree ≤ u ∧ d.natDegree ≤ u ∧ (∃ i, L i ≠ 0) ∧
      (∀ i, (L i).natDegree ≤ l) ∧
      (∀ i, A i = L i * c.map (algebraMap F K)) ∧
      (∀ i, B i = L i * d.map (algebraMap F K)) := by
  obtain ⟨c,d,L,hcd,hA,hB⟩ := line_factors hne he
  have hu (i : I) (hi : L i ≠ 0) :
      (L i).natDegree + max c.natDegree d.natDegree ≤ h :=
    line_bound hcd hi (by rw [← hA]; exact ha i) (by rw [← hB]; exact hb i)
  obtain ⟨i,hi⟩ := hn
  have hL : L i ≠ 0 := by
    intro hz
    simp [hA,hB,hz] at hi
  let u := max c.natDegree d.natDegree
  have hul : u ≤ h := (Nat.le_add_left _ _).trans (hu i hL)
  refine ⟨u,h-u,c,d,L,Nat.add_sub_of_le hul,hcd,le_max_left _ _,le_max_right _ _,
    ⟨i,hL⟩,?_,hA,hB⟩
  intro j
  by_cases hh : L j = 0
  · simp [hh]
  · exact Nat.le_sub_of_add_le (hu j hh)

end
end LCResearch

namespace LCResearch
open Polynomial Finset
open scoped Classical
noncomputable section
variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K]
  {T Z : K} {h u l i j : ℕ}

lemma geo_add (z : K) (q u l : ℕ) :
    geoOrbit q (geoOrbit q z u) l = geoOrbit q z (u+l) := by
  rw [geoOrbit,geoOrbit,geoOrbit,pow_add,pow_mul]

omit [Algebra F K] [Field F] in
lemma free_geo (hf : FreeParam F T Z) (u : ℕ) :
    FreeParam F T (geoOrbit (Fintype.card F) Z u) := by
  intro l
  rw [geo_add,← Nat.add_assoc]
  exact hf _

lemma basis_chain (hf : FreeParam F T Z) (x : K) (hi : i ≤ h) :
    ((basisOp F T Z h i).eval x)^(Fintype.card F) - (basisOp F T Z h i).eval x =
      (geoOrbit (Fintype.card F) Z (h+1) - T) * (basisOp F T Z (h+1) i).eval x := by
  induction i generalizing h with
  | zero =>
    rw [basisOp_zero,basisOp_zero,jumpPoly_eval,jumpPoly_eval,jump_apply,
      mul_div_cancel₀ _ (hf h)]
  | succ i ih =>
    cases h with
    | zero => omega
    | succ h =>
      have hadd (a b : K) : (a+b)^Fintype.card F =
          a^Fintype.card F+b^Fintype.card F :=
        map_add (FiniteField.frobeniusAlgHom F K) a b
      rw [basisOp_succ,basisOp_succ,eval_add,eval_mul,eval_C,eval_add,eval_mul,eval_C,
        hadd,mul_pow,← geo_pow]
      linear_combination geoOrbit (Fintype.card F) Z (h+1+1) * ih (h := h+1) (by omega)
        + ih (h := h) (by omega)

lemma jump_after_basis (hf : FreeParam F T Z) (x : K) (hj : j ≤ u) (l : ℕ) :
    jump F T (geoOrbit (Fintype.card F) Z u) l ((basisOp F T Z u j).eval x) =
      (basisOp F T Z (u+l) j).eval x := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [jump_apply,ih,basis_chain hf x (show j ≤ u+l by omega),geo_add,← Nat.add_assoc,
      mul_div_cancel_left₀ _ (hf _)]

lemma basis_after_basis (hf : FreeParam F T Z) (x : K) (hj : j ≤ u) (hi : i ≤ l) :
    (basisOp F T (geoOrbit (Fintype.card F) Z u) l i).eval ((basisOp F T Z u j).eval x) =
      (basisOp F T Z (u+l) (j+i)).eval x := by
  induction i generalizing l with
  | zero => rw [basisOp_zero,jumpPoly_eval,jump_after_basis hf x hj,Nat.add_zero]
  | succ i ih =>
    cases l with
    | zero => omega
    | succ l =>
      rw [basisOp_succ,eval_add,eval_mul,eval_C,ih (l := l+1) (by omega),
        ih (l := l) (by omega),geo_add,← Nat.add_assoc,← Nat.add_assoc j,
        basisOp_succ,eval_add,eval_mul,eval_C]

lemma basis_after_input (hf : FreeParam F T Z) (x : K)
    (hi : i ≤ l) (H : F[X]) (hh : H.natDegree ≤ u) :
    (basisOp F T (geoOrbit (Fintype.card F) Z u) l i).eval
      ((enact F T Z u (H.map (algebraMap F K))).eval x) =
      (enact F T Z (u+l) (X^i * H.map (algebraMap F K))).eval x := by
  let B := basisOp F T (geoOrbit (Fintype.card F) Z u) l i
  let E : K →+ K := {
    toFun := fun y => B.eval y
    map_zero' := basisOp_zero_eval F _ _ _ _
    map_add' := fun y z => by simpa [B] using basisOp_linear F T (geoOrbit (Fintype.card F) Z u) l i y z 1 }
  have hs (y : K) (a : F) : E (a • y) = a • E y := by
    have he := basisOp_linear F T (geoOrbit (Fintype.card F) Z u) l i 0 y a
    rw [zero_add,basisOp_zero_eval F,zero_add] at he
    exact he
  have ha : H.map (algebraMap F K) =
      ∑ j ∈ H.support, monomial j (algebraMap F K (H.coeff j)) := by
    conv_lhs => rhs; rw [← sum_monomial_eq H,sum_def]
    rw [Polynomial.map_sum]
    simp only [Polynomial.map_monomial]
  change E _ = _
  rw [ha,map_sum,eval_finsetSum,map_sum,Finset.mul_sum,map_sum,eval_finsetSum]
  refine sum_congr rfl fun j hj => ?_
  rw [enact_monomial,eval_mul,eval_C,← Algebra.smul_def,hs,Algebra.smul_def,
    X_pow_eq_monomial,monomial_mul_monomial,one_mul,enact_monomial,eval_mul,eval_C,
    add_comm i j]
  exact congrArg (fun z => algebraMap F K (H.coeff j) * z)
    (basis_after_basis hf x ((le_natDegree_of_mem_supp j hj).trans hh) hi)

lemma enact_after_input (hf : FreeParam F T Z) (x : K)
    (A : K[X]) (ha : A.natDegree ≤ l) (H : F[X]) (hh : H.natDegree ≤ u) :
    (enact F T (geoOrbit (Fintype.card F) Z u) l A).eval
      ((enact F T Z u (H.map (algebraMap F K))).eval x) =
      (enact F T Z (u+l) (A * H.map (algebraMap F K))).eval x := by
  rw [enact_eval]
  have he : A * H.map (algebraMap F K) =
      ∑ i ∈ A.support, monomial i (A.coeff i) * H.map (algebraMap F K) := by
    rw [← Finset.sum_mul,← sum_def, sum_monomial_eq]
  rw [he,map_sum,eval_finsetSum]
  refine sum_congr rfl fun i hi => ?_
  rw [basis_after_input hf x ((le_natDegree_of_mem_supp i hi).trans ha) H hh,
    ← C_mul_X_pow_eq_monomial,mul_assoc,← smul_eq_C_mul,map_smul,smul_eq_C_mul,eval_mul,eval_C]

end
end LCResearch

namespace LCResearch
open Polynomial Finset
open scoped Classical
noncomputable section

variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K]
  {T Z : K} {w : ℕ → K}

def HasDigits (F : Type) [Field F] [Algebra F K] (w : ℕ → K) (x : K) : Prop :=
  ∃ c : F[X], readF w c = x

lemma jump_hasDigits (hf : FreeParam F T Z)
    (hw : TowerRow (Fintype.card F) T (Z^Fintype.card F) w)
    {k : ℕ} {x : K} (hx : jump F T Z k x = 0) : HasDigits F w x := by
  obtain ⟨c,rfl⟩ := (jump_kernel hf hw).mp hx
  refine ⟨∑ i ∈ range k, monomial i (c i),?_⟩
  rw [readF,Polynomial.map_sum,map_sum,encoded]
  refine sum_congr rfl fun i hi => ?_
  rw [Polynomial.map_monomial,readmon,Algebra.smul_def]

omit [Fintype F] in
lemma shift_readF (w : ℕ → K) (N : ℕ) (a : F[X]) :
    readF w (X^N * a) = readF (fun i => w (i+N)) a := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb => rw [mul_add,readF_add,readF_add,ha,hb]
  | monomial i c =>
    rw [readF,readF,X_pow_eq_monomial,monomial_mul_monomial,one_mul,
      Polynomial.map_monomial,Polynomial.map_monomial,readmon,readmon,add_comm N]

omit [Fintype F] in
lemma readF_difference (w : ℕ → K) {N : ℕ} {a b : F[X]}
    (he : ∀ j < N, a.coeff j = b.coeff j) :
    HasDigits F (fun i => w (i+N)) (readF w a - readF w b) := by
  have hx : X^N ∣ a-b := X_pow_dvd_iff.mpr fun j hj => by rw [coeff_sub,he j hj,sub_self]
  obtain ⟨c,hc⟩ := hx
  refine ⟨c,?_⟩
  rw [← shift_readF,← hc,readF,Polynomial.map_sub,map_sub]; rfl

lemma find_digits (F : Type) [Field F] [Fintype F] [Algebra F K]
    {S : Set (K × K)} (hs : S.Infinite)
    (hs' : ∀ x ∈ S, HasDigits F w x.1 ∧ HasDigits F w x.2)
    (N : ℕ) :
    ∃ (a b : F[X]) (x y : K × K), x ∈ S ∧ y ∈ S ∧ (a ≠ 0 ∨ b ≠ 0) ∧
      readF (fun j => w (j+N)) a = x.1 - y.1 ∧
      readF (fun j => w (j+N)) b = x.2 - y.2 := by
  have : Infinite S := hs.to_subtype
  choose c hc using fun x : S => (hs' x x.property).1
  choose d hd using fun x : S => (hs' x x.property).2
  obtain ⟨x,y,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun x : S => fun j : Fin N => ((c x).coeff j.val, (d x).coeff j.val))
  obtain ⟨a,ha⟩ := readF_difference w (N := N) (a := c x) (b := c y)
    (fun j hj => (Prod.mk.inj (congrFun he ⟨j,hj⟩)).1)
  obtain ⟨b,hb⟩ := readF_difference w (N := N) (a := d x) (b := d y)
    (fun j hj => (Prod.mk.inj (congrFun he ⟨j,hj⟩)).2)
  rw [hc,hc] at ha
  rw [hd,hd] at hb
  refine ⟨a,b,x,y,x.property,y.property,?_,ha,hb⟩
  by_contra! hh
  simp [hh,readF] at ha hb
  exact hne (Subtype.ext (Prod.ext (sub_eq_zero.mp ha.symm) (sub_eq_zero.mp hb.symm)))

end
end LCResearch

namespace LCResearch
open Polynomial Finset
open scoped Classical
noncomputable section
variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K]
  {T Z : K} {h u l p e : ℕ} {A B : K[X]} {w : ℕ → K}

lemma polyAdd_sub (ha : PolyAdd A) (x y : K) : A.eval (x-y) = A.eval x - A.eval y := by
  apply eq_sub_iff_add_eq.mpr
  rw [← ha,sub_add_cancel]

lemma enact_add (F : Type) [Field F] [Fintype F] [Algebra F K] (T Z : K)
    (h : ℕ) (P : K[X]) : PolyAdd (enact F T Z h P) := by
  intro x y
  rw [enact_eval,enact_eval,enact_eval,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have he := basisOp_linear F T Z h i x y 1
  rw [one_smul,one_smul] at he
  rw [he,mul_add]

lemma assemble_input [Infinite K] (hf : FreeParam F T Z) (L : Fin e → K[X])
    (p : ℕ) (hl : ∀ i, (L i).natDegree ≤ l) (c : F[X]) (hc : c.natDegree ≤ u) :
    assembleOps F T Z (u+l) p e (fun i => L i * c.map (algebraMap F K)) =
    (assembleOps F T (geoOrbit (Fintype.card F) Z u) l p e L).comp
      (enact F T Z u (c.map (algebraMap F K))) := by
  apply Polynomial.funext
  intro x
  rw [eval_comp,assembleOps,assembleOps,eval_finsetSum,eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_pow,eval_pow,enact_after_input hf x (L i) (hl i) c hc]

variable [Fact p.Prime] [CharP K p]

lemma assemble_polyAdd (F : Type) [Field F] [Fintype F] [Algebra F K]
    (T Z : K) (h : ℕ) (p : ℕ) [Fact p.Prime] [CharP K p] (L : Fin e → K[X]) :
    PolyAdd (assembleOps F T Z h p e L) := by
  intro x y
  simp only [assembleOps,eval_finsetSum,eval_pow,← sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [enact_add F T Z h (L i),add_pow_char_pow]

lemma operator_factor [Infinite K] [IsAlgClosed K]
    (hf : FreeParam F T Z)
    (hw : TowerRow (Fintype.card F) T (Z^Fintype.card F) w)
    (ht : ∀ h, TailIndependent (Fintype.card F) (tower (Fintype.card F) Z w h))
    (he : 0 < e) (hq : Fintype.card F = p^e)
    (ha : PolyAdd A) (hb : PolyAdd B) (hne : A ≠ 0 ∨ B ≠ 0)
    {S : Set (K × K)} (hs : S.Infinite)
    (hs' : ∀ x ∈ S, HasDigits F w x.1 ∧ HasDigits F w x.2)
    (hz : ∀ x ∈ S, A.eval x.1 + B.eval x.2 = 0) :
    ∃ (c d : F[X]) (u : ℕ) (W : K[X]), (c ≠ 0 ∨ d ≠ 0) ∧
      c.natDegree ≤ u ∧ d.natDegree ≤ u ∧ PolyAdd W ∧ 0 < W.natDegree ∧
      A = W.comp (enact F T Z u (c.map (algebraMap F K))) ∧
      B = W.comp (enact F T Z u (d.map (algebraMap F K))) := by
  let h := max A.natDegree B.natDegree
  obtain ⟨P,hP,hp⟩ := polyAdd_rep hf he hq ha (show A.natDegree ≤ h from le_max_left _ _)
  obtain ⟨Q,hQ,hq'⟩ := polyAdd_rep hf he hq hb (show B.natDegree ≤ h from le_max_right _ _)
  obtain ⟨N,hN⟩ := detect_pair hf hw (ht h) hq P Q hP hQ
  obtain ⟨a,b,x,y,hx,hy,hab,ha',hb'⟩ := find_digits F hs hs' N
  have hd := hN a b (by
    rw [hp,hq',ha',hb',polyAdd_sub ha,polyAdd_sub hb,sub_add_sub_comm,hz _ hx,hz _ hy,sub_self])
  have hn : ∃ i, P i ≠ 0 ∨ Q i ≠ 0 := by
    by_contra! hn'
    have h0 (j : ℕ) := pow_ne_zero j (show p.Prime from Fact.out).ne_zero
    have h1 : A = 0 := by rw [← hp]; simp [assembleOps,hn',zero_pow (h0 _)]
    have h2 : B = 0 := by rw [← hq']; simp [assembleOps,hn',zero_pow (h0 _)]
    exact hne.elim (· h1) (· h2)
  obtain ⟨u,l,c,d,L,hu,hcd,hc,hd',_,hl,hp',hQ'⟩ := line_primitive hab hn hP hQ hd
  let W := assembleOps F T (geoOrbit (Fintype.card F) Z u) l p e L
  have hw' : PolyAdd W := assemble_polyAdd F _ _ _ _ _
  have hf1 : A = W.comp (enact F T Z u (c.map (algebraMap F K))) := by
    rw [← hp,← hu,funext hp']
    exact assemble_input hf L p hl c hc
  have hf2 : B = W.comp (enact F T Z u (d.map (algebraMap F K))) := by
    rw [← hq',← hu,funext hQ']
    exact assemble_input hf L p hl d hd'
  refine ⟨c,d,u,W,hcd,hc,hd',hw',?_,hf1,hf2⟩
  by_contra! h0
  have hw0 : W = 0 := by
    have hh := eq_C_of_natDegree_le_zero h0
    rwa [coeff_zero_eq_eval_zero,polyAdd_zero hw',map_zero] at hh
  rw [hw0,zero_comp] at hf1 hf2
  exact hne.elim (· hf1) (· hf2)

end
end LCResearch

/-
15. Algebraic independence of the two coordinates.
Hypothetical dependence bounds the number of images of the second
shifted coordinate while the first is fixed. Translating the first
coordinate by kernel elements and comparing images gives infinitely
many simultaneous translations. Their additive relation contradicts
transcendence of the polynomial combinations.
-/

namespace LCResearch
open Polynomial IntermediateField
open scoped Classical
noncomputable section
variable {K E : Type} [Field K] [Field E] [Algebra K E] {x z : E}

def pairVec {R : Type} (x y : R) : Option Unit → R :=
  fun i => i.elim y (fun _ => x)

lemma pair_independent : AlgebraicIndependent K (pairVec x z) ↔
    Transcendental K x ∧ Transcendental K⟮x⟯ z := by
  unfold pairVec
  rw [AlgebraicIndependent.option_iff,algebraicIndependent_singleton_iff (),
    Set.range_const,IntermediateField.transcendental_adjoin_iff]

lemma exchange_one (hz : Transcendental K z) (h : IsAlgebraic K⟮x⟯ z) :
    IsAlgebraic K⟮z⟯ x := by
  by_contra hn
  have ha := pair_independent.mpr ⟨hz,hn⟩
  have he : pairVec z x ∘ Equiv.swap none (some ()) = pairVec x z := by
    funext i
    rcases i with _|⟨⟩ <;> simp [pairVec]
  have hb := (algebraicIndependent_equiv (Equiv.swap none (some ()))).mpr ha
  rw [he,pair_independent] at hb
  exact hb.2 h

lemma translate_transcendental (hx : Transcendental K x) (a : K) :
    Transcendental K (x + algebraMap K E a) := by
  intro he
  apply hx
  simpa using he.sub (isAlgebraic_algebraMap (A := E) a)

lemma adjoin_translate (x : E) (a : K) : K⟮x+algebraMap K E a⟯ = K⟮x⟯ := by
  apply le_antisymm
  · exact adjoin_simple_le_iff.mpr (add_mem (mem_adjoin_simple_self K x)
      (IntermediateField.algebraMap_mem _ a))
  · apply adjoin_simple_le_iff.mpr
    simpa using sub_mem (mem_adjoin_simple_self K (x+algebraMap K E a))
      (IntermediateField.algebraMap_mem _ a)

lemma torsion_over (K E : Type) [Field K] [Field E] [Algebra K E] :
    Module.IsTorsionFree K E := inferInstance

set_option maxHeartbeats 800000 in
lemma translate_aut [IsAlgClosed E] [Algebra.IsAlgebraic K⟮x⟯ E]
    (hx : Transcendental K x) (a : K) :
    ∃ σ : E ≃ₐ[K] E, σ x = x + algebraMap K E a := by
  let z := x + algebraMap K E a
  have hz := translate_transcendental hx a
  have ts : Module.IsTorsionFree K⟮z⟯ E := torsion_over _ _
  have h1 : IsAlgClosure K⟮x⟯ E := ⟨inferInstance,inferInstance⟩
  have h2 : IsAlgClosure K⟮z⟯ E := by
    refine ⟨inferInstance,?_⟩
    dsimp [z]
    rw [adjoin_translate]
    infer_instance
  let ρ : K⟮x⟯ ≃ₐ[K] K⟮z⟯ := (RatFunc.algEquivOfTranscendental x hx).symm.trans
    (RatFunc.algEquivOfTranscendental z hz)
  let σ := IsAlgClosure.equivOfEquiv E E ρ.toRingEquiv
  have hs (c : K⟮x⟯) : σ (c : E) = (ρ c : E) :=
    IsAlgClosure.equivOfEquiv_algebraMap E E ρ.toRingEquiv c
  have hc (c : K) : σ (algebraMap K E c) = algebraMap K E c := by
    change σ (algebraMap K K⟮x⟯ c : K⟮x⟯) = _
    rw [hs,ρ.commutes]
    rfl
  refine ⟨AlgEquiv.ofRingEquiv (f := σ) hc,?_⟩
  change σ (AdjoinSimple.gen K x : K⟮x⟯) = z
  rw [hs]
  simp only [ρ,AlgEquiv.trans_apply,RatFunc.algEquivOfTranscendental_symm_gen,
    RatFunc.algEquivOfTranscendental_X]

end
end LCResearch

namespace LCResearch
open MvPolynomial Finset
open scoped Classical
noncomputable section

variable {K E I : Type} [Field K] [Field E] [Algebra K E]

lemma pull_relation {H : Set (I → K)} {P : MvPolynomial I E}
    (hp : P ≠ 0) (he : ∀ u ∈ H, eval (algebraMap K E ∘ u) P = 0) :
    ∃ Q : MvPolynomial I K, Q ≠ 0 ∧ ∀ u ∈ H, eval u Q = 0 := by
  obtain ⟨d,hd⟩ := support_nonempty.mpr hp
  have hd' := mem_support_iff.mp hd
  obtain ⟨L,hL⟩ := Module.Projective.exists_dual_eq_one K hd'
  let Q := ∑ i ∈ P.support, monomial i (L (coeff i P))
  refine ⟨Q,?_,?_⟩
  · intro hz
    have h1 : coeff d Q = 1 := by
      unfold Q
      rw [coeff_sum]
      simp [coeff_monomial,hd,hL]
    simp [hz] at h1
  intro u hu
  have h1 : eval u Q = L (eval (algebraMap K E ∘ u) P) := by
    unfold Q
    conv_rhs => rhs; rhs; rw [P.as_sum]
    rw [map_sum,map_sum,map_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [eval_monomial,eval_monomial]
    let a := i.prod fun j n => u j ^ n
    have ha : i.prod (fun j n => (algebraMap K E ∘ u) j ^ n) =
        algebraMap K E a := by simp [a,Finsupp.prod]
    rw [ha,mul_comm (coeff i P),← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
  rw [h1,he u hu,map_zero]

lemma moved_relation [Infinite E] {v : I → E} {H : Set (I → K)}
    (hv : ¬AlgebraicIndependent K v)
    (hH : ∀ u ∈ H, ∃ σ : E ≃ₐ[K] E, ∀ i, σ (v i) = v i + algebraMap K E (u i)) :
    ∃ Q : MvPolynomial I K, Q ≠ 0 ∧ ∀ u ∈ H, eval u Q = 0 := by
  rw [algebraicIndependent_iff] at hv
  push Not at hv
  obtain ⟨P,hp,hne⟩ := hv
  have hq : MvPolynomial.map (algebraMap K E) P ≠ 0 := by
    intro he
    apply hne
    apply MvPolynomial.map_injective _ (algebraMap K E).injective
    rw [he,map_zero]
  let Q := translatePoly v (MvPolynomial.map (algebraMap K E) P)
  have hq' : Q ≠ 0 := by
    intro he
    apply hq
    apply MvPolynomial.funext
    intro x
    have hh := congrArg (eval (x-v)) he
    unfold Q at hh
    rw [translate_eval,sub_add_cancel,map_zero] at hh
    exact hh.trans (map_zero _).symm
  refine pull_relation hq' ?_
  intro u hu
  obtain ⟨σ,hσ⟩ := hH u hu
  have h : algebraMap K E ∘ u + v = fun i => σ.toAlgHom (v i) := by
    funext i
    exact (add_comm _ _).trans (hσ i).symm
  unfold Q
  rw [translate_eval,h,eval_map,← aeval_def,← comp_aeval_apply,hp,map_zero]

end
end LCResearch

namespace LCResearch
open Polynomial IntermediateField
open scoped Classical
noncomputable section
variable {K E : Type} [Field K] [Field E] [Algebra K E] {x y : E}

def FibreBound (K : Type) [Field K] [Algebra K E] (x y : E) (d : ℕ) : Prop :=
  ∃ S : Finset E, S.card ≤ d ∧ ∀ σ : E ≃ₐ[K] E, σ x = x → σ y ∈ S

def Respects (K : Type) [Field K] [Algebra K E] (τ : E →+* E) : Prop :=
  ∀ a : K, ∃ b : K, τ (algebraMap K E a) = algebraMap K E b

lemma fixed_shift (τ : E →+* E) (ht : Respects K τ) (σ : E ≃ₐ[K] E) (hx : σ (τ x) = τ x)
    (u : K⟮x⟯) : σ (τ u) = τ u := by
  refine IntermediateField.adjoin_induction K
    (p := fun z _ => σ (τ z) = τ z) ?_ ?_ ?_ ?_ ?_ u.property
  · rintro z (rfl : z = x)
    exact hx
  · intro a
    obtain ⟨b,hb⟩ := ht a
    rw [hb,σ.commutes]
  · intro z v _ _ hz hv
    rw [map_add,map_add,hz,hv]
  · intro z _ hz
    rw [map_inv₀,map_inv₀,hz]
  · intro z v _ _ hz hv
    rw [map_mul,map_mul,hz,hv]

lemma fibre_uniform (h : IsAlgebraic K⟮x⟯ y) :
    ∃ d : ℕ, ∀ τ : E →+* E, Respects K τ → FibreBound K (τ x) (τ y) d := by
  obtain ⟨P,hp,hy⟩ := h
  let ι := algebraMap K⟮x⟯ E
  let Q := P.map ι
  have hq : Q ≠ 0 := Polynomial.map_ne_zero hp
  have hQ : Q.eval y = 0 := by
    rw [show Q = P.map ι from rfl, eval_map]; exact hy
  refine ⟨Q.natDegree,?_⟩
  intro τ ht
  let B := Q.map τ
  have hb : B ≠ 0 := Polynomial.map_ne_zero hq
  refine ⟨B.roots.toFinset, (Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans natDegree_map_le), ?_⟩
  intro σ hσ
  let π : E →+* E := σ.toRingEquiv.toRingHom.comp τ
  have he : τ.comp ι = π.comp ι := by
    ext1 a
    exact (fixed_shift τ ht σ hσ a).symm
  have hB : B = Q.map π := by
    unfold B Q
    rw [Polynomial.map_map,Polynomial.map_map,he]
  rw [Multiset.mem_toFinset,mem_roots hb,IsRoot,hB]
  change (Q.map π).eval (π y) = 0
  rw [eval_map_apply,hQ,map_zero]

lemma fibre_finite (h : IsAlgebraic K⟮x⟯ y) : ∃ d : ℕ, FibreBound K x y d := by
  obtain ⟨d,hd⟩ := fibre_uniform h
  exact ⟨d,hd (RingHom.id E) (fun a => ⟨a,rfl⟩)⟩

end
end LCResearch

namespace LCResearch
open Polynomial Finset
open scoped Classical
noncomputable section
variable {F K E : Type} [Field F] [Fintype F] [Field K] [Field E]
    [Algebra F K] [Algebra F E] [Algebra K E]
    {T Z : K} {w : ℕ → K} {x y : E}

omit [Algebra K E] in
lemma jump_map (F : Type) [Field F] [Fintype F] [Algebra F K] [Algebra F E]
    (ψ : K →+* E) (T Z : K) (h : ℕ) (x : K) :
    ψ (jump F T Z h x) = jump F (ψ T) (ψ Z) h (ψ x) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [jump_apply,geoOrbit,map_div₀,map_sub,map_pow,ih]

lemma basis_injective (hf : FreeParam F T Z)
    (hw : TowerRow (Fintype.card F) T (Z^Fintype.card F) w) :
    Function.Injective w := by
  intro i j he
  rcases lt_trichotomy i j with h|h|h
  · have hc := jump_vanish hf hw h
    rw [he,jump_one hf hw] at hc
    exact (one_ne_zero hc).elim
  · exact h
  · have hc := jump_vanish hf hw h
    rw [← he,jump_one hf hw] at hc
    exact (one_ne_zero hc).elim

lemma jump_aut (F : Type) [Field F] [Fintype F] [Algebra F E]
    (σ : E ≃ₐ[K] E) (T Z : K) (k : ℕ) (x : E) :
    σ (jump F (algebraMap K E T) (algebraMap K E Z) k x) =
      jump F (algebraMap K E T) (algebraMap K E Z) k (σ x) := by
  have h := jump_map F σ.toRingEquiv.toRingHom (algebraMap K E T) (algebraMap K E Z) k x
  change σ _ = jump F (σ (algebraMap K E T)) (σ (algebraMap K E Z)) k (σ x) at h
  rw [σ.commutes,σ.commutes] at h
  exact h

lemma jump_fixes (hf : FreeParam F T Z)
    (hw : TowerRow (Fintype.card F) T (Z^Fintype.card F) w)
    (σ : E ≃ₐ[K] E) {i k : ℕ} (hi : i < k)
    (hs : σ x = x + algebraMap K E (w i)) :
    σ (jump F (algebraMap K E T) (algebraMap K E Z) k x) =
      jump F (algebraMap K E T) (algebraMap K E Z) k x := by
  rw [jump_aut,hs,map_add,← jump_map F (algebraMap K E),jump_vanish hf hw hi,
    map_zero,add_zero]

lemma jump_difference [IsScalarTower F K E] (hf : FreeParam F T Z)
    (hw : TowerRow (Fintype.card F) T (Z^Fintype.card F) w)
    (σ : E ≃ₐ[K] E) {k : ℕ}
    (hs : σ (jump F (algebraMap K E T) (algebraMap K E Z) k y) =
      jump F (algebraMap K E T) (algebraMap K E Z) k y) :
    ∃ a : K, HasDigits F w a ∧ σ y = y + algebraMap K E a := by
  let π := algebraMap K E
  have hf' : FreeParam F (π T) (π Z) := by
    intro n
    unfold geoOrbit
    rw [← map_pow,← map_sub]
    exact (map_ne_zero_iff π π.injective).mpr (hf n)
  have hw' : TowerRow (Fintype.card F) (π T) (π Z^Fintype.card F) (π ∘ w) := by
    refine ⟨by simp [hw.1],fun j => ?_⟩
    simpa only [Function.comp_apply,map_sub,map_mul,map_pow] using congrArg π (hw.2 j)
  rw [jump_aut] at hs
  have hz : jump F (π T) (π Z) k (σ y - y) = 0 := by rw [map_sub,sub_eq_zero]; exact hs
  obtain ⟨d,hd⟩ := (jump_kernel hf' hw').mp hz
  refine ⟨encoded w d k,jump_hasDigits hf hw (encode_killed hf hw d k),?_⟩
  rw [add_comm,← sub_eq_iff_eq_add,hd]
  unfold encoded
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def,Algebra.smul_def,map_mul,← IsScalarTower.algebraMap_apply]
  rfl

end
end LCResearch

namespace LCResearch
open Polynomial Finset IntermediateField
open scoped Classical
noncomputable section

variable {F K E I : Type} [Field F] [Field K] [Field E] [Algebra F K] [Algebra K E]
    {w : ℕ → K} {x y : E}

def movers (F : Type) [Field F] [Algebra F K] (w : ℕ → K) (v : I → E) :
    AddSubgroup (I → K) where
  carrier := {d | (∀ i, HasDigits F w (d i)) ∧
    ∃ σ : E ≃ₐ[K] E, ∀ i, σ (v i) = v i + algebraMap K E (d i)}
  zero_mem' := by
    refine ⟨fun i => ⟨0,by simp [readF]⟩,AlgEquiv.refl,fun i => ?_⟩
    simp
  add_mem' := by
    rintro a b ⟨ha,σ,hσ⟩ ⟨hb,τ,hτ⟩
    refine ⟨?_,σ.trans τ,fun i => ?_⟩
    · intro i
      obtain ⟨c,hc⟩ := ha i
      obtain ⟨d,hd⟩ := hb i
      exact ⟨c+d,by rw [readF_add,hc,hd,Pi.add_apply]⟩
    · rw [AlgEquiv.trans_apply,hσ,map_add,τ.commutes,hτ,Pi.add_apply,map_add]
      abel
  neg_mem' := by
    rintro a ⟨ha,σ,hσ⟩
    refine ⟨?_,σ.symm,fun i => ?_⟩
    · intro i
      obtain ⟨c,hc⟩ := ha i
      refine ⟨-c,?_⟩
      rw [Pi.neg_apply,← hc,readF,Polynomial.map_neg,map_neg]; rfl
    · apply σ.injective
      rw [σ.apply_symm_apply,map_add,hσ,σ.commutes,Pi.neg_apply,map_neg,add_neg_cancel_right]

def moveSet (F : Type) [Field F] [Algebra F K] (w : ℕ → K) (x y : E) : Set (K × K) :=
  {z | pairVec z.1 z.2 ∈ movers F w (pairVec x y)}

def firstMoves (F : Type) [Field F] [Algebra F K] (w : ℕ → K) (x y : E) : Set K :=
  Prod.fst '' moveSet F w x y

lemma move_digits {z : K × K} (hz : z ∈ moveSet F w x y) :
    HasDigits F w z.1 ∧ HasDigits F w z.2 :=
  ⟨hz.1 (some ()),hz.1 none⟩

lemma move_aut {z : K × K} (hz : z ∈ moveSet F w x y) :
    ∃ σ : E ≃ₐ[K] E, σ x = x + algebraMap K E z.1 ∧ σ y = y + algebraMap K E z.2 := by
  obtain ⟨σ,hσ⟩ := hz.2
  exact ⟨σ,hσ (some ()),hσ none⟩

lemma enter_moves {a b : K} (ha : HasDigits F w a) (hb : HasDigits F w b)
    (σ : E ≃ₐ[K] E) (hx : σ x = x + algebraMap K E a) (hy : σ y = y + algebraMap K E b) :
    a ∈ firstMoves F w x y := by
  refine ⟨(a,b),?_,rfl⟩
  refine ⟨?_,σ,?_⟩
  · rintro (_|⟨⟩)
    · exact hb
    · exact ha
  · rintro (_|⟨⟩)
    · exact hy
    · exact hx

lemma move_additive [Infinite K] [Infinite E]
    (F : Type) [Field F] [Algebra F K] (w : ℕ → K)
    (hy : IsAlgebraic K⟮x⟯ y) :
    ∃ A B : K[X], PolyAdd A ∧ PolyAdd B ∧ (A ≠ 0 ∨ B ≠ 0) ∧
      ∀ z ∈ moveSet F w x y, A.eval z.1 + B.eval z.2 = 0 := by
  have hv : ¬AlgebraicIndependent K (pairVec x y) :=
    fun h => (pair_independent.mp h).2 hy
  have hm := moved_relation (H := (movers F w (pairVec x y) : Set (Option Unit → K))) hv
    (fun _ h => h.2)
  obtain ⟨A,hn,ha,hz⟩ := additive_subgroup_relation (H := movers F w (pairVec x y)) hm
  refine ⟨A (some ()),A none,ha _,ha _,?_,?_⟩
  · obtain ⟨(_|⟨⟩),h⟩ := hn
    · exact Or.inr h
    · exact Or.inl h
  · intro z h
    have he := hz (pairVec z.1 z.2) h
    rw [Fintype.sum_option] at he
    simpa [pairVec,add_comm] using he

end
end LCResearch

namespace LCResearch
open Polynomial Finset IntermediateField
open scoped Classical
noncomputable section
variable {F K E : Type} [Field F] [Fintype F] [Field K] [Field E]
    [Algebra F K] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
    {T Z : K} {w : ℕ → K} {x y : E}

lemma move_diff (hf : FreeParam F T Z)
    (hw : TowerRow (Fintype.card F) T (Z^Fintype.card F) w)
    {k i j : ℕ} (hi : i < k) (hj : j < k)
    (σ τ : E ≃ₐ[K] E) (hσ : σ x = x + algebraMap K E (w i))
    (hτ : τ x = x + algebraMap K E (w j))
    (hy : σ (jump F (algebraMap K E T) (algebraMap K E Z) k y) =
      τ (jump F (algebraMap K E T) (algebraMap K E Z) k y)) :
    w i - w j ∈ firstMoves F w x y := by
  obtain ⟨a,ha,h⟩ := jump_difference hf hw (σ.trans τ.symm) (k := k) (y := y)
    (by rw [AlgEquiv.trans_apply,hy,τ.symm_apply_apply])
  have hd := jump_hasDigits hf hw (k := k) (x := w i - w j)
    (by rw [map_sub,jump_vanish hf hw hi,jump_vanish hf hw hj,sub_zero])
  refine enter_moves hd ha (σ.trans τ.symm) ?_ h
  apply τ.injective
  rw [AlgEquiv.trans_apply,τ.apply_symm_apply,hσ,map_add,hτ,τ.commutes,map_sub]
  abel

lemma many_moves [IsAlgClosed E] [Algebra.IsAlgebraic K⟮x⟯ E]
    (hf : FreeParam F T Z)
    (hw : TowerRow (Fintype.card F) T (Z^Fintype.card F) w)
    (hx : Transcendental K x) {d : ℕ}
    (hb : ∀ k, FibreBound K (jump F (algebraMap K E T) (algebraMap K E Z) k x)
      (jump F (algebraMap K E T) (algebraMap K E Z) k y) d) :
    (firstMoves F w x y).Infinite := by
  intro hfin
  let U := hfin.toFinset
  let k := d * U.card + 1
  obtain ⟨S,hS,hb'⟩ := hb k
  choose σ hσ using fun i : ℕ => translate_aut hx (w i)
  let f (i : ℕ) := σ i (jump F (algebraMap K E T) (algebraMap K E Z) k y)
  let f' (i : Fin k) := f i.val
  have : Nonempty (Fin k) := ⟨⟨0,Nat.succ_pos _⟩⟩
  let r (a : E) := (Function.invFun f' a).val
  let g (i : ℕ) := (f i, w i - w (r (f i)))
  have ginj : Function.Injective g := by
    intro i j hij
    obtain ⟨h1,h2⟩ := Prod.mk.inj hij
    rw [h1] at h2
    exact basis_injective hf hw (sub_left_inj.mp h2)
  have gmem : Set.MapsTo g (↑(range k)) (↑(S ×ˢ U)) := by
    intro i hi
    have hi' := mem_range.mp hi
    refine mem_product.mpr ⟨hb' (σ i) (jump_fixes hf hw _ hi' (hσ i)),?_⟩
    rw [show (g i).2 = w i - w (r (f i)) from rfl]
    change _ ∈ hfin.toFinset
    rw [Set.Finite.mem_toFinset]
    refine move_diff hf hw hi' (Function.invFun f' (f i)).isLt _ _ (hσ i) (hσ _) ?_
    exact (Function.apply_invFun_apply (f := f') (a := ⟨i,hi'⟩)).symm
  have hc := Finset.card_le_card_of_injOn g gmem ginj.injOn
  rw [card_range,card_product] at hc
  exact (Nat.not_succ_le_self _) (hc.trans (Nat.mul_le_mul_right _ hS))

end
end LCResearch

namespace LCResearch
open Polynomial Finset IntermediateField
open scoped Classical
noncomputable section
variable {F K E : Type} [Field F] [Field K] [Field E]
    [Algebra F K] [Algebra K E] {T Z : K} {w : ℕ → K} {x y z : E}

lemma move_constant [Algebra.IsAlgebraic K⟮x⟯ E]
    (hm : (firstMoves F w x y).Infinite)
    (h : ∀ a ∈ moveSet F w x y, ∀ σ : E ≃ₐ[K] E, σ x = x + algebraMap K E a.1 →
      σ y = y + algebraMap K E a.2 → σ z = z) :
    IsAlgebraic K z := by
  by_contra hz
  have h1 := exchange_one (x := x) (show Transcendental K z from hz)
    (Algebra.IsAlgebraic.isAlgebraic z)
  obtain ⟨d,S,_,hS⟩ := fibre_finite h1
  let f (a : K) := x + algebraMap K E a
  have hf : Function.Injective f :=
    fun _ _ he => (algebraMap K E).injective (add_left_cancel he)
  apply hm
  apply (S.finite_toSet.preimage hf.injOn).subset
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨σ,hx,hy⟩ := move_aut ha
  change x + algebraMap K E a.1 ∈ S
  rw [← hx]
  exact hS σ (h a ha σ hx hy)

variable [Fintype F] {p e : ℕ} [Fact p.Prime] [CharP K p] [CharP E p] [Infinite K]

lemma polyAdd_aeval (p : ℕ) [Fact p.Prime] [CharP K p] [CharP E p]
    {A : K[X]} (ha : PolyAdd A) (x y : E) :
    aeval (x+y) A = aeval x A + aeval y A := by
  simp only [aeval_def,eval₂_eq_sum,Polynomial.sum_def,← Finset.sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨n,rfl⟩ := polyAdd_support p ha hj
  rw [add_pow_char_pow,mul_add]

lemma additive_fixed (p : ℕ) [Fact p.Prime] [CharP K p] [CharP E p]
    {A B : K[X]} (ha : PolyAdd A) (hb : PolyAdd B)
    (a b : K) (hz : A.eval a + B.eval b = 0)
    (σ : E ≃ₐ[K] E) (hx : σ x = x + algebraMap K E a) (hy : σ y = y + algebraMap K E b) :
    σ (aeval x A + aeval y B) = aeval x A + aeval y B := by
  rw [map_add,← aeval_algHom_apply,← aeval_algHom_apply,hx,hy,
    polyAdd_aeval p ha,polyAdd_aeval p hb,aeval_algebraMap_apply_eq_algebraMap_eval,
    aeval_algebraMap_apply_eq_algebraMap_eval,add_add_add_comm,← map_add,hz,map_zero,add_zero]

def LinearAvoidance (F : Type) [Field F] [Fintype F] [Algebra F K] (T Z : K)
    (x y : E) : Prop :=
  ∀ (c d : F[X]) (u : ℕ), (c ≠ 0 ∨ d ≠ 0) → c.natDegree ≤ u → d.natDegree ≤ u →
    Transcendental K (aeval x (enact F T Z u (c.map (algebraMap F K))) +
      aeval y (enact F T Z u (d.map (algebraMap F K))))

lemma no_many_moves [IsAlgClosed K] [Infinite E] [Algebra.IsAlgebraic K⟮x⟯ E]
    (hf : FreeParam F T Z)
    (hw : TowerRow (Fintype.card F) T (Z^Fintype.card F) w)
    (ht : ∀ h, TailIndependent (Fintype.card F) (tower (Fintype.card F) Z w h))
    (he : 0 < e) (hq : Fintype.card F = p^e)
    (hl : LinearAvoidance F T Z x y) (hm : (firstMoves F w x y).Infinite) : False := by
  have hy : IsAlgebraic K⟮x⟯ y := Algebra.IsAlgebraic.isAlgebraic _
  obtain ⟨A,B,ha,hb,hn,hz⟩ := move_additive F w hy
  have hc : IsAlgebraic K (aeval x A + aeval y B) :=
    move_constant hm fun a h σ => additive_fixed p ha hb _ _ (hz a h) σ
  have hs : (moveSet F w x y).Infinite := fun h => hm (h.image Prod.fst)
  obtain ⟨c,d,u,W,hne,h1,h2,hW,hd,hA,hB⟩ :=
    operator_factor hf hw ht he hq ha hb hn hs (fun _ h => move_digits h) hz
  rw [hA,hB,aeval_comp,aeval_comp,← polyAdd_aeval p hW] at hc
  have hw' : W ≠ 0 := fun h => by simp [h] at hd
  exact (hl c d u hne h1 h2)
    (IsAlgebraic.of_aeval W hd.ne' (mem_nonZeroDivisors_of_ne_zero
      (leadingCoeff_ne_zero.mpr hw')) hc)

end
end LCResearch

namespace LCResearch
open Polynomial IntermediateField
open scoped Classical
noncomputable section
variable {F K E : Type} [Field F] [Fintype F] [Field K] [Field E]
    [Algebra F K] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
    {T Z : K} {w : ℕ → K} {x y : E}

def OrbitCopies (F : Type) [Field F] [Fintype F] [Algebra F E] (T Z : K)
    (x y : E) : Prop :=
  ∀ k : ℕ, ∃ τ : E →+* E, Respects K τ ∧
    τ x = jump F (algebraMap K E T) (algebraMap K E Z) k x ∧
    τ y = jump F (algebraMap K E T) (algebraMap K E Z) k y

omit [Algebra F K] [IsScalarTower F K E] in
lemma orbit_fibre (ho : OrbitCopies F T Z x y) (hy : IsAlgebraic K⟮x⟯ y) :
    ∃ d : ℕ, ∀ k, FibreBound K (jump F (algebraMap K E T) (algebraMap K E Z) k x)
      (jump F (algebraMap K E T) (algebraMap K E Z) k y) d := by
  obtain ⟨d,hd⟩ := fibre_uniform hy
  refine ⟨d,fun k => ?_⟩
  obtain ⟨τ,ht,hx,hy'⟩ := ho k
  rw [← hx,← hy']
  exact hd τ ht

lemma rank_one_impossible [Infinite K] [IsAlgClosed K] [Infinite E] [IsAlgClosed E]
    [Algebra.IsAlgebraic K⟮x⟯ E] {p e : ℕ} [Fact p.Prime] [CharP K p] [CharP E p]
    (hf : FreeParam F T Z)
    (hw : TowerRow (Fintype.card F) T (Z^Fintype.card F) w)
    (ht : ∀ h, TailIndependent (Fintype.card F) (tower (Fintype.card F) Z w h))
    (he : 0 < e) (hq : Fintype.card F = p^e)
    (hx : Transcendental K x) (ho : OrbitCopies F T Z x y)
    (hl : LinearAvoidance F T Z x y) : False := by
  obtain ⟨_,hd⟩ := orbit_fibre ho (Algebra.IsAlgebraic.isAlgebraic _)
  exact no_many_moves hf hw ht he hq hl (many_moves hf hw hx hd)

end
end LCResearch

namespace LCResearch
open Polynomial IntermediateField
open scoped Classical
noncomputable section
variable {K E : Type} [Field K] [Field E] [Algebra K E] {x y : E}

lemma alg_image (τ : E →+* E) (ht : Respects K τ) (hx : τ x ∈ K⟮x⟯)
    (hy : IsAlgebraic K⟮x⟯ y) : IsAlgebraic K⟮x⟯ (τ y) := by
  have hs (a : K⟮x⟯) : τ a ∈ K⟮x⟯ := by
    refine IntermediateField.adjoin_induction K
      (p := fun z _ => τ z ∈ K⟮x⟯) ?_ ?_ ?_ ?_ ?_ a.property
    · rintro z (rfl : z = x)
      exact hx
    · intro c
      obtain ⟨b,hb⟩ := ht c
      rw [hb]; exact IntermediateField.algebraMap_mem _ _
    · intro z v _ _ hz hv
      rw [map_add]; exact add_mem hz hv
    · intro z _ hz
      rw [map_inv₀]; exact inv_mem hz
    · intro z v _ _ hz hv
      rw [map_mul]; exact mul_mem hz hv
  let f : K⟮x⟯ →+* K⟮x⟯ :=
    { toFun := fun a => ⟨τ a,hs a⟩
      map_zero' := Subtype.ext (map_zero τ)
      map_one' := Subtype.ext (map_one τ)
      map_add' := fun a b => Subtype.ext (map_add τ (a : E) (b : E))
      map_mul' := fun a b => Subtype.ext (map_mul τ (a : E) (b : E)) }
  exact hy.ringHom_of_comp_eq f τ f.injective rfl

lemma algebraic_shrink {L : IntermediateField K E} (x' : L)
    (hx : Transcendental K (x' : E))
    (hL : ∀ z : L, IsAlgebraic K⟮(x' : E)⟯ (z : E)) :
    Algebra.IsAlgebraic K⟮x'⟯ L := by
  refine ⟨fun z => ?_⟩
  by_contra he
  have hx' : Transcendental K x' := fun h => hx (h.algHom L.val)
  have hi := pair_independent.mpr ⟨hx',he⟩
  have hm := hi.map' (f := L.val) L.val.injective
  have hh : L.val ∘ pairVec x' z = pairVec (x' : E) (z : E) := by
    funext i
    rcases i with _|⟨⟩ <;> rfl
  rw [hh,pair_independent] at hm
  exact hm.2 (hL z)

def restrictMap (τ : E →+* E) (L : IntermediateField K E) (hs : ∀ a : L, τ a ∈ L) :
    L →+* L where
  toFun a := ⟨τ a,hs a⟩
  map_zero' := Subtype.ext (map_zero τ)
  map_one' := Subtype.ext (map_one τ)
  map_add' a b := Subtype.ext (map_add τ (a : E) (b : E))
  map_mul' a b := Subtype.ext (map_mul τ (a : E) (b : E))

lemma respects_restrict {τ : E →+* E} (ht : Respects K τ)
    {L : IntermediateField K E} (hs : ∀ a : L, τ a ∈ L) :
    Respects K (restrictMap τ L hs) := by
  intro c
  obtain ⟨b,hb⟩ := ht c
  exact ⟨b,Subtype.ext hb⟩

variable {F : Type} [Field F] [Fintype F] [Algebra F K] [Algebra F E]
    {T Z : K}

lemma jump_mem (F : Type) [Field F] [Fintype F] [Algebra F E]
    (x : E) (T Z : K) (k : ℕ) :
    jump F (algebraMap K E T) (algebraMap K E Z) k x ∈ K⟮x⟯ := by
  induction k with
  | zero => exact mem_adjoin_simple_self _ _
  | succ k ih =>
    rw [jump_apply,geoOrbit]
    exact div_mem (sub_mem (pow_mem ih _) ih)
      (sub_mem (pow_mem (IntermediateField.algebraMap_mem _ _) _) (IntermediateField.algebraMap_mem _ _))

omit [Algebra F K] in
lemma orbit_restrict {L : IntermediateField K E} [Algebra F L] (x' y' : L)
    (hL : ∀ z, z ∈ L ↔ IsAlgebraic K⟮(x' : E)⟯ z)
    (ho : OrbitCopies F T Z (x' : E) (y' : E)) :
    OrbitCopies F T Z x' y' := by
  intro k
  obtain ⟨τ,ht,hx,hy⟩ := ho k
  have hn : τ x' ∈ K⟮(x' : E)⟯ := by rw [hx]; exact jump_mem _ _ _ _ _
  have hs (z : L) : τ z ∈ L := (hL _).mpr (alg_image τ ht hn ((hL _).mp z.property))
  refine ⟨restrictMap τ L hs,respects_restrict ht hs,?_,?_⟩
  · apply L.val.injective
    change τ x' = L.val.toRingHom (jump F _ _ k x')
    rw [jump_map]
    exact hx
  · apply L.val.injective
    change τ y' = L.val.toRingHom (jump F _ _ k y')
    rw [jump_map]
    exact hy

omit [Algebra F E] in
lemma avoidance_restrict {L : IntermediateField K E} [Algebra F L] (x' y' : L)
    (hl : LinearAvoidance F T Z (x' : E) (y' : E)) :
    LinearAvoidance F T Z x' y' := by
  intro a b k hn ha hb he
  apply hl a b k hn ha hb
  have h := he.algHom L.val
  rw [map_add,← aeval_algHom_apply,← aeval_algHom_apply] at h
  exact h

end
end LCResearch

namespace LCResearch
open Polynomial IntermediateField
open scoped Classical
noncomputable section
variable {F K E : Type} [Field F] [Fintype F] [Field K] [Field E]
    [Algebra F K] [Algebra F E] [Algebra K E]
    {T Z : K} {w : ℕ → K} {x y : E}

lemma charP_algebra (K E : Type) [Field K] [Field E] [Algebra K E]
    (p : ℕ) [CharP K p] : CharP E p := by
  exact ⟨fun n => by rw [← map_natCast (algebraMap K E),map_eq_zero_iff _ (algebraMap K E).injective,
    CharP.cast_eq_zero_iff K p]⟩

set_option maxHeartbeats 1000000 in
lemma pair_closed [Infinite K] [IsAlgClosed K] [IsAlgClosed E]
    {p e : ℕ} [Fact p.Prime] [CharP K p]
    (hf : FreeParam F T Z)
    (hw : TowerRow (Fintype.card F) T (Z^Fintype.card F) w)
    (ht : ∀ h, TailIndependent (Fintype.card F) (tower (Fintype.card F) Z w h))
    (he : 0 < e) (hq : Fintype.card F = p^e)
    (hx : Transcendental K x) (ho : OrbitCopies F T Z x y)
    (hl : LinearAvoidance F T Z x y) : AlgebraicIndependent K (pairVec x y) := by
  refine pair_independent.mpr ⟨hx, fun hy => ?_⟩
  let L := (algebraicClosure K⟮x⟯ E).restrictScalars K
  have hL (z : E) : z ∈ L ↔ IsAlgebraic K⟮x⟯ z := mem_algebraicClosure_iff
  let x' : L := ⟨x, (hL _).mpr (isAlgebraic_algebraMap (A := E) (AdjoinSimple.gen K x))⟩
  let y' : L := ⟨y, (hL _).mpr hy⟩
  have : IsAlgClosed L := show IsAlgClosed (algebraicClosure K⟮x⟯ E) from IsAlgClosure.isAlgClosed K⟮x⟯
  have : Algebra.IsAlgebraic K⟮x'⟯ L :=
    algebraic_shrink x' hx (fun z => (hL _).mp z.property)
  let : Algebra F L := ((algebraMap K L).comp (algebraMap F K)).toAlgebra
  have : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : CharP L p := charP_algebra K L p
  have hx' : Transcendental K x' := fun h => hx (h.algHom L.val)
  exact rank_one_impossible hf hw ht he hq hx' (orbit_restrict x' y' hL ho)
    (avoidance_restrict x' y' hl)

end
end LCResearch

namespace LCResearch
open Polynomial IntermediateField
open scoped Classical
noncomputable section
variable {F K E : Type} [Field F] [Fintype F] [Field K] [Field E]
    [Algebra F K] [Algebra F E] [Algebra K E]
    {T Z : K} {w : ℕ → K} {x y : E} {q : ℕ}

lemma tail_of_map {M : Type} [NontriviallyNormedField M] [IsUltrametricDist M]
    (π : K →+* M) (hq : 1 < q) (hT : 1 < ‖π T‖) (hZ : ‖π Z‖ ≤ 1)
    (hw : TowerRow q T Z w) : TailIndependent q w := by
  have hw' : TowerRow q (π T) (π Z) (π ∘ w) := by
    refine ⟨by simp [hw.1], fun i => ?_⟩
    simpa only [Function.comp_apply,map_sub,map_pow,map_mul] using congrArg π (hw.2 i)
  intro S
  obtain ⟨N,hN⟩ := w_tail hq hT hZ hw' (S.image π)
  refine ⟨N,fun J s m d f hi hm he i hi' => ?_⟩
  have hh := hN J s m d (π ∘ f) hi (fun l hl => ⟨(hm l hl).1,(hm l hl).2.1,
    (hm l hl).2.2.1,Finset.mem_image_of_mem π (hm l hl).2.2.2⟩)
    (by simpa only [Function.comp_apply,map_sum,map_mul,map_pow,map_zero] using congrArg π he) i hi'
  exact (map_eq_zero_iff _ π.injective).mp hh

set_option maxHeartbeats 1000000 in
lemma pair_normed [Infinite K] [IsAlgClosed K] [IsAlgClosed E]
    {p e : ℕ} [Fact p.Prime] [CharP K p]
    {M : Type} [NontriviallyNormedField M] [IsUltrametricDist M]
    (π : K →+* M) (hT : 1 < ‖π T‖) (hZ : ‖π Z‖ ≤ 1)
    (he : 0 < e) (hq : Fintype.card F = p^e)
    (hx : Transcendental K x) (ho : OrbitCopies F T Z x y)
    (hl : LinearAvoidance F T Z x y) : AlgebraicIndependent K (pairVec x y) := by
  have hu : 1 < Fintype.card F := Fintype.one_lt_card
  obtain ⟨w,hw⟩ := tower_row_exists hu T (Z^Fintype.card F)
  have hz (h : ℕ) : ‖π (geoOrbit (Fintype.card F) Z (h+1))‖ ≤ 1 := by
    rw [geoOrbit,map_pow,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hZ
  have hf : FreeParam F T Z := by
    intro h hn
    specialize hz h
    rw [sub_eq_zero.mp hn] at hz
    exact hT.not_ge hz
  refine pair_closed hf hw (fun h => ?_) he hq hx ho hl
  exact tail_of_map π hu hT (hz h) (tower_isRow
    (φ := (FiniteField.frobeniusAlgHom F K).toRingHom) (fun _ => rfl) hw h)

end
end LCResearch

namespace LCResearch
open Polynomial IntermediateField
open scoped Classical
noncomputable section
variable {G K : Type} [Field G] [Field K] [Algebra G K] {T : K}

lemma infinity_simple (hT : Transcendental G T) [Algebra.IsAlgebraic G⟮T⟯ K]
    (z : G) : ∃ (M : Type) (_ : NontriviallyNormedField M), IsUltrametricDist M ∧
      ∃ π : K →+* M, 1 < ‖π T‖ ∧ ‖π (algebraMap G K z)‖ ≤ 1 := by
  let f := RatFunc.algEquivOfTranscendental T hT
  let ρ := (algebraMap G⟮T⟯ K).comp f.toRingEquiv.toRingHom
  let : Algebra (RatFunc G) K := ρ.toAlgebra
  have he : (algebraMap (RatFunc G) K).comp f.symm.toRingEquiv.toRingHom =
      (RingHom.id K).comp (algebraMap G⟮T⟯ K) := by
    ext x
    change algebraMap G⟮T⟯ K (f (f.symm x)) = _
    rw [f.apply_symm_apply]; rfl
  have : Algebra.IsAlgebraic (RatFunc G) K :=
    ⟨fun x => (Algebra.IsAlgebraic.isAlgebraic (R := G⟮T⟯) x).ringHom_of_comp_eq
      f.symm.toRingEquiv.toRingHom (RingHom.id K) f.symm.injective he⟩
  obtain ⟨M,mM,hu,_,π,hπ,hn⟩ := infty_extend G K
  have hx : algebraMap (RatFunc G) K RatFunc.X = T := by
    change (f RatFunc.X : K) = T
    exact RatFunc.algEquivOfTranscendental_X T hT
  rw [hx] at hπ
  refine ⟨M,mM,hu,π,hπ,?_⟩
  by_cases hz : z = 0
  · simp [hz]
  have hh : algebraMap (RatFunc G) K (RatFunc.C z) = algebraMap G K z := by
    exact congrArg Subtype.val (f.commutes z)
  rw [← hh,hn _ (by exact (map_ne_zero_iff _ RatFunc.C_injective).mpr hz),
    RatFunc.intDegree_C,zpow_zero]

end
end LCResearch

namespace LCResearch
open Polynomial IntermediateField
open scoped Classical
noncomputable section
variable {F K E : Type} [Field F] [Fintype F] [Field K] [Field E]
    [Algebra F K] [Algebra F E] [Algebra K E] {T Z : K} {x y : E}

omit [Algebra F K] in
lemma orbit_of_shift (τ : E →+* E) (hτ : Respects K τ)
    (hT : τ (algebraMap K E T) = algebraMap K E T)
    (hZ : τ (algebraMap K E Z) = (algebraMap K E Z)^Fintype.card F)
    (hx : τ x = jump F (algebraMap K E T) (algebraMap K E Z) 1 x)
    (hy : τ y = jump F (algebraMap K E T) (algebraMap K E Z) 1 y) : OrbitCopies F T Z x y := by
  have hind (v : E) (hv : τ v = jump F (algebraMap K E T) (algebraMap K E Z) 1 v)
      (n : ℕ) :
      τ (jump F (algebraMap K E T) (algebraMap K E Z) n v) =
      jump F (algebraMap K E T) (algebraMap K E Z) (n+1) v := by
    induction n with
    | zero => exact hv
    | succ n ih =>
      rw [jump_apply (F := F) (h := n)]
      rw [map_div₀,map_sub,map_pow,ih,map_sub,hT,geoOrbit,map_pow,hZ,← pow_mul,
        ← pow_succ',jump_apply (F := F) (h := n+1)]
      rfl
  intro k
  induction k with
  | zero => exact ⟨RingHom.id E,fun c => ⟨c,rfl⟩,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨σ,hσ,h1,h2⟩ := ih
    refine ⟨τ.comp σ,?_,?_,?_⟩
    · intro a
      obtain ⟨b,hb⟩ := hσ a
      rw [RingHom.comp_apply,hb]; exact hτ b
    · rw [RingHom.comp_apply,h1,hind x hx]
    · rw [RingHom.comp_apply,h2,hind y hy]

end
end LCResearch

namespace LCResearch
open Polynomial IntermediateField
open scoped Classical
noncomputable section

variable {F K E L : Type} [Field F] [Fintype F] [Field K] [Field E] [Field L]
    [Algebra F K] [Algebra K E] [Algebra F L] {T Z : K} {x y : E}

omit [Algebra F K] [Algebra F L] in
lemma extend_end [Algebra.IsAlgebraic K E] [IsAlgClosed L] (α : K →+* L) :
    ∃ τ : E →+* L, ∀ a : K, τ (algebraMap K E a) = α a := by
  let : Algebra K L := α.toAlgebra
  let f : E →ₐ[K] L := IsAlgClosed.lift
  exact ⟨f.toRingHom,f.commutes⟩

omit [Algebra F K] in
lemma respects_alg {τ : E →+* E} (ht : Respects K τ) :
    Respects (algebraicClosure K E) τ := by
  choose g hg using ht
  let i := algebraMap K E
  change ∀ a, τ (i a) = i (g a) at hg
  let f : K →+* K :=
    { toFun := g
      map_zero' := i.injective (by rw [← hg,map_zero,map_zero])
      map_one' := i.injective (by rw [← hg,map_one,map_one])
      map_add' := fun a b => i.injective (by rw [← hg,map_add,map_add,map_add,← hg,← hg])
      map_mul' := fun a b => i.injective (by rw [← hg,map_mul,map_mul,map_mul,← hg,← hg]) }
  intro a
  have ha := mem_algebraicClosure_iff.mp a.property
  have h := ha.ringHom_of_comp_eq f τ f.injective (RingHom.ext (fun x => (hg x).symm))
  exact ⟨⟨_,mem_algebraicClosure_iff.mpr h⟩,rfl⟩

omit [Algebra F K] [Algebra F L] in
lemma jumpPoly_map (F : Type) [Field F] [Fintype F] (f : K →+* L) (T Z : K) (h : ℕ) :
    (jumpPoly F T Z h).map f = jumpPoly F (f T) (f Z) h := by
  induction h with
  | zero => simp [jumpPoly]
  | succ n ih => simp only [jumpPoly,Polynomial.map_mul,map_C,map_inv₀,map_sub,geoOrbit,
      map_pow,Polynomial.map_sub,Polynomial.map_pow,ih]

omit [Algebra F K] [Algebra F L] in
lemma basisOp_map (F : Type) [Field F] [Fintype F] (f : K →+* L) (T Z : K) (h i : ℕ) :
    (basisOp F T Z h i).map f = basisOp F (f T) (f Z) h i := by
  induction i generalizing h with
  | zero => simp only [basisOp_zero,jumpPoly_map]
  | succ i ih => simp only [basisOp,Polynomial.map_add,Polynomial.map_mul,map_C,
      geoOrbit,map_pow,Polynomial.map_pow,ih]

omit [Algebra F K] [Algebra F L] in
lemma enact_map (F : Type) [Field F] [Fintype F] (f : K →+* L) (T Z : K) (h : ℕ)
    (c : K[X]) :
    (enact F T Z h c).map f = enact F (f T) (f Z) h (c.map f) := by
  induction c using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add,Polynomial.map_add,Polynomial.map_add,map_add,ha,hb]
  | monomial i a =>
    rw [enact_monomial, Polynomial.map_mul,map_C,basisOp_map, map_monomial,enact_monomial]

variable [Algebra K L] [Algebra L E] [IsScalarTower F K L] [IsScalarTower K L E]

lemma enact_aeval_extend (x : E) (T Z : K) (h : ℕ) (c : F[X]) :
    aeval x (enact F (algebraMap K L T) (algebraMap K L Z) h (c.map (algebraMap F L))) =
      aeval x (enact F T Z h (c.map (algebraMap F K))) := by
  rw [IsScalarTower.algebraMap_eq F K L,← Polynomial.map_map, ← enact_map,aeval_def,
    eval₂_map,← IsScalarTower.algebraMap_eq,aeval_def]

lemma avoidance_extend [Algebra.IsAlgebraic K L]
    (hl : LinearAvoidance F T Z x y) :
    LinearAvoidance F (algebraMap K L T) (algebraMap K L Z) x y := by
  intro a b k hn ha hb
  rw [enact_aeval_extend,enact_aeval_extend]
  exact (hl a b k hn ha hb).extendScalars L

end
end LCResearch

namespace LCResearch
open Polynomial IntermediateField
open scoped Classical
noncomputable section
variable {F K E : Type} [Field F] [Fintype F] [Field K] [Field E]
    [Algebra F K] [Algebra F E] [Algebra K E] {T Z : K} {x y : E}

def ParamPlace (T Z : K) : Prop :=
  ∀ (L : Type) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L],
    ∃ (M : Type) (_ : NontriviallyNormedField M), IsUltrametricDist M ∧
      ∃ π : L →+* M, 1 < ‖π (algebraMap K L T)‖ ∧ ‖π (algebraMap K L Z)‖ ≤ 1

omit [Algebra F K] [Algebra F E] in
lemma rational_place (G : Type) [Field G] (z : G) :
    ParamPlace (RatFunc.X : RatFunc G) (RatFunc.C z) := by
  intro L _ _ _
  obtain ⟨M,hM,hu,_,π,hπ,hn⟩ := infty_extend G L
  refine ⟨M,hM,hu,π,hπ,?_⟩
  by_cases hz : z = 0
  · simp [hz]
  rw [hn _ (by exact (map_ne_zero_iff _ RatFunc.C_injective).mpr hz),RatFunc.intDegree_C,zpow_zero]

set_option maxHeartbeats 900000 in
lemma pair_over_closed [IsAlgClosed E] {p e : ℕ} [Fact p.Prime] [CharP K p]
    (hv : ParamPlace T Z) (he : 0 < e) (hq : Fintype.card F = p^e)
    (hx : Transcendental K x) (ho : OrbitCopies F T Z x y)
    (hl : LinearAvoidance F T Z x y) : AlgebraicIndependent K (pairVec x y) := by
  let L := algebraicClosure K E
  let : Algebra F L := ((algebraMap K L).comp (algebraMap F K)).toAlgebra
  have : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  have : CharP L p := charP_algebra K L p
  obtain ⟨M,nM,hu,π,hT,hZ⟩ := hv L
  have ho' : OrbitCopies F (algebraMap K L T) (algebraMap K L Z) x y := by
    intro n
    obtain ⟨τ,hτ,hx',hy'⟩ := ho n
    exact ⟨τ,respects_alg hτ,hx',hy'⟩
  have hd := pair_normed π hT hZ he hq hx.algebraicClosure ho' (avoidance_extend hl)
  exact hd.restrictScalars (algebraMap K L).injective

end
end LCResearch

namespace LCResearch
open Polynomial IntermediateField
open scoped Classical
noncomputable section
variable {F K E L : Type} [Field F] [Fintype F] [Field K] [Field E] [Field L]
    [Algebra F K] [Algebra F E] [Algebra K E] {T Z : K} {x y : E}

omit [Algebra F K] in
lemma orbit_extend [Algebra K L] [Algebra F L] [Algebra E L] [IsScalarTower K E L]
    [Algebra.IsAlgebraic E L] [IsAlgClosed L] (ho : OrbitCopies F T Z x y) :
    OrbitCopies F T Z (algebraMap E L x) (algebraMap E L y) := by
  intro n
  obtain ⟨τ,hτ,hx,hy⟩ := ho n
  let i := algebraMap E L
  obtain ⟨σ,hσ⟩ := extend_end (E := L) (i.comp τ)
  have hs (a : E) : σ (i a) = i (τ a) := hσ a
  have h (a : K) : i (algebraMap K E a) = algebraMap K L a :=
    (IsScalarTower.algebraMap_apply K E L a).symm
  refine ⟨σ,?_,?_,?_⟩
  · intro a
    obtain ⟨b,hb⟩ := hτ a
    exact ⟨b,by rw [← h,hs,hb,h]⟩
  · rw [hσ,RingHom.comp_apply,hx,jump_map,h,h]
  · rw [hσ,RingHom.comp_apply,hy,jump_map,h,h]

omit [Algebra F E] in
lemma avoidance_map [Algebra K L] (i : E →ₐ[K] L) (hl : LinearAvoidance F T Z x y) :
    LinearAvoidance F T Z (i x) (i y) := by
  intro c d u hn hc hd
  rw [aeval_algHom_apply,aeval_algHom_apply,← map_add]
  exact (hl c d u hn hc hd).ringHom_of_comp_eq (RingHom.id K) i.toRingHom
    Function.surjective_id i.injective (RingHom.ext (fun a => (i.commutes a).symm))

set_option maxHeartbeats 1000000 in
lemma pair_independence {p e : ℕ} [Fact p.Prime] [CharP K p]
    (hv : ParamPlace T Z) (he : 0 < e) (hq : Fintype.card F = p^e)
    (hx : Transcendental K x) (ho : OrbitCopies F T Z x y)
    (hl : LinearAvoidance F T Z x y) : AlgebraicIndependent K (pairVec x y) := by
  let L := AlgebraicClosure E
  let i := IsScalarTower.toAlgHom K E L
  have hx' : Transcendental K (i x) := hx.ringHom_of_comp_eq (RingHom.id K)
    i.toRingHom Function.surjective_id i.injective (RingHom.ext (fun a => (i.commutes a).symm))
  have hh := pair_over_closed hv he hq hx' (orbit_extend (L := L) ho) (avoidance_map i hl)
  apply AlgebraicIndependent.of_comp i
  rw [show i ∘ pairVec x y = pairVec (i x) (i y) from by
    funext j; rcases j with _|⟨⟩ <;> rfl]
  exact hh

end
end LCResearch

/-
16. Dimension growth in actual spaces of monomials.
For r < D² and arbitrarily large Q = q^k, choose bounded B so that
dim V(DQ,B) > r dim V(Q,B+r). Iteration in the opposite direction
would contradict the independent powers of the two main coordinates.
No independence of the other coordinates is needed.
-/

namespace LCResearch
open Filter Topology Module Finset
open scoped Classical
noncomputable section

lemma scale_length (r D M : ℕ) (hd : r < D^2) :
    ∃ t : ℕ, r^t*(1+t*r)^M < (D^t)^2 := by
  have hi : ‖(r : ℝ)‖ < (D:ℝ)^2 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact_mod_cast hd
  have hi' := (isLittleO_pow_const_mul_const_pow_const_pow_of_norm_lt M hi).const_mul_left
    (((1:ℝ)+r)^M)
  obtain ⟨t,ht,ht'⟩ := ((hi'.bound (by norm_num : (0:ℝ)<1/2)).and
    (eventually_ge_atTop 1)).exists
  simp only [Real.norm_of_nonneg (show 0 ≤ ((1:ℝ)+r)^M*((t:ℝ)^M*(r:ℝ)^t) by positivity),
    Real.norm_of_nonneg (show 0 ≤ ((D:ℝ)^2)^t by positivity)] at ht
  have hd' : 0 < D := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hd
  have he : (r:ℝ)^t * (1+(t:ℝ)*r)^M < ((D:ℝ)^t)^2 := by
    have ht'' : (1:ℝ) ≤ t := by exact_mod_cast ht'
    have h0 : (0:ℝ) < ((D:ℝ)^2)^t := by positivity
    rw [← pow_mul,mul_comm t, pow_mul]
    calc
      _ ≤ (r:ℝ)^t * ((1+(r:ℝ))*t)^M := by gcongr; nlinarith
      _ = (1+(r:ℝ))^M*((t:ℝ)^M*(r:ℝ)^t) := by rw [mul_pow]; ring
      _ < _ := by linarith
  exact ⟨t,by exact_mod_cast he⟩

lemma dimension_jump {q l r M : ℕ} (hq : 1 < q) (hd : r < (q^l)^2)
    (V : ℕ → ℕ → ℕ) (hl : ∀ N, N^2 ≤ V N 1)
    (hu : ∀ N B, V N B ≤ N^2*B^M) :
    ∃ C : ℕ, ∀ k₀ : ℕ, ∃ k ≥ k₀, ∃ B ≤ C, 0 < B ∧
      r * V (q^k) (B+r) < V (q^l * q^k) B := by
  obtain ⟨t,ht⟩ := scale_length _ _ M hd
  refine ⟨1+t*r,fun k₀ => ?_⟩
  by_contra! h
  have hc : ∀ s : ℕ, ∀ a : ℕ, a+s=t →
      V ((q^l)^s*q^k₀) (1+a*r) ≤ r^s*V (q^k₀) (1+t*r) := by
    intro s
    induction s with
    | zero => intro a ha; simp [show a = t by omega]
    | succ s ih =>
      intro a ha
      have hs := h (l*s+k₀) (by omega) (1+a*r)
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : a ≤ t)) _) (by omega)
      rw [pow_add,pow_mul] at hs
      rw [pow_succ',mul_assoc,pow_succ',mul_assoc]
      rw [show 1+a*r+r = 1+(a+1)*r by ring] at hs
      exact hs.trans (Nat.mul_le_mul_left _ (ih (a+1) (by omega)))
  have h1 := hc t 0 (by omega)
  simp only [zero_mul,add_zero] at h1
  have h2 := (hl _).trans (h1.trans (Nat.mul_le_mul_left _ (hu _ _)))
  rw [mul_pow] at h2
  have hp : 0 < q := Nat.zero_lt_of_lt hq
  have h3 := Nat.mul_lt_mul_of_pos_right ht (by positivity : 0 < (q^k₀)^2)
  apply h3.not_ge
  convert h2 using 1
  ring

end
end LCResearch

namespace LCResearch
open Module Finset
open scoped Classical
noncomputable section

variable {C R A I : Type} [Field C] [CommRing R] [Algebra C R] [Fintype I]
    [CommRing A] [Algebra C A] {x y : R} {w : I → R} {Q r B N : ℕ}

def jetBox (C : Type) [Field C] [Algebra C R] (x y : R) (w : I → R) (N B : ℕ) :=
  Submodule.span C (Set.range (monFamily x y w N B))

lemma jetBox_finite (C : Type) [Field C] [Algebra C R]
    (x y : R) (w : I → R) (N B : ℕ) :
    Module.Finite C (jetBox C x y w N B) :=
  Module.Finite.span_of_finite C (Set.finite_range _)

lemma jetBox_upper (C : Type) [Field C] [Algebra C R]
    (x y : R) (w : I → R) (N B : ℕ) :
    finrank C (jetBox C x y w N B) ≤ N^2 * B^Fintype.card I := by
  have he : finrank C (jetBox C x y w N B) ≤ Fintype.card (Fin N × Fin N × (I → Fin B)) :=
    finrank_range_le_card (monFamily x y w N B)
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,sq,mul_assoc] using he

def PairPowers (C : Type) [Field C] (x y : R) [Algebra C R] : Prop :=
  ∀ N : ℕ, LinearIndependent C (fun i : Fin N × Fin N => x^i.1.val * y^i.2.val)

lemma jetBox_lower (h : PairPowers C x y) (w : I → R) (N : ℕ) :
    N^2 ≤ finrank C (jetBox C x y w N 1) := by
  have : Module.Finite C (jetBox C x y w N 1) := jetBox_finite _ _ _ _ _ _
  have hl : Submodule.span C (Set.range (fun i : Fin N × Fin N => x^i.1.val*y^i.2.val)) ≤
      jetBox C x y w N 1 := by
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    refine ⟨(i.1,i.2,fun _ => 0),?_⟩
    simp [monFamily,jetMon]
  have he : Fintype.card (Fin N × Fin N) = finrank C (Submodule.span C
      (Set.range (fun i : Fin N × Fin N => x^i.1.val*y^i.2.val))) :=
    linearIndependent_iff_card_eq_finrank_span.mp (h N)
  simpa only [← he,Fintype.card_prod,Fintype.card_fin,sq] using Submodule.finrank_mono hl

def orderSum (V : Submodule C R) (π : R →ₐ[C] A) (t : A) (r : ℕ) :
    (Fin r → V) →ₗ[C] A where
  toFun z := ∑ i, t^i.val * π (z i)
  map_add' z u := by simp [mul_add,sum_add_distrib]
  map_smul' c z := by simp [Finset.smul_sum]

lemma in_orderSum (V : Submodule C R) (π : R →ₐ[C] A) (t : A) (j : Fin r)
    {a : R} (ha : a ∈ V) :
    t^j.val * π a ∈ LinearMap.range (orderSum V π t r) := by
  refine ⟨fun i => if i = j then ⟨a,ha⟩ else 0,?_⟩
  simp [orderSum,apply_ite,Finset.sum_ite_eq']

lemma box_map (π : R →ₐ[C] A) {t : A}
    (ht : t^r = 0) (hx : Rewrites C t (π ∘ w) Q (π x)) (hy : Rewrites C t (π ∘ w) Q (π y))
    (N B : ℕ) :
    (jetBox C x y w N B).map π.toLinearMap ≤
      LinearMap.range (orderSum (jetBox C x y w Q (B+r)) π t r) := by
  rw [Submodule.map_le_iff_le_comap]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change π (monFamily x y w N B i) ∈ LinearMap.range (orderSum (jetBox C x y w Q (B+r)) π t r)
  have h1 := reduce_both (B := B) ht hx hy i.1.val i.2.1.val 0
    (fun l => (i.2.2 l).val) (fun l => (i.2.2 l).isLt)
  simp only [pow_zero,one_mul] at h1
  simp only [monFamily,jetMon,map_mul,map_pow,map_prod]
  suffices hu : Submodule.span C (Set.range (generators t (π x) (π y) (π ∘ w) r Q B)) ≤
      LinearMap.range (orderSum (jetBox C x y w Q (B+r)) π t r) from hu h1
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨j,a,b,d⟩,rfl⟩
  have hm := in_orderSum (jetBox C x y w Q (B+r)) π t j
    (a := monFamily x y w Q (B+r) (a,b,d)) (Submodule.subset_span (Set.mem_range_self _))
  simp only [generators,monFamily,jetMon,map_mul,map_prod,map_pow,mul_assoc,Function.comp_apply] at hm ⊢
  exact hm

end
end LCResearch

namespace LCResearch
open Module Finset
open scoped Classical
noncomputable section

variable {C R A I : Type} [Field C] [CommRing R] [Algebra C R] [Fintype I]
    [CommRing A] [Algebra C A] {x y : R} {w : I → R} {Q r B N : ℕ}

lemma order_dimension (V : Submodule C R) [Module.Finite C V]
    (π : R →ₐ[C] A) (t : A) (r : ℕ) :
    finrank C (LinearMap.range (orderSum V π t r)) ≤ r * finrank C V := by
  refine (orderSum V π t r).finrank_range_le.trans ?_
  rw [finrank_pi_fintype]
  simp

lemma order_vanish (π : R →ₐ[C] A) {t : A}
    (ht : t^r = 0) (hx : Rewrites C t (π ∘ w) Q (π x)) (hy : Rewrites C t (π ∘ w) Q (π y))
    (hu : r * finrank C (jetBox C x y w Q (B+r)) < finrank C (jetBox C x y w N B)) :
    ∃ z ∈ jetBox C x y w N B, z ≠ 0 ∧ π z = 0 := by
  let V := jetBox C x y w Q (B+r)
  let U := jetBox C x y w N B
  let L := orderSum V π t r
  have : Module.Finite C V := jetBox_finite _ _ _ _ _ _
  let f : U →ₗ[C] LinearMap.range L := (π.toLinearMap.comp U.subtype).codRestrict _
    (fun z => box_map π ht hx hy N B (Submodule.mem_map_of_mem z.property))
  by_contra! hn
  have hi : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr ?_
    intro z hz
    by_contra hne
    exact hn z.val z.property (fun h => hne (Subtype.ext h)) (congrArg Subtype.val hz)
  exact hu.not_ge ((LinearMap.finrank_le_finrank_of_injective hi).trans (order_dimension V π t r))

lemma flexible_interpolation {q l : ℕ} (hq : 1 < q) (hd : r < (q^l)^2)
    (h : PairPowers C x y) (w : I → R) :
    ∃ M : ℕ, ∀ k₀ : ℕ, ∃ k ≥ k₀, ∃ B ≤ M, 0 < B ∧
      ∀ (A : Type) [CommRing A] [Nontrivial A] [Algebra C A] (π : R →ₐ[C] A) (t : A),
      t^r = 0 → JetChain C t (π ∘ w) q k (π x) → JetChain C t (π ∘ w) q k (π y) →
      ∃ z ∈ jetBox C x y w (q^l * q^k) B, z ≠ 0 ∧ π z = 0 := by
  obtain ⟨M,hM⟩ := dimension_jump hq hd (fun N B => finrank C (jetBox C x y w N B))
    (jetBox_lower h w) (jetBox_upper C x y w)
  refine ⟨M,fun k₀ => ?_⟩
  obtain ⟨k,hk,B,hB,hB',he⟩ := hM k₀
  refine ⟨k,hk,B,hB,hB',?_⟩
  intro A _ _ _ π t ht hx hy
  exact order_vanish π ht (chain_rewrites hq hx) (chain_rewrites hq hy) he

end
end LCResearch

namespace LCResearch
open MvPolynomial
open scoped Classical
noncomputable section

lemma powers_of_pair {C R : Type} [Field C] [CommRing R] [Algebra C R] {x y : R}
    (hi : AlgebraicIndependent C (pairVec x y)) : PairPowers C x y := by
  intro n
  let j (i : Fin n × Fin n) : Option Unit →₀ ℕ :=
    Finsupp.single (some ()) i.1.val + Finsupp.single none i.2.val
  have hj : Function.Injective j := by
    intro i k h
    have h1 := DFunLike.congr_fun h (some ())
    have h2 := DFunLike.congr_fun h none
    simp [j] at h1 h2
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  let φ : MvPolynomial (Option Unit) C →ₐ[C] R := aeval (pairVec x y)
  have hinj : Function.Injective φ.toLinearMap := hi
  have h := ((basisMonomials (Option Unit) C).linearIndependent.comp j hj).map'
    φ.toLinearMap (LinearMap.ker_eq_bot.mpr hinj)
  have he (i : Fin n × Fin n) : φ ((basisMonomials (Option Unit) C) (j i)) =
      x^i.1.val * y^i.2.val := by
    rw [coe_basisMonomials]
    dsimp only [j]
    rw [monomial_add_single,← X_pow_eq_monomial, map_mul,map_pow,map_pow]
    simp [φ,pairVec]
  exact (show (fun i : Fin n × Fin n => φ ((basisMonomials (Option Unit) C) (j i))) =
    (fun i => x^i.1.val * y^i.2.val) from funext he) ▸
      (show LinearIndependent C
        (fun i : Fin n × Fin n => φ ((basisMonomials (Option Unit) C) (j i))) from h)

end
end LCResearch

/-
17. Realize the abstract independence hypotheses.
Use the subfield generated by the constant T and the sequence T^(q^m).
After clearing fixed denominators its coefficients have degree O(q^m).
The single-coordinate result applies to every required combination.
-/

namespace LCResearch
open Filter Polynomial
open scoped Classical
noncomputable section
variable {F L E : Type} [Field F] [Field L] [Field E]
    {q : ℕ} {π : F[X] →+* L} {σ : E →+* Germ (atTop : Filter ℕ) L}

def ShortSeq (q : ℕ) (a : ℕ → F[X]) :=
  ∃ D : ℕ, ∀ᶠ m in atTop, (a m).natDegree ≤ D * q^m

lemma short_plus {a b : ℕ → F[X]} (ha : ShortSeq q a) (hb : ShortSeq q b) :
    ShortSeq q (fun m => a m+b m) := by
  obtain ⟨d,hd⟩ := ha
  obtain ⟨e,he⟩ := hb
  refine ⟨d+e,?_⟩
  filter_upwards [hd,he] with m hm hn
  rw [add_mul]
  exact (natDegree_add_le _ _).trans (max_le (by omega) (by omega))

lemma short_times {a b : ℕ → F[X]} (ha : ShortSeq q a) (hb : ShortSeq q b) :
    ShortSeq q (fun m => a m*b m) := by
  obtain ⟨d,hd⟩ := ha
  obtain ⟨e,he⟩ := hb
  refine ⟨d+e,?_⟩
  filter_upwards [hd,he] with m hm hn
  rw [add_mul]
  exact natDegree_mul_le.trans (Nat.add_le_add hm hn)

def tinyRing (q : ℕ) (π : F[X] →+* L) (σ : E →+* Germ (atTop : Filter ℕ) L) :
    Subring E where
  carrier := {x | ∃ a : ℕ → F[X], ShortSeq q a ∧ σ x = ↑(fun m => π (a m))}
  zero_mem' := ⟨fun _ => 0,⟨0,by simp⟩,by simp; rfl⟩
  one_mem' := ⟨fun _ => 1,⟨0,by simp⟩,by simp; rfl⟩
  add_mem' := by
    rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
    refine ⟨_,short_plus ha hb,?_⟩
    simp only [map_add,hx,hy]
    rfl
  mul_mem' := by
    rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
    refine ⟨_,short_times ha hb,?_⟩
    simp only [map_mul,hx,hy]
    rfl
  neg_mem' := by
    rintro x ⟨a,⟨D,hd⟩,hx⟩
    refine ⟨fun m => -a m,⟨D,by simpa using hd⟩,?_⟩
    simp only [map_neg,hx]
    rfl

def fracSubfield (R : Subring E) : Subfield E where
  carrier := {x | ∃ d ∈ R, d ≠ 0 ∧ d*x ∈ R}
  zero_mem' := ⟨1,R.one_mem,one_ne_zero,by simp⟩
  one_mem' := ⟨1,R.one_mem,one_ne_zero,by simp⟩
  add_mem' := by
    rintro x y ⟨a,ha,ha',hx⟩ ⟨b,hb,hb',hy⟩
    refine ⟨a*b,mul_mem ha hb,mul_ne_zero ha' hb',?_⟩
    rw [mul_add,mul_right_comm, mul_assoc a b y]
    exact add_mem (mul_mem hx hb) (mul_mem ha hy)
  mul_mem' := by
    rintro x y ⟨a,ha,ha',hx⟩ ⟨b,hb,hb',hy⟩
    exact ⟨a*b,mul_mem ha hb,mul_ne_zero ha' hb',by rw [mul_mul_mul_comm]; exact mul_mem hx hy⟩
  neg_mem' := by
    rintro x ⟨a,ha,ha',hx⟩
    exact ⟨a,ha,ha',by rw [mul_neg]; exact neg_mem hx⟩
  inv_mem' := by
    rintro x ⟨a,ha,ha',hx⟩
    by_cases h : x = 0
    · exact ⟨1,R.one_mem,one_ne_zero,by simp [h]⟩
    exact ⟨a*x,hx,mul_ne_zero ha' h,by rwa [mul_inv_cancel_right₀ h]⟩

lemma mem_fracSubfield {R : Subring E} {x : E} (h : x ∈ R) :
    x ∈ fracSubfield R :=
  ⟨1,R.one_mem,one_ne_zero,by simpa using h⟩

end
end LCResearch

namespace LCResearch
open Polynomial Filter Finset
open scoped Classical
noncomputable section

variable {F K L E : Type} [Field F] [Field K] [Field L] [Field E]
    [Algebra K E] {q : ℕ} {π : F[X] →+* L} {σ : E →+* Germ (atTop : Filter ℕ) L}

lemma common_denominator {R : Subring E} {I : Type} (v : I → E)
    (hv : ∀ i, v i ∈ fracSubfield R) (s : Finset I) :
    ∃ d ∈ R, d ≠ 0 ∧ ∀ i ∈ s, d * v i ∈ R := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,R.one_mem,one_ne_zero,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨a,ha,ha',hs⟩ := ih
    obtain ⟨b,hb,hb',hi⟩ := hv i
    refine ⟨a*b,mul_mem ha hb,mul_ne_zero ha' hb',fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl | hj
    · rw [mul_assoc]; exact mul_mem ha hi
    · rw [mul_right_comm]; exact mul_mem (hs j hj) hb

lemma germ_sum {I : Type} (s : Finset I) (v : I → ℕ → L) :
    (↑(fun m => ∑ i ∈ s, v i m) : Germ atTop L) = ∑ i ∈ s, (Germ.ofFun (v i) : Germ (atTop : Filter ℕ) L) := by
  simpa only [Germ.coe_coeRingHom,Finset.sum_apply,show (fun m => ∑ i ∈ s, v i m) =
    ∑ i ∈ s, v i from by ext m; simp] using map_sum (Germ.coeRingHom (atTop : Filter ℕ)) v s

lemma trace_polynomial {x : E} {u : ℕ → L} (hx : σ x = ↑u)
    (P : K[X]) {d : E} (a : ℕ → ℕ → F[X])
    (ha : ∀ i, σ (d * algebraMap K E (P.coeff i)) = ↑(fun m => π (a i m))) :
    σ (d * aeval x P) =
      ↑(fun m => eval₂ π (u m) (∑ i ∈ range (P.natDegree+1), C (a i m) * X^i)) := by
  have hp : aeval x P =
      ∑ i ∈ range (P.natDegree+1), algebraMap K E (P.coeff i) * x^i := by
    conv_lhs => arg 2; rw [P.as_sum_range_C_mul_X_pow]
    simp
  rw [hp,mul_sum,map_sum]
  simp only [eval₂_finsetSum,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]
  rw [germ_sum _ (fun i m => π (a i m) * u m ^ i)]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,map_mul,ha,map_pow,hx]
  rfl

lemma small_transcendental {x : E} {u : ℕ → L} (hx : σ x = ↑u) (hne : x ≠ 0)
    (hk : ∀ c : K, algebraMap K E c ∈ fracSubfield (tinyRing q π σ))
    (hn : ∀ D : ℕ, ∀ᶠ m : ℕ in atTop, ∀ W : F[X][X], W.eval 0 ≠ 0 →
      (W.eval 0).natDegree ≤ D * q^m → eval₂ π (u m) W ≠ 0) :
    Transcendental K x := by
  intro he
  let P := minpoly K x
  have hi := he.isIntegral
  have h0 : P.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hi hne
  obtain ⟨d,_,hd,h⟩ := common_denominator (fun i => algebraMap K E (P.coeff i))
    (fun _ => hk _) P.support
  have h' (i : ℕ) : d * algebraMap K E (P.coeff i) ∈ tinyRing q π σ := by
    by_cases h1 : i ∈ P.support
    · exact h i h1
    · simp [notMem_support_iff.mp h1]
  have h'' (i : ℕ) : ∃ a : ℕ → F[X], ShortSeq q a ∧
      σ (d * algebraMap K E (P.coeff i)) = ↑(fun m => π (a m)) := h' i
  choose a ha ha' using h''
  obtain ⟨D,hD⟩ := ha 0
  have hv := trace_polynomial hx P a ha'
  let W (m : ℕ) : F[X][X] := ∑ i ∈ range (P.natDegree+1), C (a i m) * X^i
  have hw (m : ℕ) : (W m).eval 0 = a 0 m := by
    simp [W,eval_finsetSum,zero_pow_eq,Finset.sum_ite_eq']
  have hp : aeval x P = 0 := minpoly.aeval K x
  rw [hp,mul_zero,map_zero] at hv
  have hu : ∀ᶠ m : ℕ in atTop, eval₂ π (u m) (W m) = 0 :=
    (Germ.coe_eq (f := fun m => eval₂ π (u m) (W m)) (g := 0)).mp hv.symm
  have hz : σ (d * algebraMap K E (P.coeff 0)) = 0 := by
    rw [ha']
    apply (Germ.coe_eq (f := fun m => π (a 0 m)) (g := 0)).mpr
    filter_upwards [hu,hD,hn D] with m hm h1 h2
    have hs : (W m).eval 0 = 0 := by
      by_contra hne'
      exact h2 (W m) hne' (by rwa [hw]) hm
    rw [hw] at hs
    rw [hs,map_zero]
    rfl
  exact mul_ne_zero hd ((map_ne_zero_iff _ (algebraMap K E).injective).mpr h0)
    ((map_eq_zero_iff _ σ.injective).mp hz)

end
end LCResearch

namespace LCResearch
open Polynomial
open scoped Classical
noncomputable section

variable {F K L : Type} [Field F] [Field K] [Field L]
    [Algebra F[X] K] [IsFractionRing F[X] K] [Algebra K L] [Algebra F[X] L]
    [IsScalarTower F[X] K L] {a : L}

omit [Algebra F[X] K] [IsFractionRing F[X] K] [Algebra K L] [IsScalarTower F[X] K L] in
lemma irreducible_annihilator (h : IsAlgebraic F[X] a) :
    ∃ g : F[X][X], Irreducible g ∧ aeval a g = 0 := by
  obtain ⟨P,hp,he⟩ := h
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => contradiction
  | unit u hu => exact ((hu.map (aeval a)).ne_zero he).elim
  | mul b i hb hi ih =>
    rw [map_mul,mul_eq_zero] at he
    exact he.elim (fun h => ⟨i,hi,h⟩) (ih hb)

lemma irrational_polynomial [Algebra.IsAlgebraic K L]
    (h : a ∉ (algebraMap K L).range) :
    ∃ g : F[X][X], Irreducible g ∧ 2 ≤ g.natDegree ∧ aeval a g = 0 := by
  have ha : IsAlgebraic K a := Algebra.IsAlgebraic.isAlgebraic _
  obtain ⟨g,hg,he⟩ := irreducible_annihilator
    ((IsFractionRing.isAlgebraic_iff F[X] K L).mpr ha)
  have hv : aeval a (g.map (algebraMap F[X] K)) = 0 := by
    rw [aeval_map_algebraMap,he]
  have hn := (Polynomial.map_ne_zero_iff (IsFractionRing.injective F[X] K)).mpr hg.ne_zero
  exact ⟨g,hg,((minpoly.two_le_natDegree_iff ha.isIntegral).mpr h).trans
    ((natDegree_le_of_dvd (minpoly.dvd K a hv) hn).trans natDegree_map_le),he⟩

end
end LCResearch

namespace LCResearch
open Polynomial Filter
open scoped Classical
noncomputable section
variable {F K L : Type} [Field F] [Fintype F] [Field K] [Field L]
    [Algebra F L] {t : L}

lemma jump_car (F : Type) [Field F] [Fintype F] [Algebra F L] (t : L) (m : ℕ) (x : L) :
    jump F t t m x = car F t m x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [jump_apply,car_succ,ih]; rfl

lemma power_tower (q : ℕ) (t : L) :
    TowerRow q t (t^q) (fun i => t^i) := by
  refine ⟨pow_zero _,fun i => ?_⟩
  simp only [pow_succ',mul_pow]

variable [Algebra F K] [Algebra K L] [IsScalarTower F K L] {a : L}

lemma car_irrational (ha : a ∉ (algebraMap K L).range)
    (ht : t ∈ (algebraMap K L).range) (ho : FreeParam F t t) (n : ℕ) :
    car F t n a ≠ 0 := by
  intro he
  rw [← jump_car] at he
  obtain ⟨c,rfl⟩ := (jump_kernel ho (power_tower _ _)).mp he
  apply ha
  apply Subring.sum_mem
  intro i _
  rw [Algebra.smul_def]
  have hc : algebraMap F L (c i) ∈ (algebraMap K L).range :=
    ⟨algebraMap F K (c i), (IsScalarTower.algebraMap_apply F K L _).symm⟩
  exact mul_mem hc (pow_mem ht _)

end
end LCResearch

namespace LCResearch
open Polynomial Filter
open scoped Classical
noncomputable section
variable {F K L E C : Type} [Field F] [Fintype F] [Field K] [Field L] [Field E] [Field C]
    [Algebra F L] [Algebra F K] [Algebra K L] [IsScalarTower F K L]
    [Algebra F[X] K] [IsFractionRing F[X] K] [Algebra F[X] L] [IsScalarTower F[X] K L]
    [Algebra.IsAlgebraic K L] [Algebra C E]
    {σ : E →+* Germ (atTop : Filter ℕ) L} {x : E} {a : L}

lemma single_transcendental (ha : a ∉ (algebraMap K L).range) (h : ℕ)
    (hx : σ x = ↑(fun m => car F (algebraMap F[X] L X) (m+h) a))
    (hc : ∀ c : C, algebraMap C E c ∈ fracSubfield
      (tinyRing (Fintype.card F) (algebraMap F[X] L) σ)) : Transcendental C x := by
  let t := algebraMap F[X] L X
  have hi : Function.Injective (algebraMap F[X] L) := by
    rw [IsScalarTower.algebraMap_eq F[X] K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective F[X] K)
  have ho : FreeParam F t t := fun i =>
    long_orbit_map (F := F) (algebraMap F[X] L) hi _ _ le_rfl (Nat.succ_pos i)
  have ht : t ∈ (algebraMap K L).range := ⟨algebraMap F[X] K X,
    (IsScalarTower.algebraMap_apply F[X] K L X).symm⟩
  have hn : x ≠ 0 := by
    intro he
    rw [he,map_zero] at hx
    obtain ⟨m,hm⟩ := (Germ.coe_eq (f := fun m => car F t (m+h) a) (g := 0)).mp hx.symm |>.exists
    exact car_irrational ha ht ho _ hm
  obtain ⟨g,hg,hd,he⟩ := irrational_polynomial (F := F) ha
  apply small_transcendental hx hn hc
  intro D
  filter_upwards [(tendsto_add_atTop_nat h).eventually
    (no_small_relation (K := K) hg hd (small_estimate hg hd 1) he D)] with m hm
  intro W hw hw'
  apply hm W hw
  exact hw'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos (by omega)))

end
end LCResearch

namespace LCResearch
open Polynomial IntermediateField
open scoped Classical
noncomputable section
variable {F G K E : Type} [Field F] [Field G] [Field K] [Field E]

lemma place_equiv (f : RatFunc G ≃+* K) (z : G) :
    ParamPlace (f RatFunc.X) (f (RatFunc.C z)) := by
  intro L _ _ _
  let ρ := (algebraMap K L).comp f.toRingHom
  let : Algebra (RatFunc G) L := ρ.toAlgebra
  have he : (algebraMap (RatFunc G) L).comp f.symm.toRingHom =
      (RingHom.id L).comp (algebraMap K L) := by
    ext x
    change algebraMap K L (f (f.symm x)) = _
    rw [f.apply_symm_apply]; rfl
  have : Algebra.IsAlgebraic (RatFunc G) L :=
    ⟨fun x => (Algebra.IsAlgebraic.isAlgebraic (R := K) x).ringHom_of_comp_eq
      f.symm.toRingHom (RingHom.id L) f.symm.injective he⟩
  exact rational_place G z L

variable [Algebra G E] {T : E}

lemma simple_place (ht : Transcendental G T) (z : G) :
    ParamPlace (AdjoinSimple.gen G T) (algebraMap G G⟮T⟯ z) := by
  let f := RatFunc.algEquivOfTranscendental T ht
  have hx : f RatFunc.X = AdjoinSimple.gen G T := Subtype.ext
    (RatFunc.algEquivOfTranscendental_X T ht)
  have hz : f (RatFunc.C z) = algebraMap G G⟮T⟯ z := f.commutes z
  rw [← hx,← hz]
  exact place_equiv f.toRingEquiv z

lemma simple_mem (S : Subfield E) (hG : ∀ a : G, algebraMap G E a ∈ S)
    (hT : T ∈ S) (x : G⟮T⟯) : (x : E) ∈ S := by
  refine IntermediateField.adjoin_induction G (p := fun z _ => z ∈ S)
    (fun z hz => ?_) hG (fun _ _ _ _ => add_mem) (fun _ _ => inv_mem)
      (fun _ _ _ _ => mul_mem) x.property
  exact (show z = T from hz) ▸ hT

lemma respects_simple {τ : E →+* E} (ht : Respects G τ)
    (h : τ T ∈ G⟮T⟯) : Respects G⟮T⟯ τ := by
  intro x
  have hs (g : G) : algebraMap G E g ∈ G⟮T⟯.toSubfield.comap τ := by
    obtain ⟨b,hb⟩ := ht g
    change τ _ ∈ G⟮T⟯
    rw [hb]
    exact IntermediateField.algebraMap_mem _ _
  exact ⟨⟨_,simple_mem (T := T) (G⟮T⟯.toSubfield.comap τ) hs h x⟩,rfl⟩

end
end LCResearch

namespace LCResearch
open Polynomial IntermediateField
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] [Algebra F E] {T Z : E} {τ : E →+* E}

lemma fixed_simple (ht : τ T = T)
    (hf : ∀ a : F, τ (algebraMap F E a) = algebraMap F E a) :
    ∀ c : F⟮T⟯, τ (c : E) = c := by
  intro c
  refine IntermediateField.adjoin_induction F (p := fun z _ => τ z = z)
    ?_ hf ?_ ?_ ?_ c.property
  · rintro z (rfl : z = T)
    exact ht
  · intro a b _ _ ha hb
    rw [map_add,ha,hb]
  · intro a _ ha
    rw [map_inv₀,ha]
  · intro a b _ _ ha hb
    rw [map_mul,ha,hb]

lemma shift_transcendental {q : ℕ} (hq : 1 < q) (hz : τ Z = Z^q)
    (hf : ∀ a : F, τ (algebraMap F E a) = algebraMap F E a)
    (ht : τ T = T) (hZ : Transcendental F Z) : Transcendental F⟮T⟯ Z := by
  rintro ⟨P,hp,hz'⟩
  let ρ : E →ₐ[F⟮T⟯] E := { τ with commutes' := fixed_simple ht hf }
  have h (n : ℕ) : aeval (geoOrbit q Z n) P = 0 := by
    induction n with
    | zero => simpa [geoOrbit] using hz'
    | succ n ih =>
      have he : geoOrbit q Z (n+1) = ρ (geoOrbit q Z n) := by
        change geoOrbit q Z (n+1) = τ (geoOrbit q Z n)
        rw [geoOrbit,geoOrbit,map_pow,hz,← pow_mul,← pow_succ']
      rw [he,aeval_algHom_apply,ih,map_zero]
  have hi : Function.Injective (geoOrbit q Z) := by
    intro i j he
    have hh : (X : F[X])^(q^i) = X^(q^j) :=
      (transcendental_iff_injective.mp hZ) (by simpa [geoOrbit] using he)
    have hd := congrArg Polynomial.natDegree hh
    rw [natDegree_X_pow,natDegree_X_pow] at hd
    exact (pow_right_strictMono₀ hq).injective hd
  apply Set.infinite_range_of_injective hi
  refine (P.aroots E).toFinset.finite_toSet.subset ?_
  rintro _ ⟨n,rfl⟩
  exact Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨hp,h n⟩)

lemma order_transcendental {q : ℕ} (hq : 1 < q) (hz : τ Z = Z^q)
    (hf : ∀ a : F, τ (algebraMap F E a) = algebraMap F E a)
    (ht : τ T = T) (hT : Transcendental F T) (hZ : Transcendental F Z) :
    Transcendental F⟮Z⟯ T :=
  fun h => shift_transcendental hq hz hf ht hZ (exchange_one hT h)

end
end LCResearch

namespace LCResearch
open Polynomial IntermediateField
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] [Algebra F E] {T Z : E} {τ : E →+* E}

set_option maxHeartbeats 700000 in
lemma parameter_data {q : ℕ} (hq : 1 < q) (hz : τ Z = Z^q)
    (hf : ∀ a : F, τ (algebraMap F E a) = algebraMap F E a)
    (ht : τ T = T) (hT : Transcendental F T) (hZ : Transcendental F Z)
    (S : Subfield E) (hS : ∀ a : F, algebraMap F E a ∈ S) (hST : T ∈ S) (hSZ : Z ∈ S) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (_ : Algebra K E),
      IsScalarTower F K E ∧ Respects K τ ∧ (∀ c : K, algebraMap K E c ∈ S) ∧
      ∃ t z : K, ParamPlace t z ∧ algebraMap K E t = T ∧ algebraMap K E z = Z := by
  let G := F⟮Z⟯
  let K := G⟮T⟯
  let z : G := AdjoinSimple.gen F Z
  have h1 : Transcendental G T := order_transcendental hq hz hf ht hT hZ
  have h2 : Respects G τ := respects_simple (G := F) (T := Z)
    (fun a => ⟨a,hf a⟩) (by rw [hz]; exact pow_mem (mem_adjoin_simple_self _ _) _)
  have h3 : Respects K τ := respects_simple h2 (by rw [ht]; exact mem_adjoin_simple_self G T)
  let : Algebra F K := ((algebraMap G K).comp (algebraMap F G)).toAlgebra
  have h4 : IsScalarTower F K E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  refine ⟨K,inferInstance,inferInstance,inferInstance,h4,h3,?_,AdjoinSimple.gen G T,
    algebraMap G K z,simple_place h1 z,rfl,rfl⟩
  exact simple_mem S (G := G) (simple_mem S hS hSZ) hST

end
end LCResearch

namespace LCResearch
open Filter Polynomial Finset
open scoped Classical
noncomputable section
variable {F L E : Type} [Field F] [Fintype F] [Field L] [Field E]
    [Algebra F L] [Algebra F E] {a t : L} {x T Z : E} {σ : E →+* Germ (atTop : Filter ℕ) L}

def seqGerm {L : Type} (f : ℕ → L) : Germ (atTop : Filter ℕ) L := ↑f

lemma geom_add {q : ℕ} (t : L) (m h : ℕ) :
    geoOrbit q (geoOrbit q t m) h = geoOrbit q t (m+h) := by
  simp only [geoOrbit,pow_add,pow_mul]

omit [Field F] [Algebra F L] [Algebra F E] in
lemma geo_trace {q : ℕ} (hz : σ Z = seqGerm (geoOrbit q t)) (h : ℕ) :
    σ (geoOrbit q Z h) = seqGerm (fun m => geoOrbit q t (m+h)) := by
  rw [geoOrbit,map_pow,hz]
  apply (Germ.coe_eq (f := fun m => (geoOrbit q t m)^(q^h))
    (g := fun m => geoOrbit q t (m+h))).mpr
  exact Eventually.of_forall fun m => geom_add _ m h

omit [Field F] [Algebra F L] [Algebra F E] in
lemma free_trace (ht : σ T = seqGerm (fun _ => t))
    (hz : σ Z = seqGerm (geoOrbit (Fintype.card F) t))
    (ho : ∀ n, longOrbit F t n) : FreeParam F T Z := by
  intro h he
  have he' := congrArg σ (sub_eq_zero.mp he)
  rw [geo_trace hz,ht] at he'
  obtain ⟨m,hm⟩ := (Germ.coe_eq
    (f := fun m => geoOrbit (Fintype.card F) t (m+(h+1))) (g := fun _ => t)).mp he' |>.exists
  exact ho _ _ le_rfl (by omega) (sub_eq_zero.mpr hm)

lemma jump_trace (ht : σ T = seqGerm (fun _ => t))
    (hz : σ Z = seqGerm (geoOrbit (Fintype.card F) t))
    (ho : ∀ n, longOrbit F t n)
    (hx : σ x = seqGerm (fun m => car F t m a)) (h : ℕ) :
    σ (jump F T Z h x) = seqGerm (fun m => car F t (m+h) a) := by
  induction h with
  | zero => exact hx
  | succ h ih =>
    have hd := free_trace ht hz ho h
    apply ((isUnit_iff_ne_zero.mpr hd).map σ).mul_left_cancel
    rw [← map_mul,jump_apply,mul_div_cancel₀ _ hd,map_sub,map_pow,ih,map_sub,geo_trace hz,ht]
    apply (Germ.coe_eq
      (f := fun m => (car F t (m+h) a)^Fintype.card F - car F t (m+h) a)
      (g := fun m => (geoOrbit (Fintype.card F) t (m+(h+1)) - t) * car F t (m+(h+1)) a)).mpr
    refine Eventually.of_forall fun m => ?_
    dsimp only
    rw [← add_assoc,car_succ,geoOrbit,mul_div_cancel₀ _ (ho _ _ le_rfl (by omega))]

lemma op_trace (ht : σ T = seqGerm (fun _ => t))
    (hz : σ Z = seqGerm (geoOrbit (Fintype.card F) t))
    (ho : ∀ n, longOrbit F t n)
    (hx : σ x = seqGerm (fun m => car F t m a)) {i h : ℕ} (hi : i ≤ h) :
    σ ((basisOp F T Z h i).eval x) = seqGerm (fun m => car F t (m+h) (t^i*a)) := by
  induction i generalizing h with
  | zero => simp only [basisOp_zero,jumpPoly_eval,jump_trace ht hz ho hx,pow_zero,one_mul]
  | succ i ih =>
    cases h with
    | zero => omega
    | succ h =>
      rw [basisOp_succ,eval_add,eval_mul,eval_C,map_add,map_mul,geo_trace hz,ih (by omega),
        ih (by omega)]
      apply (Germ.coe_eq
        (f := fun m => geoOrbit (Fintype.card F) t (m+(h+1)) * car F t (m+(h+1)) (t^i*a) +
          car F t (m+h) (t^i*a))
        (g := fun m => car F t (m+(h+1)) (t^(i+1)*a))).mpr
      refine Eventually.of_forall fun m => ?_
      dsimp only
      rw [← add_assoc,pow_succ',mul_assoc,car_shift (ho _)]
      rfl

end
end LCResearch

namespace LCResearch
open Filter Polynomial Finset
open scoped Classical
noncomputable section
variable {F K L E : Type} [Field F] [Fintype F] [Field K] [Field L] [Field E]
    [Algebra F L] [Algebra F E] {a t : L} {x T Z : E} {σ : E →+* Germ (atTop : Filter ℕ) L}

lemma enact_trace (ht : σ T = seqGerm (fun _ => t))
    (hz : σ Z = seqGerm (geoOrbit (Fintype.card F) t))
    (ho : ∀ n, longOrbit F t n) (hf : ∀ c : F, σ (algebraMap F E c) =
      seqGerm (fun _ => algebraMap F L c))
    (hx : σ x = seqGerm (fun m => car F t m a)) (c : F[X]) {h : ℕ} (hd : c.natDegree ≤ h) :
    σ ((enact F T Z h (c.map (algebraMap F E))).eval x) =
      seqGerm (fun m => car F t (m+h) (aeval t c * a)) := by
  rw [enact_eval,support_map_of_injective _ (algebraMap F E).injective,map_sum]
  let v (i m : ℕ) := algebraMap F L (c.coeff i) * car F t (m+h) (t^i*a)
  have hc (m : ℕ) : car F t (m+h) (aeval t c * a) = ∑ i ∈ c.support, v i m := by
    rw [aeval_def,eval₂_eq_sum,Polynomial.sum_def,sum_mul,map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc,← Algebra.smul_def,map_smul,Algebra.smul_def]
  unfold seqGerm
  simp_rw [hc,germ_sum _ v]
  refine sum_congr rfl fun i hi => ?_
  rw [coeff_map,map_mul,hf,op_trace ht hz ho hx ((le_natDegree_of_mem_supp _ hi).trans hd)]
  rfl

variable [Algebra F K] [Algebra K E] [IsScalarTower F K E]

omit [Algebra F L] in
lemma enact_base (t z : K) (x : E) (c : F[X]) (h : ℕ) :
    aeval x (enact F t z h (c.map (algebraMap F K))) =
    (enact F (algebraMap K E t) (algebraMap K E z) h (c.map (algebraMap F E))).eval x := by
  rw [IsScalarTower.algebraMap_eq F K E,← Polynomial.map_map,← enact_map,eval_map,aeval_def]

end
end LCResearch

namespace LCResearch
open Filter Polynomial Finset
open scoped Classical
noncomputable section
variable {F L E : Type} [Field F] [Fintype F] [Field L] [Field E]
    [Algebra F L] [Algebra F E] {t : L} {x T Z : E} {σ : E →+* Germ (atTop : Filter ℕ) L}

omit [Fintype F] in
lemma trace_aeval (hf : ∀ c : F, σ (algebraMap F E c) = seqGerm (fun _ => algebraMap F L c))
    {v : ℕ → L} (hv : σ x = seqGerm v) (P : F[X]) :
    σ (aeval x P) = seqGerm (fun m => aeval (v m) P) := by
  simp only [aeval_def,eval₂_eq_sum,Polynomial.sum_def,map_sum,map_mul,map_pow,hf,hv]
  exact (germ_sum _ (fun i m => algebraMap F L (P.coeff i) * v m ^ i)).symm

lemma geo_aeval (F : Type) [Field F] [Fintype F] [Algebra F L] (t : L) (m : ℕ) (P : F[X]) :
    aeval (geoOrbit (Fintype.card F) t m) P = (aeval t P)^(Fintype.card F^m) := by
  induction m with
  | zero => simp [geoOrbit]
  | succ m ih =>
    rw [geo_pow,pow_succ,pow_mul,← ih]
    exact aeval_algHom_apply (FiniteField.frobeniusAlgHom F L) _ _

omit [Fintype F] in
lemma trace_transcendental (hf : ∀ c : F, σ (algebraMap F E c) = seqGerm (fun _ => algebraMap F L c))
    {v : ℕ → L} (hv : σ x = seqGerm v) (ht : ∀ m, Transcendental F (v m)) :
    Transcendental F x := by
  rintro ⟨P,hp,he⟩
  have h := trace_aeval hf hv P
  rw [he,map_zero] at h
  obtain ⟨m,hm⟩ := (Germ.coe_eq (f := fun m => aeval (v m) P) (g := 0)).mp h.symm |>.exists
  exact ht m ⟨P,hp,hm⟩

lemma geo_transcendental (F : Type) [Field F] [Fintype F] [Algebra F L]
    (ht : Transcendental F t) (m : ℕ) : Transcendental F (geoOrbit (Fintype.card F) t m) := by
  rintro ⟨P,hp,he⟩
  rw [geo_aeval] at he
  exact pow_ne_zero _ (fun h => ht ⟨P,hp,h⟩) he

omit [Fintype F] [Algebra F E] [Algebra F L] in
lemma short_constant {π : F[X] →+* L} {q : ℕ} (hq : 0 < q) (P : F[X])
    (h : σ x = seqGerm (fun _ => π P)) : x ∈ fracSubfield (tinyRing q π σ) := by
  apply mem_fracSubfield
  exact ⟨fun _ => P,⟨P.natDegree,Eventually.of_forall fun m =>
    Nat.le_mul_of_pos_right _ (pow_pos hq _)⟩,h⟩

omit [Fintype F] [Algebra F E] [Algebra F L] in
lemma short_geo {π : F[X] →+* L} {q : ℕ}
    (h : σ Z = seqGerm (geoOrbit q (π X))) : Z ∈ fracSubfield (tinyRing q π σ) := by
  apply mem_fracSubfield
  refine ⟨fun m => X^(q^m),⟨1,by simp⟩,?_⟩
  simp only [h,seqGerm,map_pow]
  rfl

end
end LCResearch

namespace LCResearch
open Filter Polynomial Finset
open scoped Classical
noncomputable section
variable {F K L E : Type} [Field F] [Fintype F] [Field K] [Field L] [Field E]
    [Algebra F L] [Algebra F E] {a b t : L} {x y T Z : E}
    {σ : E →+* Germ (atTop : Filter ℕ) L} {τ : E →+* E}

def Sheet (F : Type) [Field F] [Fintype F] [Algebra F L] [Algebra F E] (t : L) (T Z : E)
    (σ : E →+* Germ (atTop : Filter ℕ) L) (τ : E →+* E) : Prop :=
  (∀ c : F, σ (algebraMap F E c) = seqGerm (fun _ => algebraMap F L c)) ∧
  (∀ z : E, σ (τ z) = sequenceShift L (σ z)) ∧
  σ T = seqGerm (fun _ => t) ∧ σ Z = seqGerm (geoOrbit (Fintype.card F) t)

lemma sheet_parameters (hs : Sheet F t T Z σ τ) (ht : Transcendental F t) :
    τ T = T ∧ τ Z = Z ^ Fintype.card F ∧
    (∀ a : F, τ (algebraMap F E a) = algebraMap F E a) ∧
    Transcendental F T ∧ Transcendental F Z := by
  obtain ⟨hf,hτ,hT,hZ⟩ := hs
  refine ⟨σ.injective ?_,σ.injective ?_,fun c => σ.injective ?_,
    trace_transcendental hf hT (fun _ => ht),trace_transcendental hf hZ (geo_transcendental F ht)⟩
  · rw [hτ,hT]; rfl
  · rw [hτ,map_pow,hZ]
    apply (Germ.coe_eq
      (f := fun m => geoOrbit (Fintype.card F) t (m+1))
      (g := fun m => geoOrbit (Fintype.card F) t m ^ Fintype.card F)).mpr
    exact Eventually.of_forall (geo_pow t _)
  · rw [hτ,hf]; rfl

lemma sheet_action (hs : Sheet F t T Z σ τ) (ho : ∀ n, longOrbit F t n)
    (hx : σ x = seqGerm (fun m => car F t m a)) :
    τ x = jump F T Z 1 x := by
  apply σ.injective
  rw [hs.2.1,jump_trace hs.2.2.1 hs.2.2.2 ho hx,hx]
  rfl

lemma sheet_field {π : F[X] →+* L} (hi : Function.Injective π)
    (hc : ∀ c : F, π (C c) = algebraMap F L c)
    (hs : Sheet F (π X) T Z σ τ) :
    ∃ (D : Type) (_ : Field D) (_ : Algebra F D) (_ : Algebra D E),
      IsScalarTower F D E ∧ Respects D τ ∧
      (∀ c : D, algebraMap D E c ∈ fracSubfield (tinyRing (Fintype.card F) π σ)) ∧
      ∃ u z : D, ParamPlace u z ∧ algebraMap D E u = T ∧ algebraMap D E z = Z := by
  have h : (aeval (π X) : F[X] →ₐ[F] L).toRingHom = π := by
    ext <;> simp [hc]
  have ht : Transcendental F (π X) := transcendental_iff_injective.mpr
    (show Function.Injective (aeval (π X) : F[X] →ₐ[F] L).toRingHom from h.symm ▸ hi)
  obtain ⟨hT,hZ,hF,ha,hb⟩ := sheet_parameters hs ht
  apply parameter_data Fintype.one_lt_card hZ hF hT ha hb
  · intro c
    exact short_constant Fintype.card_pos (C c) (by simp only [hc,hs.1])
  · exact short_constant Fintype.card_pos X hs.2.2.1
  · exact short_geo hs.2.2.2

end
end LCResearch

namespace LCResearch
open Filter Polynomial Finset
open scoped Classical
noncomputable section
variable {F K L E D : Type} [Field F] [Fintype F] [Field K] [Field L] [Field E] [Field D]
    [Algebra F L] [Algebra F E] [Algebra F K] [Algebra K L] [IsScalarTower F K L]
    [Algebra F[X] K] [IsFractionRing F[X] K] [Algebra F[X] L] [IsScalarTower F[X] K L]
    [Algebra.IsAlgebraic K L] {a b : L} {x y T Z : E}
    {σ : E →+* Germ (atTop : Filter ℕ) L} {τ : E →+* E}

def RootFree (F K : Type) [Field F] [Field K] [Algebra F L] [Algebra K L]
    (t a b : L) : Prop :=
  ∀ (c d : F[X]), c ≠ 0 ∨ d ≠ 0 →
    aeval t c * a + aeval t d * b ∉ (algebraMap K L).range

lemma field_base_inj (F K L : Type) [Field F] [Field K] [Field L]
    [Algebra F[X] K] [IsFractionRing F[X] K] [Algebra K L] [Algebra F[X] L]
    [IsScalarTower F[X] K L] : Function.Injective (algebraMap F[X] L) := by
  rw [IsScalarTower.algebraMap_eq F[X] K L]
  exact (algebraMap K L).injective.comp (IsFractionRing.injective F[X] K)

set_option maxHeartbeats 1000000 in
lemma actual_pair [Algebra F D] [Algebra D E] [IsScalarTower F D E]
    {u z : D}
    (hr : RootFree F K (algebraMap F[X] L X) a b)
    (hs : Sheet F (algebraMap F[X] L X) T Z σ τ)
    (hx : σ x = seqGerm (fun m => car F (algebraMap F[X] L X) m a))
    (hy : σ y = seqGerm (fun m => car F (algebraMap F[X] L X) m b))
    (hτ : Respects D τ)
    (hd : ∀ c : D, algebraMap D E c ∈ fracSubfield
      (tinyRing (Fintype.card F) (algebraMap F[X] L) σ))
    (hv : ParamPlace u z) (hu : algebraMap D E u = T) (hz : algebraMap D E z = Z) :
    AlgebraicIndependent D (pairVec x y) := by
  let π := algebraMap F[X] L
  have ho := long_orbit_map (F := F) π (field_base_inj F K L)
  have hor : OrbitCopies F u z x y := by
    apply orbit_of_shift τ hτ
    · rw [hu]; apply σ.injective; rw [hs.2.1,hs.2.2.1]; rfl
    · rw [hz]; apply σ.injective; rw [hs.2.1,map_pow,hs.2.2.2]
      apply (Germ.coe_eq
        (f := fun m => geoOrbit (Fintype.card F) (π X) (m+1))
        (g := fun m => geoOrbit (Fintype.card F) (π X) m ^ Fintype.card F)).mpr
      exact Eventually.of_forall (geo_pow _ _)
    · rw [hu,hz]; exact sheet_action hs ho hx
    · rw [hu,hz]; exact sheet_action hs ho hy
  have hl : LinearAvoidance F u z x y := by
    intro c d h hn hc hd'
    refine single_transcendental (hr c d hn) h ?_ hd
    rw [enact_base,enact_base,hu,hz,map_add,enact_trace hs.2.2.1 hs.2.2.2 ho hs.1 hx c hc,
      enact_trace hs.2.2.1 hs.2.2.2 ho hs.1 hy d hd']
    simp only [map_add]
    rfl
  have ht : a ∉ (algebraMap K L).range := by
    simpa using hr 1 0 (.inl one_ne_zero)
  have hx' : Transcendental D x := single_transcendental ht 0 hx hd
  obtain ⟨e,hp,hq⟩ := FiniteField.card F (ringChar F)
  have : Fact (ringChar F).Prime := ⟨hp⟩
  have : CharP D (ringChar F) := charP_algebra F D _
  exact pair_independence hv e.pos hq hx' hor hl

end
end LCResearch

namespace LCResearch
open Filter Polynomial Finset
open scoped Classical
noncomputable section
variable {F L E : Type} [Field F] [Fintype F] [Field L] [Field E]
    [Algebra F L] [Algebra F E] {t : L}

def Realizes (q : ℕ) (t : L) (σ : E →+* Germ (atTop : Filter ℕ) L) : Prop :=
  (∀ (I : Type) [Fintype I] (R S : I → Option I) (X : ℕ → I → L),
    Recurrence q t R S X → ∀ i, ∃ x, σ x = seqGerm (fun m => X m i)) ∧
  (∀ (x : E) (v : ℕ → L), σ x = seqGerm v → x ≠ 0 → ∀ᶠ m in atTop, v m ≠ 0)

lemma make_sheet {A : Subring (Germ (atTop : Filter ℕ) L)}
    (h : OrbitField (Fintype.card F) t A) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (T Z : E)
      (σ : E →+* Germ (atTop : Filter ℕ) L) (τ : E →+* E),
      Sheet F t T Z σ τ ∧ Realizes (Fintype.card F) t σ := by
  let E := ↥A
  let : Field E := h.1.toField
  let σ : E →+* Germ (atTop : Filter ℕ) L := A.subtype
  let τ : E →+* E := ((sequenceShift L).comp σ).codRestrict A (fun x => h.2.1 _ x.property)
  let c : F →+* E :=
    { toFun a := ⟨_,h.2.2.1 (algebraMap F L a)⟩
      map_zero' := by apply Subtype.ext; simp only [map_zero]; rfl
      map_one' := by apply Subtype.ext; simp only [map_one]; rfl
      map_add' a b := by apply Subtype.ext; simp only [map_add]; rfl
      map_mul' a b := by apply Subtype.ext; simp only [map_mul]; rfl }
  let : Algebra F E := c.toAlgebra
  let T : E := ⟨_,h.2.2.1 t⟩
  let Z : E := ⟨_,h.2.2.2.1⟩
  refine ⟨E,inferInstance,inferInstance,T,Z,σ,τ,⟨fun _ => rfl,fun _ => rfl,rfl,rfl⟩,?_,?_⟩
  · intro I _ R S X hX i
    exact ⟨⟨_,h.2.2.2.2 I R S X hX i⟩,rfl⟩
  · intro x v hv hx
    have hm : seqGerm v ∈ A := hv ▸ x.property
    exact orbit_nonzero h.1 hm (fun he => hx (Subtype.ext (hv.trans he)))

omit [Algebra F E] in
lemma car_in_sheet {σ : E →+* Germ (atTop : Filter ℕ) L}
    (hr : Realizes (Fintype.card F) t σ) (ho : ∀ n, longOrbit F t n) (a : L) :
    ∃ x : E, σ x = seqGerm (fun m => car F t m a) := by
  let f (m : ℕ) (_ : Unit) := car F t m a
  have h : Recurrence (Fintype.card F) t (fun _ => some ()) (fun _ => none) f := by
    refine Eventually.of_forall fun m _ => ?_
    simp only [f,coord,geoOrbit,Option.elim_some,Option.elim_none,add_zero]
    rw [car_succ,mul_div_cancel₀ _ (ho _ _ le_rfl (by omega))]
  exact hr.1 _ _ _ _ h ()

end
end LCResearch

namespace LCResearch
open Filter Polynomial
open scoped Classical
noncomputable section

variable {F K L : Type} [Field F] [Fintype F] [Field K] [Field L]
    [Algebra F L] [Algebra F K] [Algebra K L] [IsScalarTower F K L]
    [Algebra F[X] K] [IsFractionRing F[X] K] [Algebra F[X] L] [IsScalarTower F[X] K L]
    [Algebra.IsAlgebraic K L] {a b : L}

def PairField (F : Type) [Field F] [Fintype F] [Algebra F L] (π : F[X] →+* L) (a b : L) :=
  ∃ (E : Type) (_ : Field E) (D : Type) (_ : Field D) (_ : Algebra D E)
    (σ : E →+* Germ (atTop : Filter ℕ) L) (t z : D) (x y : E),
    Realizes (Fintype.card F) (π X) σ ∧
    σ (algebraMap D E t) = seqGerm (fun _ => π X) ∧
    σ (algebraMap D E z) = seqGerm (geoOrbit (Fintype.card F) (π X)) ∧
    (∀ c : D, algebraMap D E c ∈ fracSubfield (tinyRing (Fintype.card F) π σ)) ∧
    σ x = seqGerm (fun m => car F (π X) m a) ∧
    σ y = seqGerm (fun m => car F (π X) m b) ∧
    AlgebraicIndependent D (pairVec x y)

set_option maxHeartbeats 1400000 in
lemma pair_field (hr : RootFree F K (algebraMap F[X] L X) a b)
    (hc : ∀ c : F, algebraMap F[X] L (C c) = algebraMap F L c)
    (ha : ∃ A, OrbitField (Fintype.card F) (algebraMap F[X] L X) A) :
    PairField F (algebraMap F[X] L) a b := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨E,hE,hFE,T,Z,σ,τ,hs,he⟩ := make_sheet (F := F) hA
  have hi := field_base_inj F K L
  obtain ⟨D,hD,hFD,hDE,htr,hτ,hd,u,z,hv,hu,hz⟩ := sheet_field hi hc hs
  have ho := long_orbit_map (F := F) _ hi
  obtain ⟨x,hx⟩ := car_in_sheet he ho a
  obtain ⟨y,hy⟩ := car_in_sheet he ho b
  exact ⟨E,hE,D,hD,hDE,σ,u,z,x,y,he,by rw [hu]; exact hs.2.2.1,
    by rw [hz]; exact hs.2.2.2,hd,hx,hy,actual_pair hr hs hx hy hτ hd hv hu hz⟩

end
end LCResearch

namespace LCResearch
open Filter Polynomial
open scoped Classical
noncomputable section

lemma carlitz_pair {F L : Type} [Field F] [Fintype F] [Field L]
    [Algebra F L] [Algebra (RatFunc F) L] [IsScalarTower F (RatFunc F) L]
    [Algebra F[X] L] [IsScalarTower F[X] (RatFunc F) L]
    [Algebra.IsAlgebraic (RatFunc F) L] {a b : L}
    (hr : RootFree F (RatFunc F) (algebraMap F[X] L X) a b) :
    PairField F (algebraMap F[X] L) a b := by
  apply pair_field hr
  · intro c
    rw [IsScalarTower.algebraMap_apply F[X] (RatFunc F) L,IsScalarTower.algebraMap_apply F (RatFunc F) L]
    simp [RatFunc.algebraMap_C]
  · rw [IsScalarTower.algebraMap_apply F[X] (RatFunc F) L,RatFunc.algebraMap_X]
    exact has_orbit_field F L

end
end LCResearch

/-
18. Higher multiplicities in arbitrary characteristic.
Choose u with u^(q^d) = T once. For r = q^j lift a root a to a polynomial
with constant term a that takes r-th power values at v^r-u. Iterate a
polynomial version of the Carlitz recurrence. Only coefficients below r
enter the interpolation.
-/

namespace LCResearch
open Filter Polynomial Module
open scoped Classical
noncomputable section

variable {F K L : Type} [Field F] [Fintype F] [Field K] [Field L] [Algebra F L]

def qrHom (F : Type) [Field F] [Fintype F] (R : Type) [CommRing R] [Algebra F R] (i : ℕ) :
    R →+* R := ((FiniteField.frobeniusAlgHom F R).toRingHom) ^ i

lemma qrHom_apply (F : Type) [Field F] [Fintype F] {R : Type} [CommRing R] [Algebra F R]
    (i : ℕ) (x : R) : qrHom F R i x = x ^ (Fintype.card F ^ i) := by
  induction i with
  | zero => simp [qrHom]
  | succ i ih =>
    rw [pow_succ, pow_mul, ← ih]
    unfold qrHom
    rw [pow_succ']
    rfl

lemma qr_sub (F : Type) [Field F] [Fintype F] {R : Type} [CommRing R] [Algebra F R]
    (i : ℕ) (x y : R) : (x-y)^(Fintype.card F^i) = x^(Fintype.card F^i)-y^(Fintype.card F^i) := by
  simp only [← qrHom_apply F, map_sub]

lemma qr_add (F : Type) [Field F] [Fintype F] {R : Type} [CommRing R] [Algebra F R]
    (i : ℕ) (x y : R) : (x+y)^(Fintype.card F^i) = x^(Fintype.card F^i)+y^(Fintype.card F^i) := by
  simp only [← qrHom_apply F, map_add]

lemma qr_constant (c : F) (i : ℕ) :
    algebraMap F L c ^ (Fintype.card F ^ i) = algebraMap F L c := by
  rw [← map_pow]
  congr 1
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ,pow_mul,ih,FiniteField.pow_card]

variable [Algebra K L] [FiniteDimensional K L]

omit [FiniteDimensional K L] in
lemma descend_frob (F : Type) [Field F] [Fintype F] [Algebra F L]
    {a b : L} (ha : a ∈ Algebra.adjoin K {b}) :
    a ^ Fintype.card F ∈ Algebra.adjoin K {b ^ Fintype.card F} := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl : x = b := hx
    exact Algebra.subset_adjoin (Set.mem_singleton _)
  | algebraMap c => rw [← map_pow]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy =>
    rw [show (x+y)^Fintype.card F = x^Fintype.card F + y^Fintype.card F from map_add (FiniteField.frobeniusAlgHom F L) x y]
    exact add_mem hx hy
  | mul x y _ _ hx hy => rw [mul_pow]; exact mul_mem hx hy

lemma power_stable (F : Type) [Field F] [Fintype F] [Algebra F L]
    (a : L) {d : ℕ} (hd : finrank K (Algebra.adjoin K {a}) ≤ d) (j : ℕ) :
    a^(Fintype.card F^d) ∈ Algebra.adjoin K {(a^(Fintype.card F^j))^(Fintype.card F^d)} := by
  let q := Fintype.card F
  let U (i : ℕ) := Algebra.adjoin K {a^(q^i)}
  have hle (i : ℕ) : U (i+1) ≤ U i := by
    apply Algebra.adjoin_le
    rintro _ ⟨⟩
    rw [pow_succ,pow_mul]
    exact pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) _
  have step : ∃ i ≤ d, U (i+1) = U i := by
    by_contra! hn
    have down (i : ℕ) (hi : i ≤ d+1) : finrank K (U i) + i ≤ d := by
      induction i with
      | zero => rw [Nat.add_zero,show U 0 = Algebra.adjoin K {a} by simp [U]]; exact hd
      | succ i ih =>
        have hlt : finrank K (U (i+1)) < finrank K (U i) :=
          lt_of_not_ge (fun h => hn i (by omega) (Subalgebra.eq_of_le_of_finrank_le (hle i) h))
        specialize ih (by omega)
        omega
    have := down (d+1) le_rfl
    omega
  obtain ⟨i,hi,he⟩ := step
  have all (n : ℕ) (hn : i ≤ n) : U (n+1) = U n := by
    induction n, hn using Nat.le_induction with
    | base => exact he
    | succ n hn ih =>
      apply le_antisymm (hle _)
      apply Algebra.adjoin_le
      rintro _ ⟨⟩
      have h : a^(q^n) ∈ U (n+1) := ih.symm ▸ Algebra.subset_adjoin (Set.mem_singleton _)
      have h' := descend_frob F h
      change a^(q^(n+1)) ∈ U (n+1+1)
      simpa only [U,q,pow_succ,pow_mul] using h'
  have hEq : U (d+j) = U d := by
    induction j with
    | zero => rfl
    | succ j ih => rw [← Nat.add_assoc,all (d+j) (by omega),ih]
  rw [← pow_mul,mul_comm (Fintype.card F^j),← pow_add]
  change _ ∈ U (d+j)
  rw [hEq]
  exact Algebra.subset_adjoin (Set.mem_singleton _)

end
end LCResearch

namespace LCResearch
open Filter Polynomial Module
open scoped Classical
noncomputable section

variable {F K L : Type} [Field F] [Fintype F] [Field K] [Field L] [Algebra F L]
    {u a b : L} {j e : ℕ}

def LiftableAt (F : Type) [Field F] [Fintype F] (u : L) (j : ℕ) (a : L) :=
  ∃ P : L[X], P.eval 0 = a ∧ ∀ v : L, ∃ w : L,
    P.eval (v^(Fintype.card F^j) - u) = w^(Fintype.card F^j)

lemma lift_pow (F : Type) [Field F] [Fintype F] (u a : L) (j : ℕ) :
    LiftableAt F u j (a^(Fintype.card F^j)) :=
  ⟨C _,eval_C, fun _ => ⟨a,eval_C⟩⟩

lemma lift_u (F : Type) [Field F] [Fintype F] (u : L) (j : ℕ) :
    LiftableAt F u j u :=
  ⟨C u + X,by simp,fun v => ⟨v,by simp⟩⟩

lemma LiftableAt.add (ha : LiftableAt F u j a) (hb : LiftableAt F u j b) :
    LiftableAt F u j (a+b) := by
  obtain ⟨P,hP,h₁⟩ := ha
  obtain ⟨Q,hQ,h₂⟩ := hb
  refine ⟨P+Q,by rw [eval_add,hP,hQ],fun v => ?_⟩
  obtain ⟨x,hx⟩ := h₁ v
  obtain ⟨y,hy⟩ := h₂ v
  exact ⟨x+y,by rw [eval_add,hx,hy,qr_add F]⟩

omit [Algebra F L] in
lemma LiftableAt.mul (ha : LiftableAt F u j a) (hb : LiftableAt F u j b) :
    LiftableAt F u j (a*b) := by
  obtain ⟨P,hP,h₁⟩ := ha
  obtain ⟨Q,hQ,h₂⟩ := hb
  refine ⟨P*Q,by rw [eval_mul,hP,hQ],fun v => ?_⟩
  obtain ⟨x,hx⟩ := h₁ v
  obtain ⟨y,hy⟩ := h₂ v
  exact ⟨x*y,by rw [eval_mul,hx,hy,mul_pow]⟩

omit [Algebra F L] in
lemma LiftableAt.inv (ha : LiftableAt F u j a) : LiftableAt F u j a⁻¹ := by
  obtain ⟨P,hP,h₁⟩ := ha
  let r := Fintype.card F^j
  have hr : 0 < r := by unfold r; positivity
  refine ⟨P^(r-1)*C ((a⁻¹)^r),?_,fun v => ?_⟩
  · rw [eval_mul,eval_pow,hP,eval_C,show (a⁻¹)^r = (a⁻¹)^(r-1)*a⁻¹ by
      rw [← pow_succ,Nat.sub_add_cancel hr],← mul_assoc,← mul_pow]
    by_cases h : a = 0
    · simp [h]
    rw [mul_inv_cancel₀ h,one_pow,one_mul]
  obtain ⟨x,hx⟩ := h₁ v
  refine ⟨x^(r-1)*a⁻¹,?_⟩
  rw [eval_mul,eval_pow,hx,eval_C,mul_pow,← pow_mul,← pow_mul, mul_comm _ (r-1)]

lemma lifted_polynomial (u : L) (j e : ℕ) (p : F[X]) :
    ∃ z : L, z^(Fintype.card F^e) = aeval (u^(Fintype.card F^e)) p ∧ LiftableAt F u j z := by
  induction p using Polynomial.induction_on with
  | C c =>
    exact ⟨algebraMap F L c, by rw [aeval_C,qr_constant],
      by simpa only [qr_constant] using lift_pow F u (algebraMap F L c) j⟩
  | add p t hp ht =>
    obtain ⟨x,hx,hxl⟩ := hp
    obtain ⟨y,hy,hyl⟩ := ht
    exact ⟨x+y,by rw [qr_add F,hx,hy,map_add],hxl.add hyl⟩
  | monomial n c hn =>
    obtain ⟨x,hx,hxl⟩ := hn
    exact ⟨x*u,by rw [mul_pow,hx,pow_succ,← mul_assoc,map_mul _ (_ * _) X,aeval_X],hxl.mul (lift_u F _ _)⟩

lemma lift_root [Algebra F[X] K] [IsFractionRing F[X] K] [Algebra K L]
    [Algebra F[X] L] [IsScalarTower F[X] K L] [FiniteDimensional K L]
    (hc : ∀ p : F[X], aeval (algebraMap F[X] L X) p = algebraMap F[X] L p)
    (hu : u^(Fintype.card F^e) = algebraMap F[X] L X)
    (hd : finrank K (Algebra.adjoin K {a}) ≤ e) (j : ℕ) :
    LiftableAt F u j a := by
  let s := Fintype.card F^e
  have all (x : L) (hx : x ∈ Algebra.adjoin K {(a^(Fintype.card F^j))^s}) :
      ∃ z : L, z^s = x ∧ LiftableAt F u j z := by
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      obtain rfl : y = (a^(Fintype.card F^j))^s := hy
      exact ⟨_,rfl,lift_pow F u a j⟩
    | algebraMap c =>
      obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective F[X] c
      obtain ⟨x,hx,hxl⟩ := lifted_polynomial u j e p
      obtain ⟨y,hy,hyl⟩ := lifted_polynomial u j e q
      refine ⟨x*y⁻¹,?_,hxl.mul hyl.inv⟩
      unfold s
      rw [mul_pow,inv_pow,hx,hy,hu,hc,hc,map_div₀,← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply,div_eq_mul_inv]
    | add x y _ _ hx hy =>
      obtain ⟨v,rfl,hv⟩ := hx
      obtain ⟨w,rfl,hw⟩ := hy
      exact ⟨v+w,qr_add F _ _ _,hv.add hw⟩
    | mul x y _ _ hx hy =>
      obtain ⟨v,rfl,hv⟩ := hx
      obtain ⟨w,rfl,hw⟩ := hy
      exact ⟨v*w,mul_pow _ _ _,hv.mul hw⟩
  obtain ⟨z,hz,hl⟩ := all _ (power_stable F a hd j)
  have he : z = a := (qrHom F L e).injective (by rw [qrHom_apply,qrHom_apply]; exact hz)
  rwa [← he]

end
end LCResearch

namespace LCResearch
open Filter Polynomial Module
open scoped Classical
noncomputable section

variable (F : Type) [Field F] [Fintype F] {L : Type} [Field L]

def gapD (t : L) (n : ℕ) := t^(Fintype.card F^(n+1)) - t

def curveD (t : L) (e n : ℕ) : L[X] :=
  C (gapD F t n) + X^(Fintype.card F^e * Fintype.card F^(n+1)) - X^(Fintype.card F^e)

def flat (t : L) (e j : ℕ) (P : L[X]) : ℕ → L[X]
  | 0 => P
  | n+1 => (flat t e j P n ^ Fintype.card F - flat t e j P n) *
      curveD F t e n ^ (Fintype.card F^j - 1) * C ((gapD F t n)⁻¹ ^ (Fintype.card F^j))

omit [Field F] in
lemma flat_step (t : L) (e j : ℕ) (P : L[X]) (n : ℕ) :
    flat F t e j P (n+1) = (flat F t e j P n ^ Fintype.card F - flat F t e j P n) *
      curveD F t e n ^ (Fintype.card F^j - 1) * C ((gapD F t n)⁻¹ ^ (Fintype.card F^j)) := rfl

lemma curveD_zero (t : L) (e n : ℕ) : (curveD F t e n).eval 0 = gapD F t n := by
  have hq : 0 < Fintype.card F := Fintype.card_pos
  simp [curveD,zero_pow (by positivity : Fintype.card F ^ e ≠ 0),
    zero_pow (by positivity : Fintype.card F ^ e * Fintype.card F ^ (n+1) ≠ 0)]

variable {F} [Algebra F L] {t a u : L} {P : L[X]} {j e : ℕ}

lemma flat_zero (ho : ∀ n, longOrbit F t n) (hP : P.eval 0 = a) (e j n : ℕ) :
    (flat F t e j P n).eval 0 = car F t n a := by
  induction n with
  | zero => exact hP
  | succ n ih =>
    have hd : gapD F t n ≠ 0 := ho _ _ le_rfl (Nat.succ_pos n)
    have hr : 0 < Fintype.card F^j := by positivity
    rw [flat_step,eval_mul,eval_mul,eval_sub,eval_pow,ih,eval_pow,curveD_zero,
      eval_C,car_succ,div_eq_mul_inv, mul_assoc, inv_pow]
    change _ * (_ * (gapD F t n ^ _)⁻¹) = _ * (gapD F t n)⁻¹
    congr 1
    rw [← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ hd),show (gapD F t n)^(Fintype.card F^j) =
      (gapD F t n)*(gapD F t n)^(Fintype.card F^j-1) by rw [← pow_succ',Nat.sub_add_cancel hr],
      inv_mul_cancel_left₀ hd]

lemma curveD_at (hu : u^(Fintype.card F^e) = t) (v : L) (j n : ℕ) :
    (curveD F t e n).eval (v^(Fintype.card F^j) - u) =
      gapD F (v^(Fintype.card F^e)) n ^ (Fintype.card F^j) := by
  rw [curveD,eval_sub,eval_add,eval_C,eval_pow,eval_X,eval_pow,eval_X,pow_mul,
    qr_sub F,hu,qr_sub F]
  unfold gapD
  have swap (x : L) (i k : ℕ) : (x^i)^k = (x^k)^i := by
    rw [← pow_mul,← pow_mul,mul_comm]
  rw [qr_sub F,swap v (Fintype.card F^j),swap (v^(Fintype.card F^e)) (Fintype.card F^j)]
  ring

lemma flat_power (hu : u^(Fintype.card F^e) = t)
    (hP : ∀ v : L, ∃ w : L, P.eval (v^(Fintype.card F^j)-u) = w^(Fintype.card F^j))
    (v : L) (n : ℕ) : ∃ w : L,
    (flat F t e j P n).eval (v^(Fintype.card F^j)-u) = w^(Fintype.card F^j) := by
  induction n with
  | zero => exact hP v
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih
    let r := Fintype.card F^j
    refine ⟨(x^Fintype.card F - x)*gapD F (v^(Fintype.card F^e)) n^(r-1) * (gapD F t n)⁻¹,?_⟩
    rw [flat_step,eval_mul,eval_mul,eval_sub,eval_pow,hx,eval_pow,curveD_at hu,eval_C,
      mul_pow,mul_pow,qr_sub F]
    simp only [r,← pow_mul]
    rw [mul_comm (Fintype.card F^j) (Fintype.card F),mul_comm (Fintype.card F^j) (_-1)]

end
end LCResearch

namespace LCResearch
open Filter Polynomial Module
open scoped Classical
noncomputable section

variable (F : Type) [Field F] [Fintype F] {L : Type} [Field L] [Algebra F L]

lemma coeff_q_power (P : L[X]) (i : ℕ) :
    (P^Fintype.card F).coeff i =
      if Fintype.card F ∣ i then (P.coeff (i/Fintype.card F))^Fintype.card F else 0 := by
  have he : (expand L (Fintype.card F) P).map (FiniteField.frobeniusAlgHom F L).toRingHom =
      P^Fintype.card F := by
    induction P using Polynomial.induction_on' with
    | add x y hx hy =>
      rw [map_add,Polynomial.map_add,hx,hy]
      exact (map_add (FiniteField.frobeniusAlgHom F L[X]) x y).symm
    | monomial n c =>
      rw [expand_monomial,map_monomial,← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial,
        mul_pow,← C.map_pow]
      change C (c ^ Fintype.card F) * _ = _
      rw [← pow_mul,mul_comm n]
  rw [← he,coeff_map,coeff_expand Fintype.card_pos]
  split
  · rfl
  · rw [map_zero]

variable {F} {t : L} {e j n i : ℕ}

lemma flat_identity (hd : gapD F t n ≠ 0) (e j : ℕ) (P : L[X]) :
    curveD F t e n * flat F t e j P (n+1) =
      (flat F t e j P n ^ Fintype.card F - flat F t e j P n) +
      (curveD F t e n - C (gapD F t n))^(Fintype.card F^j) *
        ((flat F t e j P n ^ Fintype.card F - flat F t e j P n) *
          C ((gapD F t n)⁻¹ ^ (Fintype.card F^j))) := by
  have hr : 0 < Fintype.card F^j := by positivity
  have hu : C (gapD F t n) ^ (Fintype.card F^j) *
      C ((gapD F t n)⁻¹ ^ (Fintype.card F^j)) = (1 : L[X]) := by
    rw [← C.map_pow,← C.map_mul,← mul_pow,mul_inv_cancel₀ hd,one_pow,C_1]
  rw [flat_step, qr_sub F]
  generalize flat F t e j P n ^ Fintype.card F - flat F t e j P n = Y
  generalize curveD F t e n = D
  rw [show D * (Y * D ^ (Fintype.card F^j-1) * C ((gapD F t n)⁻¹ ^ (Fintype.card F^j))) =
    D^(Fintype.card F^j) * (Y * C ((gapD F t n)⁻¹ ^ (Fintype.card F^j))) by
      rw [← Nat.sub_add_cancel hr, pow_succ D]
      simp only [Nat.sub_add_cancel hr]
      ring]
  rw [sub_mul, mul_left_comm (C _ ^ _), hu, mul_one, add_sub_cancel]

lemma flat_low (hd : gapD F t n ≠ 0) (P : L[X]) (hi : i < Fintype.card F^j)
    (hij : j ≤ n+1) (e : ℕ) :
    gapD F t n * (flat F t e j P (n+1)).coeff i =
      (if Fintype.card F ∣ i then ((flat F t e j P n).coeff (i/Fintype.card F))^Fintype.card F else 0)
      - (flat F t e j P n).coeff i +
      (if Fintype.card F^e ≤ i then (flat F t e j P (n+1)).coeff (i-Fintype.card F^e) else 0) := by
  obtain ⟨Q,hQ⟩ := (X_dvd_iff.mpr (show
    (curveD F t e n - C (gapD F t n)).coeff 0 = 0 by
      rw [coeff_zero_eq_eval_zero,eval_sub,curveD_zero,eval_C,sub_self]))
  have he := congrArg (fun p : L[X] => p.coeff i) (flat_identity hd e j P)
  rw [hQ,mul_pow,mul_assoc (X ^ _),coeff_add,coeff_X_pow_mul',if_neg hi.not_ge,
    add_zero,coeff_sub,coeff_q_power F] at he
  have hle : i < Fintype.card F^e * Fintype.card F^(n+1) :=
    (hi.trans_le (Nat.pow_le_pow_right Fintype.card_pos hij)).trans_le
      (Nat.le_mul_of_pos_left _ (by positivity))
  rw [curveD,sub_mul,add_mul,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow_mul',
    if_neg hle.not_ge,add_zero,coeff_X_pow_mul'] at he
  exact sub_eq_iff_eq_add.mp he

lemma flat_trace {E : Type} [Field E] {σ : E →+* Germ (atTop : Filter ℕ) L}
    (hσ : Realizes (Fintype.card F) t σ) (ho : ∀ n, longOrbit F t n)
    (e j : ℕ) (P : L[X]) :
    ∀ i : Fin (Fintype.card F^j), ∃ x, σ x = seqGerm (fun n => (flat F t e j P n).coeff i.val) := by
  let q := Fintype.card F
  let I := Fin (q^j)
  let R (i : I) : Option I := if q ∣ i.val then some ⟨i.val/q,
    (Nat.div_le_self i.val q).trans_lt i.isLt⟩ else none
  let S (i : I) : Option I := if q^e ≤ i.val then some ⟨i.val-q^e,
    (Nat.sub_le i.val _).trans_lt i.isLt⟩ else none
  let Y (n : ℕ) (i : I) := (flat F t e j P n).coeff i.val
  apply hσ.1 I R S Y
  filter_upwards [eventually_ge_atTop j] with n hn
  intro i
  have h := flat_low (F := F) (t := t) (n := n) (ho _ _ le_rfl (Nat.succ_pos _)) P i.isLt
    (by omega) e
  unfold R S coord Y geoOrbit
  split <;> split <;> simp_all only [q,Option.elim_some,Option.elim_none,
    zero_pow Fintype.card_pos.ne',gapD,↓reduceIte]

end
end LCResearch

/-
19. Common denominators.
Use degrees of entries of multiplication matrices. The cost under
multiplication is additive, and the determinant bounds the degree of
the norm. Bound the two main coordinates independently of r.
-/

namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical
noncomputable section

variable {F A L : Type} [Field F] [CommRing A] [Field L] [Algebra F[X] A]
    [Algebra F[X] L] [Algebra A L] [IsScalarTower F[X] A L] {d H K : ℕ}
    {b : Basis (Fin d) F[X] A} {x y : L} {D E : F[X]}

def Width (b : Basis (Fin d) F[X] A) (H : ℕ) (x : L) : Prop :=
  ∃ a : A, algebraMap A L a = x ∧ ∀ i k, (Algebra.leftMulMatrix b a i k).natDegree ≤ H

def Fit (b : Basis (Fin d) F[X] A) (D : F[X]) (H : ℕ) (x : L) : Prop :=
  D ≠ 0 ∧ D.natDegree ≤ H ∧ Width b H (algebraMap F[X] L D * x)

omit [Algebra F[X] L] [IsScalarTower F[X] A L] in
lemma Width.mono (h : Width b H x) (h' : H ≤ K) : Width b K x := by
  obtain ⟨a,rfl,ha⟩ := h
  exact ⟨a,rfl,fun i k => (ha i k).trans h'⟩

omit [Algebra F[X] L] [IsScalarTower F[X] A L] in
lemma Width.add (h : Width b H x) (g : Width b H y) : Width b H (x+y) := by
  obtain ⟨a,rfl,ha⟩ := h
  obtain ⟨c,rfl,hc⟩ := g
  refine ⟨a+c,map_add _ _ _,fun i k => ?_⟩
  rw [map_add,Matrix.add_apply]
  exact (natDegree_add_le _ _).trans (max_le (ha i k) (hc i k))

omit [Algebra F[X] L] [IsScalarTower F[X] A L] in
lemma Width.mul (h : Width b H x) (g : Width b K y) : Width b (H+K) (x*y) := by
  obtain ⟨a,rfl,ha⟩ := h
  obtain ⟨c,rfl,hc⟩ := g
  refine ⟨a*c,map_mul _ _ _,fun i k => ?_⟩
  rw [map_mul,Matrix.mul_apply]
  exact natDegree_sum_le_of_forall_le _ _ fun j _ =>
    natDegree_mul_le.trans (Nat.add_le_add (ha i j) (hc j k))

omit [Algebra F[X] L] [IsScalarTower F[X] A L] in
lemma Width.neg (h : Width b H x) : Width b H (-x) := by
  obtain ⟨a,rfl,ha⟩ := h
  exact ⟨-a,map_neg _ _,fun i k => by simpa using ha i k⟩

lemma width_base (b : Basis (Fin d) F[X] A) (D : F[X]) (h : D.natDegree ≤ H) :
    Width b H (algebraMap F[X] L D) := by
  refine ⟨algebraMap F[X] A D,(IsScalarTower.algebraMap_apply F[X] A L D).symm,fun i k => ?_⟩
  rw [AlgHom.commutes,Matrix.algebraMap_eq_diagonal,Matrix.diagonal_apply]
  split <;> simp [h]

lemma fit_base (b : Basis (Fin d) F[X] A) (D : F[X]) (h : D.natDegree ≤ H) :
    Fit b 1 H (algebraMap F[X] L D) :=
  ⟨one_ne_zero,by simp,by rw [map_one,one_mul]; exact width_base _ _ h⟩

lemma fit_one (b : Basis (Fin d) F[X] A) (h : D ≠ 0) (h' : D.natDegree ≤ H) :
    Fit b D H (1 : L) :=
  ⟨h,h',by rw [mul_one]; exact width_base _ _ h'⟩

omit [IsScalarTower F[X] A L] in
lemma fit_zero (b : Basis (Fin d) F[X] A) (h : D ≠ 0) (h' : D.natDegree ≤ H) :
    Fit b D H (0 : L) :=
  ⟨h,h',0,by simp,by simp⟩

omit [IsScalarTower F[X] A L] in
lemma Fit.mono (h : Fit b D H x) (hh : H ≤ K) : Fit b D K x :=
  ⟨h.1,h.2.1.trans hh,h.2.2.mono hh⟩

omit [IsScalarTower F[X] A L] in
lemma Fit.mul (h : Fit b D H x) (g : Fit b E K y) : Fit b (D*E) (H+K) (x*y) :=
  ⟨mul_ne_zero h.1 g.1,natDegree_mul_le.trans (Nat.add_le_add h.2.1 g.2.1),
    by rw [map_mul,mul_mul_mul_comm]; exact h.2.2.mul g.2.2⟩

omit [IsScalarTower F[X] A L] in
lemma Fit.add (h : Fit b D H x) (g : Fit b D H y) : Fit b D H (x+y) :=
  ⟨h.1,h.2.1,by rw [mul_add]; exact h.2.2.add g.2.2⟩

omit [IsScalarTower F[X] A L] in
lemma Fit.neg (h : Fit b D H x) : Fit b D H (-x) :=
  ⟨h.1,h.2.1,by rw [mul_neg]; exact h.2.2.neg⟩

omit [IsScalarTower F[X] A L] in
lemma Fit.sub (h : Fit b D H x) (g : Fit b D H y) : Fit b D H (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

omit [IsScalarTower F[X] A L] in
lemma fit_sum {I : Type} (s : Finset I) {v : I → L} (h : D ≠ 0) (h' : D.natDegree ≤ H)
    (hv : ∀ i ∈ s, Fit b D H (v i)) : Fit b D H (∑ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact fit_zero b h h'
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (hv i (mem_insert_self _ _)).add (ih fun k hk => hv k (mem_insert_of_mem hk))

lemma Fit.pad (h : Fit b D H x) (hg : E ≠ 0) (hk : E.natDegree ≤ K) : Fit b (D*E) (H+K) x := by
  simpa only [mul_one] using h.mul (fit_one (L := L) b hg hk)

lemma Fit.pow (h : Fit b D H x) (k : ℕ) : Fit b (D^k) (k*H) (x^k) := by
  induction k with
  | zero => simp only [pow_zero,zero_mul]; exact fit_one b one_ne_zero (by simp)
  | succ k ih => rw [pow_succ,pow_succ,Nat.succ_mul]; exact ih.mul h

lemma Fit.pow_le (h : Fit b D H x) {i k : ℕ} (hik : i ≤ k) : Fit b (D^k) (k*H) (x^i) := by
  have hh := h.pow (k-i)
  have hu := (h.pow i).pad hh.1 hh.2.1
  rwa [← pow_add,← add_mul,Nat.add_sub_of_le hik] at hu

omit [IsScalarTower F[X] A L] in
lemma fit_exists {K : Type} [Field K] [Algebra F[X] K] [IsFractionRing F[X] K] [Algebra K L]
    [IsScalarTower F[X] K L] [FiniteDimensional K L] [IsIntegralClosure A F[X] L]
    (b : Basis (Fin d) F[X] A) (x : L) :
    ∃ (D : F[X]) (H : ℕ), Fit b D H x := by
  obtain ⟨D,hD,hi⟩ := exists_integral_multiples F[X] K ({x} : Finset L)
  let a := IsIntegralClosure.mk' A (D • x) (hi x (mem_singleton_self x))
  let H := univ.sup fun i => univ.sup fun k => (Algebra.leftMulMatrix b a i k).natDegree
  refine ⟨D,max D.natDegree H,hD,le_max_left _ _,a,?_,fun i k => ?_⟩
  · rw [show algebraMap A L a = D • x from IsIntegralClosure.algebraMap_mk' _ _ _,Algebra.smul_def]
  · exact le_max_of_le_right (le_sup_of_le (mem_univ i)
      (le_sup (f := fun k => (Algebra.leftMulMatrix b a i k).natDegree) (mem_univ k)))

end
end LCResearch

namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical
noncomputable section

variable {F A L : Type} [Field F] [CommRing A] [Field L] [Algebra F[X] A]
    [Algebra F[X] L] [Algebra A L] [IsScalarTower F[X] A L] {d H K : ℕ}
    {b : Basis (Fin d) F[X] A} {P Q : L[X]} {D E : F[X]}

def PFit (b : Basis (Fin d) F[X] A) (D : F[X]) (H : ℕ) (P : L[X]) : Prop :=
  ∀ i, Fit b D H (P.coeff i)

omit [IsScalarTower F[X] A L] in
lemma PFit.mul (h : PFit b D H P) (g : PFit b E K Q) : PFit b (D*E) (H+K) (P*Q) := by
  intro i
  rw [coeff_mul]
  exact fit_sum _ (mul_ne_zero (h 0).1 (g 0).1)
    (natDegree_mul_le.trans (Nat.add_le_add (h 0).2.1 (g 0).2.1)) fun z _ => (h z.1).mul (g z.2)

omit [IsScalarTower F[X] A L] in
lemma PFit.add (h : PFit b D H P) (g : PFit b D H Q) : PFit b D H (P+Q) := by
  intro i
  rw [coeff_add]
  exact (h i).add (g i)

omit [IsScalarTower F[X] A L] in
lemma PFit.sub (h : PFit b D H P) (g : PFit b D H Q) : PFit b D H (P-Q) := by
  intro i
  rw [coeff_sub]
  exact (h i).sub (g i)

omit [IsScalarTower F[X] A L] in
lemma PFit.mono (h : PFit b D H P) (hh : H ≤ K) : PFit b D K P :=
  fun i => (h i).mono hh

omit [IsScalarTower F[X] A L] in
lemma pfit_C {x : L} (h : Fit b D H x) : PFit b D H (C x) := by
  intro i
  rw [coeff_C]
  split
  · exact h
  · exact fit_zero b h.1 h.2.1

lemma pfit_X_pow (b : Basis (Fin d) F[X] A) (H i : ℕ) : PFit b 1 H ((X : L[X])^i) := by
  intro k
  rw [coeff_X_pow]
  split
  · exact fit_one b one_ne_zero (by simp)
  · exact fit_zero b one_ne_zero (by simp)

lemma PFit.pow (h : PFit b D H P) (i : ℕ) : PFit b (D^i) (i*H) (P^i) := by
  induction i with
  | zero =>
    simp only [pow_zero,zero_mul]
    rw [← C_1]
    exact pfit_C (fit_one b one_ne_zero (by simp))
  | succ i ih => rw [pow_succ,pow_succ,Nat.succ_mul]; exact ih.mul h

lemma PFit.pad (h : PFit b D H P) (hg : E ≠ 0) (hk : E.natDegree ≤ K) :
    PFit b (D*E) (H+K) P := fun i => (h i).pad hg hk

lemma PFit.delta (h : PFit b D H P) {q : ℕ} (hq : 0 < q) :
    PFit b (D^q) (q*H) (P^q-P) := by
  refine (h.pow q).sub ?_
  intro i
  simpa only [pow_one] using (h i).pow_le (i := 1) hq

lemma pfit_exists {K : Type} [Field K] [Algebra F[X] K] [IsFractionRing F[X] K] [Algebra K L]
    [IsScalarTower F[X] K L] [FiniteDimensional K L] [IsIntegralClosure A F[X] L]
    (b : Basis (Fin d) F[X] A) (P : L[X]) :
    ∃ (D : F[X]) (H : ℕ), PFit b D H P := by
  induction P using Polynomial.induction_on' with
  | monomial n x =>
    obtain ⟨D,H,h⟩ := fit_exists (K := K) b x
    rw [← C_mul_X_pow_eq_monomial]
    exact ⟨_,_,(pfit_C h).mul (pfit_X_pow b 0 n)⟩
  | add P Q ih jh =>
    obtain ⟨D,H,h⟩ := ih
    obtain ⟨E,G,g⟩ := jh
    refine ⟨_,_,(h.pad (g 0).1 (g 0).2.1).add ?_⟩
    rw [mul_comm,add_comm]
    exact g.pad (h 0).1 (h 0).2.1

end
end LCResearch

namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical
noncomputable section

variable {F A L : Type} [Field F] [Fintype F] [CommRing A] [Field L] [Algebra F[X] A]
    [Algebra F[X] L] [Algebra A L] [IsScalarTower F[X] A L] {d H n : ℕ}
    {b : Basis (Fin d) F[X] A} {P : L[X]} {D : F[X]}

def gapPoly (F : Type) [Field F] [Fintype F] (n : ℕ) : F[X] :=
  X ^ (Fintype.card F^(n+1)) - X

lemma gap_degree (F : Type) [Field F] [Fintype F] (n : ℕ) :
    (gapPoly F n).natDegree ≤ Fintype.card F^(n+1) := by
  exact (natDegree_sub_le _ _).trans (max_le (natDegree_X_pow _).le
    (by rw [natDegree_X]; exact Nat.one_le_pow _ _ Fintype.card_pos))

lemma gap_coprime {p : F[X]} (hp : Irreducible p) (hn : n+1 < p.natDegree) :
    ¬ p ∣ gapPoly F n := by
  intro h
  have hh := long_orbit_prime hp hn _ le_rfl (Nat.succ_pos _)
  rw [← map_pow,← map_sub,ne_eq,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton] at hh
  exact hh h

omit [Algebra F[X] A] [Algebra A L] [IsScalarTower F[X] A L] in
lemma gap_map (n : ℕ) : algebraMap F[X] L (gapPoly F n) = gapD F (algebraMap F[X] L X) n := by
  rw [gapPoly,map_sub,map_pow,gapD]

lemma pfit_curve (b : Basis (Fin d) F[X] A) (e n : ℕ) :
    PFit b 1 (Fintype.card F^(n+1)) (curveD F (algebraMap F[X] L X) e n) := by
  rw [curveD,← gap_map]
  exact ((pfit_C (fit_base b _ (gap_degree F n))).add (pfit_X_pow _ _ _)).sub (pfit_X_pow _ _ _)

lemma pfit_inverse (b : Basis (Fin d) F[X] A) (n : ℕ)
    (hi : Function.Injective (algebraMap F[X] L)) :
    Fit b (gapPoly F n) (Fintype.card F^(n+1)) ((gapD F (algebraMap F[X] L X) n)⁻¹) := by
  have h : gapPoly F n ≠ 0 :=
    FiniteField.X_pow_card_pow_sub_X_ne_zero F (Nat.succ_ne_zero n) Fintype.one_lt_card
  refine ⟨h,gap_degree F n,?_⟩
  rw [← gap_map,mul_inv_cancel₀ ((map_ne_zero_iff _ hi).mpr h)]
  simpa using width_base (L := L) b 1 (H := Fintype.card F^(n+1)) (by simp)

lemma flat_bound (hi : Function.Injective (algebraMap F[X] L))
    (e j : ℕ) (h : PFit b D H P) :
    ∃ C : ℕ, ∀ n : ℕ, ∃ E : F[X], PFit b E (C * (n+1) * Fintype.card F^n)
        (flat F (algebraMap F[X] L X) e j P n) ∧
      ∀ p : F[X], Irreducible p → C < p.natDegree → n < p.natDegree → ¬ p ∣ E := by
  let q := Fintype.card F
  let r := q^j
  let C := H + (r-1) + r
  refine ⟨C,fun n => ?_⟩
  induction n with
  | zero =>
    refine ⟨D,h.mono (by simp [C]; omega),fun p _ hp _ hd => ?_⟩
    have hh := (natDegree_le_of_dvd hd (h 0).1).trans (h 0).2.1
    unfold C at hp
    omega
  | succ n ih =>
    obtain ⟨E,hE,hp⟩ := ih
    have h1 := ((hE.delta (q := q) Fintype.card_pos).mul
      ((pfit_curve (L := L) b e n).pow (r-1))).mul (pfit_C ((pfit_inverse b n hi).pow r))
    rw [one_pow,mul_one] at h1
    refine ⟨_,h1.mono ?_,?_⟩
    · change q*(C*(n+1)*q^n) + (r-1)*q^(n+1) + r*q^(n+1) ≤ C*(n+1+1)*q^(n+1)
      rw [show q*(C*(n+1)*q^n) = C*(n+1)*q^(n+1) by rw [pow_succ]; ring,add_assoc,← add_mul]
      have he : r-1+r ≤ C := by unfold C; omega
      exact (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ he)).trans_eq (by ring)
    · intro p hpi hC hn hd
      rcases hpi.prime.dvd_or_dvd hd with h'|h'
      · exact hp p hpi hC (by omega) (hpi.prime.dvd_of_dvd_pow h')
      · exact gap_coprime hpi hn (hpi.prime.dvd_of_dvd_pow h')

end
end LCResearch

/-
20. A selected prime ideal above each base prime.
Vn expresses vanishing to a given order after localization. Positive
norm weight lets us count the base prime with that order.
-/

namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical
noncomputable section

structure Spot (F A : Type) [Field F] [CommRing A] [IsDedekindDomain A]
    [Algebra F[X] A] [Module.Finite F[X] A] [Module.Free F[X] A] where
  p : F[X]
  P : Ideal A
  good : goodPrime p
  lies : P ∈ above A p
  wt : 0 < weight p P

variable {F A L : Type} [Field F] [CommRing A] [IsDedekindDomain A]
    [Algebra F[X] A] [Module.Finite F[X] A] [Module.Free F[X] A] [Field L]
    [Algebra A L] {s : Spot F A} {i j : ℕ} {x y : L}

lemma Spot.prime (s : Spot F A) : s.P.IsPrime := Ideal.isPrime_of_prime (prime_above s.lies)

lemma Spot.base (s : Spot F A) (D : F[X]) :
    algebraMap F[X] A D ∈ s.P ↔ s.p ∣ D := by
  change D ∈ s.P.under F[X] ↔ _
  rw [← under_above s.good s.lies,principal,Ideal.mem_span_singleton]

lemma choose_spot (A : Type) [CommRing A] [IsDedekindDomain A]
    [Algebra F[X] A] [Module.Finite F[X] A] [Module.Free F[X] A]
    {p : F[X]} (hp : goodPrime p) : ∃ s : Spot F A, s.p = p := by
  have h := weighted_factorization hp ((principal p).map (algebraMap F[X] A))
  rw [Ideal.relNorm_algebraMap, ord_prime_pow (pr_prime hp.1.prime)] at h
  have hn : 0 < ∑ P ∈ above A p, weight p P *
      ord P ((principal p).map (algebraMap F[X] A)) := h ▸ Module.finrank_pos
  obtain ⟨P,hP,hpos⟩ := exists_ne_zero_of_sum_ne_zero hn.ne'
  exact ⟨⟨p,P,hp,hP,Nat.pos_of_ne_zero (left_ne_zero_of_mul hpos)⟩,rfl⟩

def Vn (s : Spot F A) (i : ℕ) (x : L) : Prop :=
  ∃ b : A, b ∉ s.P ∧ ∃ a ∈ s.P^i, algebraMap A L b * x = algebraMap A L a

lemma vn_zero (s : Spot F A) (i : ℕ) : Vn s i (0 : L) :=
  ⟨1,s.prime.one_notMem,0,zero_mem _,by simp⟩

lemma vn_map {a : A} (h : a ∈ s.P^i) : Vn s i (algebraMap A L a) :=
  ⟨1,s.prime.one_notMem,a,h,by simp⟩

lemma vn_regular (s : Spot F A) (a : A) : Vn s 0 (algebraMap A L a) :=
  vn_map (by simp)

lemma vn_one (s : Spot F A) : Vn s 0 (1 : L) := by
  simpa using vn_regular (L := L) s 1

lemma Vn.of_le (h : Vn s i x) (hle : j ≤ i) : Vn s j x := by
  obtain ⟨b,hb,a,ha,he⟩ := h
  exact ⟨b,hb,a,Ideal.pow_le_pow_right hle ha,he⟩

lemma Vn.add (h : Vn s i x) (g : Vn s i y) : Vn s i (x+y) := by
  obtain ⟨b,hb,a,ha,he⟩ := h
  obtain ⟨d,hd,c,hc,hf⟩ := g
  refine ⟨b*d,s.prime.mul_notMem hb hd,d*a+b*c,
    add_mem (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_left _ _ hc),?_⟩
  rw [map_mul,map_add,map_mul,map_mul,← he,← hf]
  ring

lemma Vn.neg (h : Vn s i x) : Vn s i (-x) := by
  obtain ⟨b,hb,a,ha,he⟩ := h
  exact ⟨b,hb,-a,neg_mem ha,by rw [mul_neg,he,map_neg]⟩

lemma Vn.sub (h : Vn s i x) (g : Vn s i y) : Vn s i (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

lemma Vn.mul (h : Vn s i x) (g : Vn s j y) : Vn s (i+j) (x*y) := by
  obtain ⟨b,hb,a,ha,he⟩ := h
  obtain ⟨d,hd,c,hc,hf⟩ := g
  exact ⟨b*d,s.prime.mul_notMem hb hd,a*c,by rw [pow_add]; exact Ideal.mul_mem_mul ha hc,
    by rw [map_mul,map_mul,mul_mul_mul_comm,he,hf]⟩

lemma Vn.pow (h : Vn s i x) (k : ℕ) : Vn s (i*k) (x^k) := by
  induction k with
  | zero => rw [mul_zero,pow_zero]; exact vn_one s
  | succ k ih => rw [Nat.mul_succ,pow_succ]; exact ih.mul h

lemma Vn.sum {I : Type} {f : I → L} {S : Finset I} (h : ∀ k ∈ S, Vn s i (f k)) :
    Vn s i (∑ k ∈ S, f k) := by
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact vn_zero _ _
  | @insert k S hk ih =>
    rw [sum_insert hk]
    exact (h _ (mem_insert_self _ _)).add (ih fun l hl => h _ (mem_insert_of_mem hl))

end
end LCResearch

namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical
noncomputable section

variable {F A L : Type} [Field F] [CommRing A] [IsDedekindDomain A]
    [Algebra F[X] A] [Module.Finite F[X] A] [Module.Free F[X] A] [Field L]
    [Algebra A L] {s : Spot F A} {i j : ℕ} {x y : L}

lemma vn_mul_reg (h : Vn s 0 x) (g : Vn s i y) : Vn s i (x*y) := by
  simpa only [zero_add] using h.mul g

lemma vn_pow_reg (h : Vn s 0 x) (n : ℕ) : Vn s 0 (x^n) := by
  simpa only [zero_mul] using h.pow n

lemma vn_inv_reg {a : A} (ha : a ∉ s.P) : Vn s 0 ((algebraMap A L a)⁻¹) := by
  by_cases h : algebraMap A L a = 0
  · rw [h,inv_zero]; exact vn_zero _ _
  exact ⟨a,ha,1,by simp,by rw [mul_inv_cancel₀ h,map_one]⟩

section
variable [IsFractionRing A L]

lemma vn_order {a : A} (h : Vn s i (algebraMap A L a)) (ha : a ≠ 0) :
    i ≤ ord s.P (principal a) := by
  obtain ⟨b,hb,c,hc,he⟩ := h
  have hb' : b ≠ 0 := fun e => hb (e.symm ▸ zero_mem _)
  rw [← map_mul] at he
  obtain rfl : b*a = c := IsFractionRing.injective A L he
  have h1 := (ord_pr_iff (prime_above s.lies) (mul_ne_zero hb' ha)).mpr hc
  rw [pr_ord_mul hb' ha,ord_eq_zero (mt pr_dvd.mp hb),zero_add] at h1
  exact h1

lemma vn_mem {a : A} (h : Vn s i (algebraMap A L a)) : a ∈ s.P^i := by
  by_cases ha : a = 0
  · rw [ha]; exact zero_mem _
  exact (ord_pr_iff (prime_above s.lies) ha).mp (vn_order h ha)

lemma vn_root {r : ℕ} (hr : 0 < r) (hx : Vn s 1 (x^r)) :
    Vn s 1 x := by
  obtain ⟨b,hb,a,ha,he⟩ := hx
  have he' : (algebraMap A L b*x)^r = algebraMap A L (b^(r-1)*a) := by
    rw [mul_pow,map_mul,map_pow,← he,← mul_assoc,← pow_succ,Nat.sub_add_cancel hr]
  have hi : IsIntegral A (algebraMap A L b*x) :=
    IsIntegral.of_pow hr (by rw [he']; exact isIntegral_algebraMap)
  obtain ⟨c,hc⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  have he'' : c^r = b^(r-1)*a :=
    IsFractionRing.injective A L (by rw [map_pow,hc,he'])
  rw [pow_one] at ha
  have hc' := s.prime.mem_of_pow_mem r (show c^r ∈ s.P by rw [he'']; exact Ideal.mul_mem_left _ _ ha)
  exact ⟨b,hb,c,by rw [pow_one]; exact hc',hc.symm⟩

lemma vn_boost {r : ℕ} (hr : 0 < r) (hx : Vn s 1 (x^r)) :
    Vn s r (x^r) := by
  simpa only [one_mul] using (vn_root hr hx).pow r

lemma vn_norm {a : A} (h : Vn s i (algebraMap A L a)) (ha : a ≠ 0) :
    i ≤ ord s.p (Algebra.norm F[X] a) := by
  rw [norm_factorization s.good ha]
  refine le_trans ?_ (single_le_sum (f := fun P => weight s.p P * ord P (principal a))
    (fun _ _ => Nat.zero_le _) s.lies)
  exact (vn_order h ha).trans (Nat.le_mul_of_pos_left _ s.wt)

end

variable [Algebra F[X] L] [IsScalarTower F[X] A L]

lemma base_reg (s : Spot F A) (D : F[X]) : Vn s 0 (algebraMap F[X] L D) := by
  rw [IsScalarTower.algebraMap_apply F[X] A L]
  exact vn_regular _ _

lemma base_inv {D : F[X]} (h : ¬ s.p ∣ D) : Vn s 0 ((algebraMap F[X] L D)⁻¹) := by
  rw [IsScalarTower.algebraMap_apply F[X] A L]
  exact vn_inv_reg (mt (s.base D).mp h)

lemma base_vanish {D : F[X]} (h : s.p ∣ D) : Vn s 1 (algebraMap F[X] L D) := by
  rw [IsScalarTower.algebraMap_apply F[X] A L]
  exact vn_map (by rw [pow_one]; exact (s.base _).mpr h)

lemma base_dvd [IsFractionRing A L] {D : F[X]} (h : Vn s 1 (algebraMap F[X] L D)) :
    s.p ∣ D := by
  rw [IsScalarTower.algebraMap_apply F[X] A L] at h
  exact (s.base D).mp (by simpa only [pow_one] using vn_mem h)

lemma Fit.regular {d H : ℕ} {b : Basis (Fin d) F[X] A} {D : F[X]} (h : Fit b D H x)
    (nd : ¬ s.p ∣ D) : Vn s 0 x := by
  obtain ⟨a,ha,_⟩ := h.2.2
  exact ⟨algebraMap F[X] A D,mt (s.base _).mp nd,a,by simp,
    by rw [← IsScalarTower.algebraMap_apply F[X] A L,ha]⟩

end
end LCResearch

/-
21. Specialization on sequences.
Ignore exceptions supported on divisors of polynomials of degree O(q^m).
Form the ring of regular sequences and the ideal of those vanishing to
order r. The interpolation map starts on a subalgebra of the sequence
field so it can have a nonzero kernel.
-/

namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical
noncomputable section

variable {F A L : Type} [Field F] [Fintype F] [CommRing A] [IsDedekindDomain A]
    [Algebra F[X] A] [Module.Finite F[X] A] [Module.Free F[X] A] [Field L]
    [Algebra A L] {i j : ℕ} {v w : ℕ → L} {J : ℕ → Finset (Spot F A)}
    {x y : Germ (atTop : Filter ℕ) L}

def Rows (J : ℕ → Finset (Spot F A)) (i : ℕ) (v : ℕ → L) :=
  ∃ a : ℕ → F[X], ShortSeq (Fintype.card F) a ∧
    ∀ᶠ m in atTop, a m ≠ 0 ∧ ∀ s ∈ J m, ¬ s.p ∣ a m → Vn s i (v m)

lemma rows_of (h : ∀ᶠ m in atTop, ∀ s ∈ J m, Vn s i (v m)) : Rows J i v := by
  refine ⟨fun _ => 1,⟨0,by simp⟩,?_⟩
  filter_upwards [h] with m hm
  exact ⟨one_ne_zero, fun s hs _ => hm s hs⟩

lemma Rows.congr (h : Rows J i v) (he : v =ᶠ[atTop] w) : Rows J i w := by
  obtain ⟨a,ha,h⟩ := h
  refine ⟨a,ha,?_⟩
  filter_upwards [h,he] with m hm hme
  rwa [← hme]

lemma Rows.combine {k : ℕ} {f : L → L → L} (h : Rows J i v) (g : Rows J j w)
    (hfg : ∀ (s : Spot F A) (a b : L), Vn s i a → Vn s j b → Vn s k (f a b)) :
    Rows J k (fun m => f (v m) (w m)) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,g⟩ := g
  refine ⟨_,short_times ha hb,?_⟩
  filter_upwards [h,g] with m hm gm
  exact ⟨mul_ne_zero hm.1 gm.1,fun s hs hnd =>
    hfg s _ _ (hm.2 s hs fun h => hnd (dvd_mul_of_dvd_left h _))
      (gm.2 s hs fun h => hnd (dvd_mul_of_dvd_right h _))⟩

lemma Rows.neg (h : Rows J i v) : Rows J i (fun m => -v m) := by
  obtain ⟨a,ha,h⟩ := h
  refine ⟨a,ha,?_⟩
  filter_upwards [h] with m hm
  exact ⟨hm.1,fun s hs hd => (hm.2 s hs hd).neg⟩

def Van (J : ℕ → Finset (Spot F A)) (i : ℕ) (x : Germ (atTop : Filter ℕ) L) :=
  ∃ v, x = seqGerm v ∧ Rows J i v

lemma van_iff : Van J i (seqGerm v) ↔ Rows J i v := by
  refine ⟨?_,fun h => ⟨v,rfl,h⟩⟩
  rintro ⟨w,h,g⟩
  exact g.congr (Germ.coe_eq.mp h.symm)

lemma van_zero (J : ℕ → Finset (Spot F A)) (i : ℕ) :
    Van J i (0 : Germ (atTop : Filter ℕ) L) :=
  ⟨fun _ => 0,rfl,rows_of (Eventually.of_forall fun _ s _ => vn_zero s i)⟩

lemma Van.add (h : Van J i x) (g : Van J i y) : Van J i (x+y) := by
  obtain ⟨v,rfl,hv⟩ := h
  obtain ⟨w,rfl,hw⟩ := g
  exact ⟨fun m => v m + w m,rfl,hv.combine (f := (·+·)) hw fun _ _ _ => Vn.add⟩

lemma Van.mul (h : Van J 0 x) (g : Van J i y) : Van J i (x*y) := by
  obtain ⟨v,rfl,hv⟩ := h
  obtain ⟨w,rfl,hw⟩ := g
  exact ⟨fun m => v m * w m,rfl,hv.combine (f := (·*·)) hw fun _ _ _ => vn_mul_reg⟩

def rowRing (J : ℕ → Finset (Spot F A)) (L : Type) [Field L] [Algebra A L] :
    Subring (Germ (atTop : Filter ℕ) L) where
  carrier := {x | Van J 0 x}
  zero_mem' := van_zero J 0
  one_mem' := ⟨fun _ => 1,rfl,rows_of (Eventually.of_forall fun _ s _ => vn_one s)⟩
  add_mem' := Van.add
  mul_mem' := Van.mul
  neg_mem' := by
    rintro _ ⟨v,rfl,hv⟩
    exact ⟨fun m => -v m,rfl,hv.neg⟩

def rowIdeal (J : ℕ → Finset (Spot F A)) (L : Type) [Field L] [Algebra A L] (i : ℕ) :
    Ideal (rowRing J L) where
  carrier := {x | Van J i x.val}
  zero_mem' := van_zero J i
  add_mem' := Van.add
  smul_mem' c _ h := Van.mul c.property h

variable {E : Type} [Field E] [Algebra F[X] L] [IsScalarTower F[X] A L]
    {σ : E →+* Germ (atTop : Filter ℕ) L}

lemma small_regular (J : ℕ → Finset (Spot F A)) {c : E}
    (hi : Function.Injective (algebraMap F[X] L))
    (hn : ∀ (x : E) (v : ℕ → L), σ x = seqGerm v → x ≠ 0 → ∀ᶠ m in atTop, v m ≠ 0)
    (h : c ∈ fracSubfield (tinyRing (Fintype.card F) (algebraMap F[X] L) σ)) :
    Van J 0 (σ c) := by
  obtain ⟨d,⟨a,ha,hda⟩,hd,⟨b,_,hdb⟩⟩ := h
  have hn' := hn d _ hda hd
  let v (m : ℕ) := (algebraMap F[X] L (a m))⁻¹ * algebraMap F[X] L (b m)
  refine ⟨v,?_,a,ha,?_⟩
  · have he : σ d * σ c = seqGerm (fun m => algebraMap F[X] L (b m)) := by
      rw [← map_mul]; exact hdb
    apply ((isUnit_iff_ne_zero.mpr hd).map σ).mul_left_cancel
    rw [he,hda]
    apply (Germ.coe_eq (f := fun m => algebraMap F[X] L (b m))
      (g := fun m => algebraMap F[X] L (a m) * v m)).mpr
    filter_upwards [hn'] with m hm
    exact (mul_inv_cancel_left₀ hm _).symm
  · filter_upwards [hn'] with m hm
    exact ⟨(map_ne_zero_iff _ hi).mp hm,fun s _ hs => vn_mul_reg (base_inv hs) (base_reg _ _)⟩

end
end LCResearch

namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical
noncomputable section

variable {F A L B : Type} [Field F] [Fintype F] [CommRing A] [IsDedekindDomain A]
    [Algebra F[X] A] [Module.Finite F[X] A] [Module.Free F[X] A] [Field L]
    [Algebra A L] [CommRing B] {J : ℕ → Finset (Spot F A)} {φ : rowRing J L →+* B}
    {v w : ℕ → L} {x y : B} {r : ℕ}

def Tracks (φ : rowRing J L →+* B) (x : B) (v : ℕ → L) :=
  ∃ a : rowRing J L, a.val = seqGerm v ∧ φ a = x

def Detects (φ : rowRing J L →+* B) (r : ℕ) :=
  ∀ a : rowRing J L, φ a = 0 ↔ Van J r a.val

lemma tracks_of (φ : rowRing J L →+* B) (hv : Rows J 0 v) :
    ∃ x, Tracks φ x v :=
  ⟨_,⟨seqGerm v,van_iff.mpr hv⟩,rfl,rfl⟩

lemma Tracks.eq_zero (h : Tracks φ x v) (hφ : Detects φ r) : x = 0 ↔ Rows J r v := by
  obtain ⟨a,ha,rfl⟩ := h
  rw [hφ,ha,van_iff]

lemma tracks_one (φ : rowRing J L →+* B) : Tracks φ 1 (fun _ => 1) :=
  ⟨1,rfl,map_one _⟩

lemma Tracks.add (h : Tracks φ x v) (g : Tracks φ y w) :
    Tracks φ (x+y) (fun m => v m + w m) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := g
  exact ⟨a+b, by rw [Subring.coe_add,ha,hb]; rfl,map_add _ _ _⟩

lemma Tracks.sub (h : Tracks φ x v) (g : Tracks φ y w) :
    Tracks φ (x-y) (fun m => v m - w m) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := g
  exact ⟨a-b, by change a.val - b.val = _; rw [ha,hb]; rfl,map_sub _ _ _⟩

lemma Tracks.mul (h : Tracks φ x v) (g : Tracks φ y w) :
    Tracks φ (x*y) (fun m => v m * w m) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := g
  exact ⟨a*b, by rw [Subring.coe_mul,ha,hb]; rfl,map_mul _ _ _⟩

lemma Tracks.pow (h : Tracks φ x v) (k : ℕ) :
    Tracks φ (x^k) (fun m => v m ^ k) := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨a^k, by rw [Subring.coe_pow,ha]; rfl,map_pow _ _ _⟩

lemma Tracks.congr (h : Tracks φ x v) (he : v =ᶠ[atTop] w) : Tracks φ x w := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨a,ha.trans (Germ.coe_eq.mpr he),rfl⟩

lemma Tracks.sum {I : Type} (S : Finset I) {f : I → B} {u : I → ℕ → L}
    (h : ∀ i ∈ S, Tracks φ (f i) (u i)) :
    Tracks φ (∑ i ∈ S, f i) (fun m => ∑ i ∈ S, u i m) := by
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact ⟨0,rfl,map_zero _⟩
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun k hk => h k (mem_insert_of_mem hk))

end
end LCResearch

/-
22. One increment for all primes in a row.
Take u^(q^N)-u with N a sufficiently large multiple of all their degrees.
At each selected prime it vanishes, and the lifted evaluations there
are r-th powers. A simultaneous hit gives order at least r.
-/

namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical
noncomputable section

variable {F A L : Type} [Field F] [Fintype F] [CommRing A] [IsDedekindDomain A]
    [Algebra F[X] A] [Module.Finite F[X] A] [Module.Free F[X] A] [Field L]
    [Algebra A L] {s : Spot F A} {i j : ℕ} {x t : L}

omit [Fintype F] in
lemma eval_reg {P : L[X]} (hP : ∀ i, Vn s 0 (P.coeff i)) (ht : Vn s 1 t) :
    Vn s 0 (P.eval t) := by
  rw [eval_eq_sum_range]
  exact Vn.sum fun k _ => (vn_mul_reg (hP k) (ht.pow k)).of_le (Nat.zero_le _)

omit [Fintype F] in
lemma eval_tail {P : L[X]} (hP : ∀ i, Vn s 0 (P.coeff i)) (ht : Vn s 1 t) (r : ℕ) :
    Vn s r (P.eval t - ∑ i ∈ range r, P.coeff i * t^i) := by
  let N := max (P.natDegree+1) r
  let f (i : ℕ) := P.coeff i * t^i
  have h : P.eval t = ∑ i ∈ range N, f i := by
    rw [eval_eq_sum_range]
    refine sum_subset (range_mono (le_max_left _ _)) ?_
    intro i _ hi
    have hd : P.natDegree < i := by simp at hi; omega
    rw [coeff_eq_zero_of_natDegree_lt hd,zero_mul]
  rw [h,← sum_sdiff_eq_sub (range_mono (le_max_right _ _))]
  refine Vn.sum fun i hi => ?_
  have hi' := Nat.le_of_not_lt (mt mem_range.mpr (mem_sdiff.mp hi).2)
  exact (vn_mul_reg (hP i) (ht.pow i)).of_le (by rw [one_mul]; exact hi')

omit [Fintype F] in
lemma eval_mod {P : L[X]} (hP : ∀ i, Vn s 0 (P.coeff i)) (ht : Vn s 1 t) :
    Vn s 1 (P.eval t - P.eval 0) := by
  simpa only [sum_range_one,pow_zero,mul_one,coeff_zero_eq_eval_zero] using eval_tail hP ht 1

variable [Algebra F L] [Algebra F[X] L] [IsScalarTower F[X] A L] [IsFractionRing A L]
    {u : L} {e : ℕ}

omit [Algebra F[X] L] [IsScalarTower F[X] A L] in
lemma flat_end (hu : u^(Fintype.card F^e) = x) {P : L[X]}
    (hp : ∀ v : L, ∃ w : L, P.eval (v^(Fintype.card F^j)-u) = w^(Fintype.card F^j))
    {v : L} {n : ℕ} (ht' : v^(Fintype.card F^j)-u = t) (ht : Vn s 1 t)
    (hreg : ∀ i, Vn s 0 ((flat F x e j P n).coeff i))
    (hend : Vn s 1 ((flat F x e j P n).eval 0 - 1)) :
    Vn s (Fintype.card F^j) ((flat F x e j P n).eval t - 1) := by
  have h := (eval_mod hreg ht).add hend
  rw [sub_add_sub_cancel] at h
  obtain ⟨w,hw⟩ := flat_power hu hp v n
  have hw' : (flat F x e j P n).eval t - 1 = (w-1)^(Fintype.card F^j) := by
    rw [← ht',hw,qr_sub F,one_pow]
  rw [hw'] at h ⊢
  exact vn_boost (by positivity) h

lemma shift_exists (hu : u^(Fintype.card F^e) = algebraMap F[X] L X)
    (J : ℕ → Finset (Spot F A)) (j : ℕ) :
    ∃ t : ℕ → L, ∀ m, (∃ v, v^(Fintype.card F^j)-u = t m) ∧ ∀ s ∈ J m, Vn s 1 (t m) := by
  let N (m : ℕ) := (j + ∑ s ∈ J m, s.p.natDegree).factorial
  refine ⟨fun m => u^(Fintype.card F^(N m))-u,fun m => ⟨?_,?_⟩⟩
  · have hle : j ≤ N m := (Nat.le_add_right _ _).trans (Nat.self_le_factorial _)
    exact ⟨u^(Fintype.card F^(N m - j)),by rw [← pow_mul,← pow_add,Nat.sub_add_cancel hle]⟩
  · intro s hs
    have hd : s.p.natDegree ∣ N m := Nat.dvd_factorial s.good.1.natDegree_pos
      ((single_le_sum (f := fun s : Spot F A => s.p.natDegree) (fun _ _ => Nat.zero_le _) hs).trans
        (Nat.le_add_left _ _))
    have hdv : s.p ∣ X^(Fintype.card F^(N m)) - X := by
      rw [← Nat.card_eq_fintype_card]
      exact s.good.1.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd
    have hh : Vn s 1 ((u^(Fintype.card F^(N m))-u)^(Fintype.card F^e)) := by
      rw [qr_sub F,show (u^(Fintype.card F^(N m)))^(Fintype.card F^e) =
        (u^(Fintype.card F^e))^(Fintype.card F^(N m)) by rw [← pow_mul,← pow_mul,mul_comm],
        hu,← map_pow,← map_sub]
      exact base_vanish hdv
    exact vn_root (by positivity) hh

end
end LCResearch

namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical
noncomputable section

variable {F A L : Type} [Field F] [Fintype F] [CommRing A] [IsDedekindDomain A]
    [Algebra F[X] A] [Module.Finite F[X] A] [Module.Free F[X] A] [Field L]
    [Algebra A L] [Algebra F L] [Algebra F[X] L] [IsScalarTower F[X] A L]
    {s : Spot F A} {n e j : ℕ} {t : L}

lemma flat_relation {P : L[X]} (ht : Vn s 1 t) (hj : j ≤ n+1) (hd : n+1 < s.p.natDegree)
    (hv : Vn s 0 ((flat F (algebraMap F[X] L X) e j P n).eval t))
    (hw : Vn s 0 ((flat F (algebraMap F[X] L X) e j P (n+1)).eval t))
    (hi : Function.Injective (algebraMap F[X] L)) :
    Vn s (Fintype.card F^j)
      (((flat F (algebraMap F[X] L X) e j P n).eval t ^ Fintype.card F -
        (flat F (algebraMap F[X] L X) e j P n).eval t) -
        (gapD F (algebraMap F[X] L X) n - t ^ (Fintype.card F^e)) *
        (flat F (algebraMap F[X] L X) e j P (n+1)).eval t) := by
  let T := algebraMap F[X] L X
  let q := Fintype.card F
  let d := gapD F T n
  let a := t^(q^e*q^(n+1))
  let b := t^(q^e)
  let v := (flat F T e j P n).eval t
  let w := (flat F T e j P (n+1)).eval t
  let r := q^j
  have hr : 0 < r := by unfold r q; positivity
  have ha : Vn s r a := (ht.pow _).of_le (by
    rw [one_mul]; exact (Nat.pow_le_pow_right Fintype.card_pos hj).trans
      (Nat.le_mul_of_pos_left _ (by unfold q; positivity)))
  have hb : Vn s 1 b := (ht.pow _).of_le (by rw [one_mul]; exact Nat.one_le_pow _ _ Fintype.card_pos)
  have hd' : Vn s 0 d⁻¹ := by
    unfold d T
    rw [← gap_map]
    exact base_inv (gap_coprime s.good.1 hd)
  have hd0 : d ≠ 0 := long_orbit_map (F := F) _ hi _ _ le_rfl (Nat.succ_pos n)
  have he : (d+a-b) * w = (v^q-v) + (a-b)^r * ((v^q-v)*(d⁻¹)^r) := by
    have hh := congrArg (eval t) (flat_identity hd0 e j P)
    simp only [curveD,eval_mul,eval_add,eval_pow,eval_sub,eval_C,eval_X] at hh
    change (d+a-b) * w = (v^q-v) + (d+a-b-d)^r * ((v^q-v)*(d⁻¹)^r) at hh
    rwa [show d+a-b-d = a-b by abel] at hh
  have ha' := ((ha.of_le (show 1 ≤ r from hr)).sub hb).pow r
  rw [one_mul] at ha'
  change Vn s r (v^q-v-(d-b)*w)
  rw [show v^q-v-(d-b)*w = a*w - (a-b)^r*((v^q-v)*(d⁻¹)^r) by linear_combination -he]
  exact (ha.mul hw).sub (ha'.mul (((vn_pow_reg hv q).sub hv).mul (vn_pow_reg hd' r)))

end
end LCResearch

namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical
noncomputable section

variable {F A L B I D : Type} [Field F] [Fintype F] [CommRing A] [IsDedekindDomain A]
    [Algebra F[X] A] [Module.Finite F[X] A] [Module.Free F[X] A] [Field L]
    [Algebra A L] [CommRing B] [Fintype I] [Field D] [Algebra D B]
    {J : ℕ → Finset (Spot F A)} {φ : rowRing J L →+* B}
    {t : ℕ → L} {x z h : B} {r : ℕ}

lemma chain_start (D : Type) [Field D] [Algebra D B] (hφ : Detects φ r) (hr : 0 < r)
    (P : ℕ → L[X]) (w : I → B) (ht : Tracks φ h t)
    (ht' : ∀ m, ∀ s ∈ J m, Vn s 1 (t m))
    (hreg : ∀ᶠ m in atTop, ∀ s ∈ J m, ∀ i, Vn s 0 ((P m).coeff i))
    (hx : Tracks φ x (fun m => (P m).eval 0))
    (hz : Tracks φ z (fun m => (P m).eval (t m)))
    (hw : ∀ i : Fin r, ∃ l, Tracks φ (w l) (fun m => (P m).coeff i.val)) :
    z - x ∈ jetRing D h w := by
  choose f hf using hw
  let c (i : ℕ) := if hi : i < r then w (f ⟨i,hi⟩) else 0
  have hc (i : ℕ) (hi : i ∈ range r) : Tracks φ (c i) (fun m => (P m).coeff i) := by
    rw [show c i = w (f ⟨i,mem_range.mp hi⟩) by simp [c,mem_range.mp hi]]
    exact hf _
  have hsum := Tracks.sum (φ := φ) (range r) (f := fun i => c i*h^i)
    (u := fun i m => (P m).coeff i*t m^i) (fun i hi => (hc i hi).mul (ht.pow i))
  have hval : z = ∑ i ∈ range r, c i * h^i := by
    rw [← sub_eq_zero,(hz.sub hsum).eq_zero hφ]
    apply rows_of
    filter_upwards [hreg] with m hm
    exact fun s hs => eval_tail (hm s hs) (ht' m s hs) _
  have h0 : c 0 = x := by
    rw [← sub_eq_zero,((hc 0 (mem_range.mpr hr)).sub hx).eq_zero hφ]
    apply rows_of
    exact Eventually.of_forall fun m s _ => by
      rw [coeff_zero_eq_eval_zero,sub_self]
      exact vn_zero _ _
  rw [hval,← add_sum_erase _ _ (mem_range.mpr hr),pow_zero,mul_one,h0,add_sub_cancel_left]
  apply Subalgebra.sum_mem
  intro i hi
  obtain ⟨hi',hri⟩ := mem_erase.mp hi
  have hil := mem_range.mp hri
  have he : c i * h^i = (h*w (f ⟨i,hil⟩)) * h^(i-1) := by
    rw [show c i = w (f ⟨i,hil⟩) by simp [c,hil],mul_comm h (w _),mul_assoc,← pow_succ',
      Nat.sub_add_cancel (Nat.pos_of_ne_zero hi')]
  rw [he]
  exact mul_mem (jetRing_tw _ _ _ _) (pow_mem (jetRing_t _ _ _) _)

end
end LCResearch

namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical
noncomputable section

variable {F A L B I D : Type} [Field F] [Fintype F] [CommRing A] [IsDedekindDomain A]
    [Algebra F[X] A] [Module.Finite F[X] A] [Module.Free F[X] A] [Field L]
    [Algebra A L] [Algebra F L] [Algebra F[X] L] [IsScalarTower F[X] A L] [IsFractionRing A L]
    [CommRing B] [Fintype I] [Field D] [Algebra D B]
    {J : ℕ → Finset (Spot F A)} {φ : rowRing J L →+* B}
    {t : ℕ → L} {x h : B} {e j k C d : ℕ} {a u : L} {P : L[X]}
    {b : Basis (Fin d) F[X] A}

def HasHit (a : L) (n : ℕ) (s : Spot F A) :=
  Vn s 1 (car F (algebraMap F[X] L X) n a - 1)

def SafeFlat (b : Basis (Fin d) F[X] A) (e j C : ℕ) (P : L[X]) :=
  ∀ n : ℕ, ∃ E : F[X], PFit b E (C * (n+1) * Fintype.card F^n)
        (flat F (algebraMap F[X] L X) e j P n) ∧
      ∀ p : F[X], Irreducible p → C < p.natDegree → n < p.natDegree → ¬ p ∣ E

omit [Algebra F L] [IsFractionRing A L] in
lemma SafeFlat.reg (hb : SafeFlat b e j C P)
    (hJ : ∀ᶠ m in atTop, ∀ s ∈ J m, m+k < s.p.natDegree) :
    ∀ᶠ m in atTop, ∀ s ∈ J m, ∀ i ≤ k, ∀ l,
      Vn s 0 ((flat F (algebraMap F[X] L X) e j P (m+i)).coeff l) := by
  filter_upwards [eventually_ge_atTop C,hJ] with m hm hJm
  intro s hs i hi l
  obtain ⟨E,hE,h⟩ := hb (m+i)
  have hh := hJm s hs
  exact (hE l).regular (h _ s.good.1 (by omega) (by omega))

set_option maxHeartbeats 1000000 in
lemma chain_apply (hi : Function.Injective (algebraMap F[X] L))
    (hu : u^(Fintype.card F^e) = algebraMap F[X] L X) (hP : P.eval 0 = a)
    (hp : ∀ v : L, ∃ w : L, P.eval (v^(Fintype.card F^j)-u) = w^(Fintype.card F^j))
    (hb : SafeFlat b e j C P)
    (hJ : ∀ᶠ m in atTop, ∀ s ∈ J m, m+k < s.p.natDegree ∧ HasHit a (m+k) s)
    (hφ : Detects φ (Fintype.card F^j)) (ht : Tracks φ h t)
    (ht' : ∀ m, (∃ v, v^(Fintype.card F^j)-u = t m) ∧ ∀ s ∈ J m, Vn s 1 (t m))
    {T Z : D}
    (hT : Tracks φ (algebraMap D B T) (fun _ => algebraMap F[X] L X))
    (hZ : Tracks φ (algebraMap D B Z) (geoOrbit (Fintype.card F) (algebraMap F[X] L X)))
    (hx : Tracks φ x (fun m => car F (algebraMap F[X] L X) m a))
    (w : I → B) (hw : ∀ i : Fin (Fintype.card F^j), ∃ l,
      Tracks φ (w l) (fun m => (flat F (algebraMap F[X] L X) e j P m).coeff i.val)) :
    JetChain D h w (Fintype.card F) k x := by
  let T₀ := algebraMap F[X] L X
  let q := Fintype.card F
  let Y := flat F T₀ e j P
  let V (i m : ℕ) := (Y (m+i)).eval (t m)
  have hr := hb.reg (J := J) (k := k) (hJ.mono fun m hh s hs => (hh s hs).1)
  have hs : ∀ i : ℕ, ∃ z : B, i ≤ k → Tracks φ z (V i) := by
    intro i
    by_cases hik : i ≤ k
    · have hg : Rows J 0 (V i) := by
        apply rows_of
        filter_upwards [hr] with m hm
        exact fun s hms => eval_reg (hm s hms i hik) ((ht' m).2 s hms)
      obtain ⟨z,hz⟩ := tracks_of φ hg
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0,fun h => (hik h).elim⟩
  choose z hz using hs
  have h0 (m : ℕ) : (Y m).eval 0 = car F T₀ m a :=
    flat_zero (long_orbit_map (F := F) _ hi) hP e j m
  refine ⟨z,?_,?_,?_⟩
  · rw [← sub_eq_zero,((hz k le_rfl).sub (tracks_one φ)).eq_zero hφ]
    apply rows_of
    filter_upwards [hr,hJ] with m hm hJm
    intro s hms
    obtain ⟨v,hv⟩ := (ht' m).1
    exact flat_end hu hp hv ((ht' m).2 s hms) (hm s hms k le_rfl)
      (by rw [h0]; exact (hJm s hms).2)
  · apply chain_start D hφ (by positivity) Y w ht (fun m => (ht' m).2)
      (hr.mono fun m hm s hms => hm s hms 0 (Nat.zero_le _)) _ (hz 0 (Nat.zero_le _)) hw
    exact hx.congr (Eventually.of_forall fun m => (h0 m).symm)
  · intro i hik
    let d₀ := algebraMap D B Z ^ (q^(i+1)) - algebraMap D B T
    have hd₀ : d₀ ∈ jetRing D h w :=
      sub_mem (pow_mem (Subalgebra.algebraMap_mem _ _) _) (Subalgebra.algebraMap_mem _ _)
    have hd' : Tracks φ d₀ (fun m => gapD F T₀ (m+i)) := by
      apply ((hZ.pow (q^(i+1))).sub hT).congr
      exact Eventually.of_forall fun m => by
        change (T₀^(q^m))^(q^(i+1))-T₀ = T₀^(q^(m+i+1))-T₀
        rw [← pow_mul,← pow_add,Nat.add_assoc]
    refine ⟨d₀-h^(q^e),sub_mem hd₀ (pow_mem (jetRing_t _ _ _) _),?_⟩
    have hv := hz i hik.le
    have hw' := hz (i+1) hik
    rw [← sub_eq_zero,(((hv.pow q).sub hv).sub ((hd'.sub (ht.pow (q^e))).mul hw')).eq_zero hφ]
    apply rows_of
    filter_upwards [hr,hJ,eventually_ge_atTop j] with m hm hJm hj
    intro s hms
    have htm := (ht' m).2 s hms
    have hds := (hJm s hms).1
    exact flat_relation (n := m+i) (e := e) (P := P) htm (by omega) (by omega)
      (eval_reg (hm s hms i hik.le) htm) (eval_reg (hm s hms (i+1) hik) htm) hi

end
end LCResearch

namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical
noncomputable section

variable {F A L E D R : Type} [Field F] [Fintype F] [CommRing A] [IsDedekindDomain A]
    [Algebra F[X] A] [Module.Finite F[X] A] [Module.Free F[X] A] [Field L]
    [Algebra A L] [Algebra F[X] L] [IsScalarTower F[X] A L]
    [Field E] [Field D] [Algebra D E] [CommRing R] [Algebra D R]

def BigRows (J : ℕ → Finset (Spot F A)) : Prop :=
  ∀ᶠ m in atTop, ∀ s ∈ J m, m < s.p.natDegree

def AllRows (F A : Type) [Field F] [Fintype F] [CommRing A] [IsDedekindDomain A]
    [Algebra F[X] A] [Module.Finite F[X] A] [Module.Free F[X] A] [Algebra A L]
    (z : Germ (atTop : Filter ℕ) L) : Prop :=
  ∀ J : ℕ → Finset (Spot F A), BigRows J → Van J 0 z

def rowDomain (σ : E →+* Germ (atTop : Filter ℕ) L)
    (hc : ∀ c : D, AllRows F A (σ (algebraMap D E c))) : Subalgebra D E where
  carrier := {x | AllRows F A (σ x)}
  algebraMap_mem' := hc
  zero_mem' := by rw [Set.mem_ofPred_eq,map_zero]; exact fun _ _ => van_zero _ _
  one_mem' := by
    rw [Set.mem_ofPred_eq,map_one]
    exact fun J _ => (rowRing J L).one_mem
  add_mem' := by
    intro x y hx hy J hJ
    rw [map_add]
    exact (hx J hJ).add (hy J hJ)
  mul_mem' := by
    intro x y hx hy J hJ
    rw [map_mul]
    exact (hx J hJ).mul (hy J hJ)

lemma SafeFlat.allRows {d e j C : ℕ} {b : Basis (Fin d) F[X] A} {P : L[X]}
    (h : SafeFlat b e j C P) (i : ℕ) :
    AllRows F A (seqGerm (fun m => (flat F (algebraMap F[X] L X) e j P m).coeff i)) := by
  intro J hJ
  apply van_iff.mpr
  apply rows_of
  filter_upwards [h.reg (J := J) (k := 0) hJ] with m hm
  exact fun s hs => hm s hs 0 le_rfl i

omit [Algebra F[X] L] [IsScalarTower F[X] A L] in
lemma row_target (D : Type) [Field D] [Algebra D R]
    {J : ℕ → Finset (Spot F A)} (hJ : BigRows J) (r : ℕ)
    (σ : R →+* Germ (atTop : Filter ℕ) L) (h : ∀ x : R, AllRows F A (σ x)) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra D B)
      (φ : rowRing J L →+* B) (π : R →ₐ[D] B),
      Detects φ r ∧ (∀ (x : R) (v : ℕ → L), σ x = seqGerm v → Tracks φ (π x) v) := by
  let I := rowIdeal J L r
  let B := (rowRing J L) ⧸ I
  let φ : rowRing J L →+* B := Ideal.Quotient.mk I
  let ψ := σ.codRestrict (rowRing J L) (fun x => h x J hJ)
  let p := φ.comp ψ
  let : Algebra D B := (p.comp (algebraMap D R)).toAlgebra
  let π : R →ₐ[D] B := {p with commutes' := fun _ => rfl}
  exact ⟨B,inferInstance,inferInstance,φ,π,fun _ => Ideal.Quotient.eq_zero_iff_mem,
    fun x _ hv => ⟨ψ x,hv,rfl⟩⟩

end
end LCResearch

/-
23. Height of the interpolant and the norm bound.
Keep separate the coefficient of (m+1)q^m and costs of size O(q^m).
Padding exponents gives one common denominator for the entire span.
-/

namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical
noncomputable section

variable {F A L : Type} [Field F] [Fintype F] [CommRing A] [Field L] [Algebra F[X] A]
    [Algebra F[X] L] [Algebra A L] [IsScalarTower F[X] A L] {d a c : ℕ}
    {b : Basis (Fin d) F[X] A} {x y : Germ (atTop : Filter ℕ) L} {D E : ℕ → F[X]}

def Slope (b : Basis (Fin d) F[X] A) (D : ℕ → F[X]) (a : ℕ)
    (x : Germ (atTop : Filter ℕ) L) :=
  ∃ (v : ℕ → L) (U : ℕ → F[X]) (W : ℕ), x = seqGerm v ∧ ∀ᶠ m in atTop,
    (U m).natDegree ≤ W*Fintype.card F^m ∧
    Fit b (D m*U m) ((a*(m+1)+W)*Fintype.card F^m) (v m)

omit [IsScalarTower F[X] A L] in
lemma Slope.mul (h : Slope b D a x) (g : Slope b E c y) : Slope b (D*E) (a+c) (x*y) := by
  obtain ⟨v,U,W,rfl,h⟩ := h
  obtain ⟨w,V,Z,rfl,g⟩ := g
  refine ⟨fun m => v m*w m,U*V,W+Z,rfl,?_⟩
  filter_upwards [h,g] with m hm gm
  rw [Pi.mul_apply,Pi.mul_apply,add_mul]
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hm.1 gm.1),?_⟩
  have hf := hm.2.mul gm.2
  rw [mul_mul_mul_comm (D m) (U m)] at hf
  exact hf.mono (le_of_eq (by ring))

lemma Slope.add (h : Slope b D a x) (g : Slope b D a y) : Slope b D a (x+y) := by
  obtain ⟨v,U,W,rfl,h⟩ := h
  obtain ⟨w,V,Z,rfl,g⟩ := g
  refine ⟨fun m => v m+w m,U*V,W+Z,rfl,?_⟩
  filter_upwards [h,g] with m hm gm
  rw [Pi.mul_apply,add_mul]
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hm.1 gm.1),?_⟩
  have hx := hm.2.pad (right_ne_zero_of_mul gm.2.1) gm.1
  have hy := gm.2.pad (right_ne_zero_of_mul hm.2.1) hm.1
  rw [mul_assoc] at hx
  rw [mul_assoc,mul_comm (V m)] at hy
  exact (hx.mono (le_of_eq (by ring))).add (hy.mono (le_of_eq (by ring)))

lemma Slope.replace (h : Slope b D a x) : Slope b D a (1 : Germ (atTop : Filter ℕ) L) := by
  obtain ⟨v,U,W,rfl,h⟩ := h
  refine ⟨fun _ => 1,U,W,rfl,?_⟩
  filter_upwards [h] with m hm
  exact ⟨hm.1,fit_one b hm.2.1 hm.2.2.1⟩

lemma slope_one (b : Basis (Fin d) F[X] A) : Slope b 1 0 (1 : Germ (atTop : Filter ℕ) L) := by
  refine ⟨fun _ => 1,1,0,rfl,Eventually.of_forall fun m => ?_⟩
  exact ⟨by simp,fit_one _ (by simp) (by simp)⟩

lemma Slope.pow (h : Slope b D a x) (i : ℕ) : Slope b (D^i) (i*a) (x^i) := by
  induction i with
  | zero => rw [pow_zero,zero_mul,pow_zero]; exact slope_one _
  | succ i ih => rw [pow_succ,Nat.succ_mul,pow_succ]; exact ih.mul h

lemma Slope.pow_le (h : Slope b D a x) {i k : ℕ} (hik : i ≤ k) :
    Slope b (D^k) (k*a) (x^i) := by
  have hh := (h.pow i).mul (h.replace.pow (k-i))
  rwa [← pow_add,← add_mul,Nat.add_sub_of_le hik,one_pow,mul_one] at hh

lemma slope_prod {I : Type} (S : Finset I) {f : I → ℕ → F[X]} {u : I → ℕ}
    {v : I → Germ (atTop : Filter ℕ) L} (h : ∀ i ∈ S, Slope b (f i) (u i) (v i)) :
    Slope b (∏ i ∈ S, f i) (∑ i ∈ S, u i) (∏ i ∈ S, v i) := by
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty,sum_empty]; exact slope_one _
  | @insert i S hi ih =>
    rw [prod_insert hi,sum_insert hi,prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun k hk => h k (mem_insert_of_mem hk))

lemma slope_scalar {R : Type} [Field R] {σ : R →+* Germ (atTop : Filter ℕ) L}
    (b : Basis (Fin d) F[X] A)
    (hi : Function.Injective (algebraMap F[X] L))
    (hn : ∀ (x : R) (v : ℕ → L), σ x = seqGerm v → x ≠ 0 → ∀ᶠ m in atTop, v m ≠ 0)
    {z : R} (h : z ∈ fracSubfield (tinyRing (Fintype.card F) (algebraMap F[X] L) σ)) :
    Slope b 1 0 (σ z) := by
  obtain ⟨d,⟨u,⟨M,hM⟩,hdu⟩,hd,⟨v,⟨N,hN⟩,hdv⟩⟩ := h
  have hrep (g : Germ (atTop : Filter ℕ) L) : ∃ f : ℕ → L, g = seqGerm f := by
    induction g using Germ.inductionOn with | _ f => exact ⟨f,rfl⟩
  obtain ⟨w,hw⟩ := hrep (σ z)
  rw [map_mul,hdu,hw] at hdv
  have hh := (Germ.coe_eq (f := fun m => algebraMap F[X] L (u m) * w m)
    (g := fun m => algebraMap F[X] L (v m))).mp hdv
  refine ⟨w,u,M+N,hw,?_⟩
  filter_upwards [hn d _ hdu hd,hh,hM,hN] with m hm hv hu hv'
  simp only [Pi.one_apply,one_mul,zero_mul,zero_add,add_mul]
  refine ⟨by omega,(map_ne_zero_iff _ hi).mp hm,by omega,?_⟩
  rw [hv]
  exact width_base _ _ (by omega)

end
end LCResearch

namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical
noncomputable section

variable {F A L R I D : Type} [Field F] [Fintype F] [CommRing A] [Field L] [Algebra F[X] A]
    [Algebra F[X] L] [Algebra A L] [IsScalarTower F[X] A L] {d N B a c : ℕ}
    {b : Basis (Fin d) F[X] A} [CommRing R] [Fintype I] [Field D] [Algebra D R]
    {x y z : R} {w : I → R} {σ : R →+* Germ (atTop : Filter ℕ) L}
    {U V : ℕ → F[X]} {W : I → ℕ → F[X]} {H : I → ℕ}

lemma mon_slope (hx : Slope b U a (σ x)) (hy : Slope b V c (σ y))
    (hw : ∀ i, Slope b (W i) (H i) (σ (w i)))
    (j : Fin N × Fin N × (I → Fin B)) :
    Slope b (U^N*V^N*∏ i, W i^B) (N*(a+c)+B*(∑ i,H i)) (σ (monFamily x y w N B j)) := by
  rw [monFamily,jetMon,map_mul,map_mul,map_pow,map_pow,map_prod,mul_add,mul_sum]
  refine ((hx.pow_le j.1.isLt.le).mul (hy.pow_le j.2.1.isLt.le)).mul ?_
  apply slope_prod
  intro i _
  rw [map_pow]
  exact (hw i).pow_le (j.2.2 i).isLt.le

lemma box_slope (hx : Slope b U a (σ x)) (hy : Slope b V c (σ y))
    (hw : ∀ i, Slope b (W i) (H i) (σ (w i)))
    (hc : ∀ t : D, Slope b 1 0 (σ (algebraMap D R t))) (hn : 0 < N) (hb : 0 < B)
    (hz : z ∈ jetBox D x y w N B) :
    Slope b (U^N*V^N*∏ i, W i^B) (N*(a+c)+B*(∑ i,H i)) (σ z) := by
  unfold jetBox at hz
  induction hz using Submodule.span_induction with
  | mem z h =>
    obtain ⟨j,rfl⟩ := h
    exact mon_slope hx hy hw j
  | zero =>
    have hz := mon_slope hx hy hw (N := N) (B := B) (⟨0,hn⟩,⟨0,hn⟩,fun _ => ⟨0,hb⟩)
    simpa only [map_zero,zero_add,one_mul,zero_mul] using (hc 0).mul hz
  | add z t _ _ h g => rw [map_add]; exact h.add g
  | smul k z _ h =>
    rw [Algebra.smul_def,map_mul]
    simpa only [one_mul,zero_add] using (hc k).mul h

end
end LCResearch

namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical
noncomputable section

variable {F A L : Type} [Field F] [Fintype F] [CommRing A] [Field L] [Algebra F[X] A]
    [Algebra F[X] L] [Algebra A L] [IsScalarTower F[X] A L] {d e j H : ℕ}
    {b : Basis (Fin d) F[X] A} {P : L[X]}

omit [IsScalarTower F[X] A L] in
lemma SafeFlat.slope (h : SafeFlat b e j H P) :
    ∃ D : ℕ → F[X], ∀ i : ℕ, Slope b D H
      (seqGerm (fun m => (flat F (algebraMap F[X] L X) e j P m).coeff i)) := by
  unfold SafeFlat at h
  choose D hD using h
  refine ⟨D,fun i => ⟨_,1,0,rfl,Eventually.of_forall fun m => ⟨by simp,?_⟩⟩⟩
  simpa only [Pi.one_apply,mul_one,add_zero] using (hD m).1 i

lemma car_slope {K : Type} [Field K] [Algebra F[X] K] [IsFractionRing F[X] K] [Algebra K L]
    [IsScalarTower F[X] K L] [FiniteDimensional K L] [IsIntegralClosure A F[X] L]
    [Algebra F L] (hi : Function.Injective (algebraMap F[X] L))
    (b : Basis (Fin d) F[X] A) (a : L) :
    ∃ (D : ℕ → F[X]) (H : ℕ), Slope b D H
      (seqGerm (fun m => car F (algebraMap F[X] L X) m a)) := by
  obtain ⟨_,_,h⟩ := fit_exists (K := K) b a
  obtain ⟨H,hH⟩ := flat_bound hi 0 0 (pfit_C h)
  obtain ⟨D,hD⟩ := SafeFlat.slope (show SafeFlat b 0 0 H (C a) from hH)
  have he (m : ℕ) : (flat F (algebraMap F[X] L X) 0 0 (C a) m).coeff 0 =
      car F (algebraMap F[X] L X) m a :=
    (coeff_zero_eq_eval_zero _).trans (flat_zero (long_orbit_map (F := F) _ hi) eval_C _ _ _)
  exact ⟨D,H,by simpa only [he] using hD 0⟩

end
end LCResearch

namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical
noncomputable section

variable {F A L : Type} [Field F] [Fintype F] [CommRing A] [IsDedekindDomain A]
    [Algebra F[X] A] [Module.Finite F[X] A] [Module.Free F[X] A] [Field L]
    [Algebra A L] [Algebra F[X] L] [IsScalarTower F[X] A L] [IsFractionRing A L]
    {d r m H a : ℕ} {b : Basis (Fin d) F[X] A} {D E : F[X]} {x : L}

omit [Fintype F] in
lemma site_count {S : Finset (Spot F A)} (hs : Set.InjOn (fun s : Spot F A => s.p) ↑S)
    (hn : ∀ s ∈ S, m < s.p.natDegree) (hD : D ≠ 0)
    (hd : ∀ s ∈ S, s.p^r ∣ D) : r * m * S.card ≤ D.natDegree := by
  let W := S.image Spot.p
  have h : S.card = W.card := (card_image_iff.mpr hs).symm
  rw [h,mul_comm _ W.card,← smul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum ?_) (sum_ord_deg_le D W)
  intro p hp
  obtain ⟨s,hs',rfl⟩ := mem_image.mp hp
  exact Nat.mul_le_mul ((ord_le_dvd s.good.1 s.good.2 hD).mpr (hd s hs')) (hn s hs').le

omit [Fintype F] in
lemma numerator_count {S : Finset (Spot F A)} (hs : Set.InjOn (fun s : Spot F A => s.p) ↑S)
    (hn : ∀ s ∈ S, m < s.p.natDegree) (hE : E ≠ 0)
    (hi : Function.Injective (algebraMap F[X] L))
    (h : Fit b D H x) (hx : x ≠ 0)
    (hv : ∀ s ∈ S, ¬ s.p ∣ E → Vn s r x) :
    r * m * S.card ≤ d*H + r * E.natDegree := by
  obtain ⟨a,ha,hb⟩ := h.2.2
  have h0 : a ≠ 0 := fun he =>
    mul_ne_zero ((map_ne_zero_iff _ hi).mpr h.1) hx (by rw [← ha,he,map_zero])
  have hn' : Algebra.norm F[X] a ≠ 0 := Algebra.norm_ne_zero_iff.mpr h0
  have hd (s : Spot F A) (hs' : s ∈ S) : s.p^r ∣ Algebra.norm F[X] a * E^r := by
    by_cases he : s.p ∣ E
    · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd he r) _
    have hm : Vn s r (algebraMap A L a) := by
      rw [ha]; exact vn_mul_reg (base_reg s _) (hv s hs' he)
    exact dvd_mul_of_dvd_left ((ord_le_dvd s.good.1 s.good.2 hn').mp (vn_norm hm h0)) _
  refine (site_count hs hn (mul_ne_zero hn' (pow_ne_zero _ hE)) hd).trans
    (natDegree_mul_le.trans (Nat.add_le_add ?_ (natDegree_pow _ _).le))
  rw [Algebra.norm_eq_matrix_det b]
  exact det_upper _ _ hb

lemma slope_count {J : ℕ → Finset (Spot F A)} {U : ℕ → F[X]}
    {g : Germ (atTop : Filter ℕ) L} (hi : Function.Injective (algebraMap F[X] L))
    (hs : ∀ m, Set.InjOn (fun s : Spot F A => s.p) ↑(J m)) (hn : BigRows J) (h : Slope b U a g)
    (hv : Van J r g) (hne : ∀ v, g = seqGerm v → ∀ᶠ m in atTop, v m ≠ 0) :
    ∃ W : ℕ, ∀ᶠ m in atTop,
      r * m * (J m).card ≤ (d*a*(m+1) + W) * Fintype.card F^m := by
  obtain ⟨v,V,M,rfl,hfit⟩ := h
  obtain ⟨E,⟨N,hN⟩,hE⟩ := van_iff.mp hv
  refine ⟨d*M + r*N,?_⟩
  filter_upwards [hn,hN,hfit,hE,hne v rfl] with m hm hn' hf he hv'
  refine (numerator_count (hs _) hm he.1 hi hf.2 hv' he.2).trans ?_
  exact (Nat.add_le_add le_rfl (Nat.mul_le_mul_left r hn')).trans_eq (by ring)

end
end LCResearch

/-
24. Simultaneous hits have density zero on the q^n scale.
First choose the multiplicity r and D with r < D². Choose k sufficiently
large to absorb the auxiliary heights, then let m tend to infinity with
n = m+k. The resulting bound has a constant times D/r, arbitrarily small.
-/

namespace LCResearch
open Filter Topology
open scoped Classical
noncomputable section

def SparseCount (q : ℕ) (v : ℕ → ℕ) :=
  ∀ M : ℕ, ∀ᶠ n in atTop, M*v n ≤ q^n

lemma sparse_of_interpolation {q C : ℕ} {v : ℕ → ℕ} (hq : 1 < q)
    (h : ∀ j l : ℕ, q^j < (q^l)^2 → ∃ k W : ℕ, ∀ᶠ m in atTop,
      q^j * m * v (m+k) ≤ (C*q^l*q^k*(m+1) + W) * q^m) :
    SparseCount q v := by
  intro M
  let t := M * (2*C+1)
  let l := t+1
  have hlt : q^(l+t) < (q^l)^2 := by
    rw [← pow_mul]
    exact pow_lt_pow_right₀ hq (by unfold l; omega)
  obtain ⟨k,W,hk⟩ := h (l+t) l hlt
  rw [← map_add_atTop_eq_nat k, eventually_map]
  filter_upwards [hk,eventually_ge_atTop W,eventually_ge_atTop 1] with m hm hW hm'
  have hq' : 0 < q := by omega
  have h1 : W ≤ q^l*q^k*m := hW.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have h2 : C*q^l*q^k*(m+1) ≤ C*q^l*q^k*(2*m) :=
    Nat.mul_le_mul_left _ (by omega)
  have h3 : C*q^l*q^k*(m+1)+W ≤ (2*C+1)*q^l*q^k*m :=
    (Nat.add_le_add h2 h1).trans_eq (by ring)
  have h4 : M*(2*C+1) ≤ q^t := (Nat.lt_pow_self hq).le
  have h5 : 0 < q^(l+t)*m := by positivity
  apply Nat.le_of_mul_le_mul_left _ h5
  calc
    _ = M * (q^(l+t)*m*v (m+k)) := by ring
    _ ≤ M * ((2*C+1)*q^l*q^k*m*q^m) :=
      Nat.mul_le_mul_left M (hm.trans (Nat.mul_le_mul_right _ h3))
    _ = (M*(2*C+1))*(q^l*q^k*m*q^m) := by ring
    _ ≤ q^t * (q^l*q^k*m*q^m) := Nat.mul_le_mul_right _ h4
    _ = _ := by rw [pow_add,pow_add]; ring

lemma SparseCount.limit {q : ℕ} {v : ℕ → ℕ} (h : SparseCount q v) (hq : 0 < q) :
    Tendsto (fun n => (v n : ℝ)/(q:ℝ)^n) atTop (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun b hb => Eventually.of_forall fun _ => hb.trans_le (by positivity),fun b hb => ?_⟩
  obtain ⟨M,hM⟩ := exists_nat_gt (1/b)
  have hM' : (0:ℝ) < M := lt_trans (by positivity) hM
  filter_upwards [h M] with n hn
  have h' : (M:ℝ) * (v n : ℝ) ≤ (q:ℝ)^n := by exact_mod_cast hn
  have hq' : 0 < (q:ℝ)^n := by positivity
  rw [div_lt_iff₀ hq']
  apply lt_of_mul_lt_mul_left _ hM'.le
  exact h'.trans_lt (by
    rw [← mul_assoc]
    exact lt_mul_of_one_lt_left hq' ((div_lt_iff₀ hb).mp hM))

end
end LCResearch

namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical
noncomputable section

variable {F A L R B I : Type} [Field F] [Fintype F] [CommRing A] [Field L]
    [Algebra F[X] A] [Algebra F[X] L] [Algebra A L] [IsScalarTower F[X] A L]
    [Algebra F L] [CommRing R] [CommRing B] [Fintype I] {d e j k : ℕ}
    {b : Basis (Fin d) F[X] A} {σ : R →+* Germ (atTop : Filter ℕ) L} {u a : L}

structure SheetJet (b : Basis (Fin d) F[X] A) (σ : R →+* Germ (atTop : Filter ℕ) L)
    (e j : ℕ) (u a : L) where
  P : L[X]
  p0 : P.eval 0 = a
  pp : ∀ v : L, ∃ w : L, P.eval (v^(Fintype.card F^j)-u) = w^(Fintype.card F^j)
  H : ℕ
  safe : SafeFlat b e j H P
  jet : Fin (Fintype.card F^j) → R
  trace : ∀ i, σ (jet i) = seqGerm (fun m =>
    (flat F (algebraMap F[X] L X) e j P m).coeff i.val)

omit [Algebra F L] [IsScalarTower F[X] A L] in
lemma SheetJet.slope (y : SheetJet b σ e j u a) :
    ∃ U : ℕ → F[X], ∀ i, Slope b U y.H (σ (y.jet i)) := by
  obtain ⟨U,hU⟩ := y.safe.slope
  exact ⟨U,fun i => by rw [y.trace]; exact hU _⟩

variable [IsDedekindDomain A] [Module.Finite F[X] A] [Module.Free F[X] A]
    [IsFractionRing A L] {J : ℕ → Finset (Spot F A)} {t : ℕ → L} {h : B}

lemma SheetJet.chain {D : Type} [Field D] [Algebra D R] [Algebra D B]
    (y : SheetJet b σ e j u a)
    (hi : Function.Injective (algebraMap F[X] L))
    (hu : u^(Fintype.card F^e) = algebraMap F[X] L X)
    (hJ : ∀ᶠ m in atTop, ∀ s ∈ J m, m+k < s.p.natDegree ∧ HasHit a (m+k) s)
    {φ : rowRing J L →+* B} (hφ : Detects φ (Fintype.card F^j))
    {π : R →ₐ[D] B} (hs : ∀ (x : R) (v : ℕ → L), σ x = seqGerm v → Tracks φ (π x) v)
    (ht : Tracks φ h t)
    (ht' : ∀ m, (∃ v, v^(Fintype.card F^j)-u = t m) ∧ ∀ s ∈ J m, Vn s 1 (t m))
    {T Z : D} {x : R}
    (hT : σ (algebraMap D R T) = seqGerm (fun _ => algebraMap F[X] L X))
    (hZ : σ (algebraMap D R Z) = seqGerm (geoOrbit (Fintype.card F) (algebraMap F[X] L X)))
    (hx : σ x = seqGerm (fun m => car F (algebraMap F[X] L X) m a))
    (w : I → R) (hw : ∀ i, ∃ l, w l = y.jet i) :
    JetChain D h (π ∘ w) (Fintype.card F) k (π x) := by
  have ht0 := hs _ _ hT
  have hz := hs _ _ hZ
  rw [π.commutes] at ht0 hz
  refine chain_apply hi hu y.p0 y.pp y.safe hJ hφ ht ht' ht0 hz (hs _ _ hx) _ ?_
  intro i
  obtain ⟨l,hl⟩ := hw i
  exact ⟨l,by rw [Function.comp_apply,hl]; exact hs _ _ (y.trace i)⟩

end
end LCResearch

namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical
noncomputable section

variable {F A L R D : Type} [Field F] [Fintype F] [CommRing A] [Field L]
    [Algebra F[X] A] [Algebra F[X] L] [Algebra A L] [IsScalarTower F[X] A L]
    [Algebra F L] [CommRing R] [Field D] [Algebra D R] {d e j k N B : ℕ}
    {b : Basis (Fin d) F[X] A} {σ : R →+* Germ (atTop : Filter ℕ) L} {u a c : L}
    [IsDedekindDomain A] [Module.Finite F[X] A] [Module.Free F[X] A] [IsFractionRing A L]
    {J : ℕ → Finset (Spot F A)} {T Z : D} {x y : R}

def Simultaneous (a c : L) (J : ℕ → Finset (Spot F A)) :=
  ∀ᶠ n in atTop, ∀ s ∈ J n, n < s.p.natDegree ∧ HasHit a n s ∧ HasHit c n s

lemma zero_ring_element {I B' : Type} [Fintype I] [CommRing B'] [Subsingleton B']
    [Algebra D B'] (π : R →ₐ[D] B') (hn : 0 < N) (hb : 0 < B)
    (h : PairPowers D x y) (w : I → R) :
    ∃ z ∈ jetBox D x y w N B, z ≠ 0 ∧ π z = 0 := by
  let i : Fin N × Fin N := (⟨0,hn⟩,⟨0,hn⟩)
  have hne := (h N).ne_zero i
  let l : I → Fin B := fun _ => ⟨0,hb⟩
  refine ⟨monFamily x y w N B (i.1,i.2,l),Submodule.subset_span (Set.mem_range_self _),
    ?_,Subsingleton.elim _ _⟩
  simpa only [monFamily,jetMon,l,pow_zero,prod_const_one,mul_one] using hne

set_option maxHeartbeats 1500000 in
lemma interpolant {I : Type} [Fintype I] (h : PairPowers D x y)
    (h₁ : SheetJet b σ e j u a) (h₂ : SheetJet b σ e j u c)
    (w : I → R) (hw₁ : ∀ i, ∃ l, w l = h₁.jet i) (hw₂ : ∀ i, ∃ l, w l = h₂.jet i)
    (hi : Function.Injective (algebraMap F[X] L))
    (hu : u^(Fintype.card F^e) = algebraMap F[X] L X)
    (hJ : Simultaneous a c J) (hall : ∀ z, AllRows F A (σ z))
    (hT : σ (algebraMap D R T) = seqGerm (fun _ => algebraMap F[X] L X))
    (hZ : σ (algebraMap D R Z) = seqGerm (geoOrbit (Fintype.card F) (algebraMap F[X] L X)))
    (hx : σ x = seqGerm (fun m => car F (algebraMap F[X] L X) m a))
    (hy : σ y = seqGerm (fun m => car F (algebraMap F[X] L X) m c))
    (hn : 0 < N) (hb : 0 < B)
    (hp : ∀ (S : Type) [CommRing S] [Nontrivial S] [Algebra D S] (π : R →ₐ[D] S) (t : S),
      t^(Fintype.card F^j) = 0 →
      JetChain D t (π ∘ w) (Fintype.card F) k (π x) →
      JetChain D t (π ∘ w) (Fintype.card F) k (π y) →
      ∃ z ∈ jetBox D x y w N B, z ≠ 0 ∧ π z = 0) :
    ∃ z ∈ jetBox D x y w N B, z ≠ 0 ∧ Van (fun m => J (m+k)) (Fintype.card F^j) (σ z) := by
  let U (m : ℕ) := J (m+k)
  have h' := (tendsto_add_atTop_nat k).eventually hJ
  have hU : BigRows U :=
    h'.mono fun m hm s hs => (Nat.le_add_right m k).trans_lt (hm s hs).1
  obtain ⟨S,hS,hDS,φ,π,hφ,hs⟩ := row_target D hU (Fintype.card F^j) σ hall
  have hv : ∃ z ∈ jetBox D x y w N B, z ≠ 0 ∧ π z = 0 := by
    rcases subsingleton_or_nontrivial S with hS'|hS'
    · exact zero_ring_element π hn hb h w
    obtain ⟨t,ht⟩ := shift_exists hu U j
    obtain ⟨l,hl⟩ := tracks_of φ (v := t)
      (rows_of (Eventually.of_forall fun m s hms => ((ht m).2 s hms).of_le (Nat.zero_le _)))
    refine hp S π l ?_ ?_ ?_
    · rw [(hl.pow _).eq_zero hφ]
      exact rows_of (Eventually.of_forall fun m s hms => by
        simpa only [one_mul] using ((ht m).2 s hms).pow (Fintype.card F^j))
    · exact h₁.chain hi hu (h'.mono fun m hm s hms => ⟨(hm s hms).1,(hm s hms).2.1⟩)
        hφ hs hl ht hT hZ hx w hw₁
    · exact h₂.chain hi hu (h'.mono fun m hm s hms => ⟨(hm s hms).1,(hm s hms).2.2⟩)
        hφ hs hl ht hT hZ hy w hw₂
  obtain ⟨z,hz,hne,hπ⟩ := hv
  refine ⟨z,hz,hne,?_⟩
  have hg (g : Germ (atTop : Filter ℕ) L) : ∃ v, g = seqGerm v := by
    induction g using Germ.inductionOn with | _ v => exact ⟨v,rfl⟩
  obtain ⟨v,hv⟩ := hg (σ z)
  rw [hv,van_iff]
  exact ((hs z v hv).eq_zero hφ).mp hπ

end
end LCResearch

namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical
noncomputable section

variable {F A L R D : Type} [Field F] [Fintype F] [CommRing A] [Field L]
    [Algebra F[X] A] [Algebra F[X] L] [Algebra A L] [IsScalarTower F[X] A L]
    [Algebra F L] [CommRing R] [Field D] [Algebra D R] {d e : ℕ}
    {b : Basis (Fin d) F[X] A} {σ : R →+* Germ (atTop : Filter ℕ) L} {u a c : L}
    [IsDedekindDomain A] [Module.Finite F[X] A] [Module.Free F[X] A] [IsFractionRing A L]
    {J : ℕ → Finset (Spot F A)} {T Z : D} {x y : R}

set_option maxHeartbeats 1800000 in
lemma pair_estimate (h : PairPowers D x y)
    (hi : Function.Injective (algebraMap F[X] L))
    (hu : u^(Fintype.card F^e) = algebraMap F[X] L X)
    (hJ : Simultaneous a c J) (hs : ∀ n, Set.InjOn (fun s : Spot F A => s.p) ↑(J n))
    (hall : ∀ z, AllRows F A (σ z))
    (hne : ∀ z, z ≠ 0 → ∀ v, σ z = seqGerm v → ∀ᶠ m in atTop, v m ≠ 0)
    (hT : σ (algebraMap D R T) = seqGerm (fun _ => algebraMap F[X] L X))
    (hZ : σ (algebraMap D R Z) = seqGerm (geoOrbit (Fintype.card F) (algebraMap F[X] L X)))
    (hx : σ x = seqGerm (fun m => car F (algebraMap F[X] L X) m a))
    (hy : σ y = seqGerm (fun m => car F (algebraMap F[X] L X) m c))
    (hsc : ∀ t : D, Slope b 1 0 (σ (algebraMap D R t)))
    (hxb : ∃ U H, Slope b U H (σ x)) (hyb : ∃ U H, Slope b U H (σ y))
    (jets : ∀ j, Nonempty (SheetJet b σ e j u a) ∧ Nonempty (SheetJet b σ e j u c)) :
    SparseCount (Fintype.card F) (fun n => (J n).card) := by
  obtain ⟨U,X₀,hU⟩ := hxb
  obtain ⟨V,Y₀,hV⟩ := hyb
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  have hq' : 0 < q := by omega
  apply sparse_of_interpolation (C := d*(X₀+Y₀+1)) hq
  intro j l hl
  obtain ⟨⟨h₁⟩,⟨h₂⟩⟩ := jets j
  let I := Fin (q^j) ⊕ Fin (q^j)
  let w : I → R := Sum.elim h₁.jet h₂.jet
  obtain ⟨Ua,ha⟩ := h₁.slope
  obtain ⟨Uc,hc⟩ := h₂.slope
  let δ : I → ℕ → F[X] := Sum.elim (fun _ => Ua) (fun _ => Uc)
  let H : I → ℕ := Sum.elim (fun _ => h₁.H) (fun _ => h₂.H)
  have hw (i : I) : Slope b (δ i) (H i) (σ (w i)) := by
    cases i with
    | inl i => exact ha i
    | inr i => exact hc i
  obtain ⟨M,hM⟩ := flexible_interpolation hq hl h w
  obtain ⟨k,hk,B,hB,hB',hp⟩ := hM (M*(∑ i, H i))
  obtain ⟨z,hz,hz',hvan⟩ := interpolant h h₁ h₂ w (fun i => ⟨.inl i,rfl⟩)
    (fun i => ⟨.inr i,rfl⟩) hi hu hJ hall hT hZ hx hy (by positivity : 0 < q^l*q^k) hB' hp
  have hbound := box_slope hU hV hw hsc (by positivity : 0 < q^l*q^k) hB' hz
  have hJL : BigRows (fun m => J (m+k)) :=
    ((tendsto_add_atTop_nat k).eventually hJ).mono fun m hm s hms =>
      (Nat.le_add_right m k).trans_lt (hm s hms).1
  obtain ⟨W,hW⟩ := slope_count hi (fun m => hs (m+k)) hJL hbound hvan (hne _ hz')
  have h1 : B*(∑ i,H i) ≤ q^l*q^k :=
    ((Nat.mul_le_mul_right _ hB).trans hk).trans
      ((Nat.lt_pow_self hq).le.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  have h2 : d * (q^l*q^k*(X₀+Y₀)+B*(∑ i,H i)) ≤ d*(X₀+Y₀+1)*q^l*q^k :=
    (Nat.mul_le_mul_left d (Nat.add_le_add le_rfl h1)).trans_eq (by ring)
  refine ⟨k,W,?_⟩
  filter_upwards [hW] with m hm
  exact hm.trans (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_right _ h2) le_rfl))

end
end LCResearch

namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical
noncomputable section

variable {F A L K D E : Type} [Field F] [Fintype F] [CommRing A] [Field L] [Field K]
    [Algebra F[X] A] [Algebra F[X] L] [Algebra A L] [IsScalarTower F[X] A L]
    [Algebra F L] [Field D] [Field E] [Algebra D E] {d e : ℕ}
    [IsDedekindDomain A] [Module.Finite F[X] A] [Module.Free F[X] A]
    [Algebra F[X] K] [IsFractionRing F[X] K] [Algebra K L] [IsScalarTower F[X] K L]
    [FiniteDimensional K L] [IsIntegralClosure A F[X] L]
    {a c u : L} {J : ℕ → Finset (Spot F A)}
    {σ : E →+* Germ (atTop : Filter ℕ) L}

lemma build_jet (b : Basis (Fin d) F[X] A)
    (hi : Function.Injective (algebraMap F[X] L))
    (hc : ∀ p : F[X], aeval (algebraMap F[X] L X) p = algebraMap F[X] L p)
    (hu : u^(Fintype.card F^e) = algebraMap F[X] L X)
    (hd : finrank K (Algebra.adjoin K {a}) ≤ e)
    (hr : Realizes (Fintype.card F) (algebraMap F[X] L X) σ)
    (S : Subalgebra D E) (hs : ∀ z, AllRows F A (σ z) → z ∈ S) (j : ℕ) :
    Nonempty (SheetJet b (σ.comp S.val.toRingHom) e j u a) := by
  obtain ⟨P,hp,hv⟩ := lift_root hc hu hd j
  obtain ⟨_,_,h⟩ := pfit_exists (K := K) b P
  obtain ⟨H,hH⟩ := flat_bound hi e j h
  have hsafe : SafeFlat b e j H P := hH
  choose v htrace using flat_trace hr (long_orbit_map (F := F) _ hi) e j P
  have hmem (i) : v i ∈ S := hs _ (by rw [htrace]; exact hsafe.allRows _)
  exact ⟨⟨P,hp,hv,H,hsafe,fun i => ⟨v i,hmem i⟩,htrace⟩⟩

include K in
lemma car_rows (b : Basis (Fin d) F[X] A)
    (hi : Function.Injective (algebraMap F[X] L)) (a : L) :
    AllRows F A (seqGerm (fun m => car F (algebraMap F[X] L X) m a)) := by
  obtain ⟨_,_,h⟩ := fit_exists (K := K) b a
  obtain ⟨H,hH⟩ := flat_bound hi 0 0 (pfit_C h)
  have he (m : ℕ) : (flat F (algebraMap F[X] L X) 0 0 (C a) m).coeff 0 =
      car F (algebraMap F[X] L X) m a :=
    (coeff_zero_eq_eval_zero _).trans (flat_zero (long_orbit_map (F := F) _ hi) eval_C _ _ _)
  simpa only [he] using (show SafeFlat b 0 0 H (C a) from hH).allRows 0

lemma pairs_down (S : Subalgebra D E) {x y : S} (h : PairPowers D x.val y.val) :
    PairPowers D x y := by
  intro n
  apply LinearIndependent.of_comp S.val.toLinearMap
  simpa only [Function.comp_def,AlgHom.toLinearMap_apply,map_mul,map_pow,Subalgebra.val_apply]
    using h n

set_option maxHeartbeats 1600000 in
lemma pairfield_sparse [IsFractionRing A L]
    (b : Basis (Fin d) F[X] A)
    (hc : ∀ p : F[X], aeval (algebraMap F[X] L X) p = algebraMap F[X] L p)
    (hu : u^(Fintype.card F^e) = algebraMap F[X] L X)
    (ha : finrank K (Algebra.adjoin K {a}) ≤ e)
    (hb : finrank K (Algebra.adjoin K {c}) ≤ e)
    (hJ : Simultaneous a c J) (hs : ∀ n, Set.InjOn (fun s : Spot F A => s.p) ↑(J n))
    (hpair : PairField F (algebraMap F[X] L) a c) :
    SparseCount (Fintype.card F) (fun n => (J n).card) := by
  obtain ⟨E,hE,D,hD,hDE,σ,T,Z,x,y,hr,hT,hZ,hsc,hx,hy,hpair⟩ := hpair
  have hi := field_base_inj F K L
  have hreg (d : D) : AllRows F A (σ (algebraMap D E d)) :=
    fun J _ => small_regular J hi hr.2 (hsc d)
  let S := rowDomain σ hreg
  let x' : S := ⟨x,show AllRows F A (σ x) by rw [hx]; exact car_rows (K := K) b hi a⟩
  let y' : S := ⟨y,show AllRows F A (σ y) by rw [hy]; exact car_rows (K := K) b hi c⟩
  let τ := σ.comp S.val.toRingHom
  have hp : PairPowers D x' y' := pairs_down S (powers_of_pair hpair)
  have hn (z : S) (hne : z ≠ 0) (v : ℕ → L) (he : τ z = seqGerm v) :
      ∀ᶠ m in atTop, v m ≠ 0 := hr.2 z.val v he (fun hh => hne (Subtype.ext hh))
  apply pair_estimate (b := b) (T := T) (Z := Z) (σ := τ) hp hi hu hJ hs
    (fun z => z.property) hn hT hZ hx hy
  · exact fun i => slope_scalar b hi hr.2 (hsc i)
  · change ∃ U H, Slope b U H (σ x)
    rw [hx]
    exact car_slope (K := K) hi b a
  · change ∃ U H, Slope b U H (σ y)
    rw [hy]
    exact car_slope (K := K) hi b c
  · exact fun j => ⟨build_jet b hi hc hu ha hr S (fun _ h => h) j,
      build_jet b hi hc hu hb hr S (fun _ h => h) j⟩

end
end LCResearch

/-
25. Exclude affine dependence for distinct values.
For conjugate roots in an affine relation the slope has finite order,
hence is constant. At a sufficiently large prime the cleared relation
on inputs is exact. Monicity forces slope one, so the resulting
translation preserves f.
-/

namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical
noncomputable section

variable {F K L : Type} [Field F] [Field K] [Field L]
    [Algebra F[X] K] [IsFractionRing F[X] K] [Algebra K L] [Algebra F[X] L]
    [IsScalarTower F[X] K L] {f : F[X][X]} {a b : L}

lemma root_irred (K : Type) [Field K] [Algebra F[X] K] [IsFractionRing F[X] K]
    (hf : Irreducible f) (hd : 2 ≤ f.natDegree) : Irreducible (f.map (algebraMap F[X] K)) :=
  ((hf.isPrimitive (by omega)).irreducible_iff_irreducible_map_fraction_map (K := K)).mp hf

lemma divides_root {p q : K[X]} (hp : Irreducible p) (ha : aeval a p = 0)
    (hq : aeval a q = 0) : p ∣ q := by
  by_contra hn
  obtain ⟨g,h,he⟩ := hp.coprime_iff_not_dvd.mpr hn
  have hh := congrArg (aeval a) he
  rw [map_add,map_mul,map_mul,ha,hq,mul_zero,mul_zero,zero_add,map_one] at hh
  exact zero_ne_one hh

lemma translation_value (K : Type) [Field K] [Algebra F[X] K] [IsFractionRing F[X] K]
    [Algebra K L] [IsScalarTower F[X] K L]
    (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (ha : aeval a f = 0) (hb : aeval b f = 0) {u v : F[X]}
    (he : b-a = algebraMap F[X] L (v-u)) : f.eval u = f.eval v := by
  let π := algebraMap F[X] K
  have hi := IsFractionRing.injective F[X] K
  let g := f.comp (X+C (v-u))
  have hq : aeval a g = 0 := by
    unfold g
    rw [aeval_comp,map_add,aeval_X,aeval_C,← he,add_sub_cancel]
    exact hb
  have hdiv : f.map π ∣ g.map π := divides_root (a := a) (root_irred K hf hd)
    (by rwa [aeval_map_algebraMap]) (by rwa [aeval_map_algebraMap])
  have hh := eq_of_dvd_of_natDegree_le_of_leadingCoeff hdiv
    (by rw [natDegree_map_eq_of_injective hi,natDegree_map_eq_of_injective hi]
        simp only [g,natDegree_comp,natDegree_X_add_C,mul_one,le_refl])
    (by rw [leadingCoeff_map_of_injective hi,leadingCoeff_map_of_injective hi]
        unfold g
        rw [leadingCoeff_comp (by rw [natDegree_X_add_C]; exact one_ne_zero),
          leadingCoeff_X_add_C,one_pow,mul_one])
  have hv := congrArg (eval u) (Polynomial.map_injective π hi hh)
  simpa [g] using hv

end
end LCResearch

namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical
noncomputable section

variable {F K L : Type} [Field F] [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] {a b : L}

lemma aut_scale {m c : K} (ha : a ≠ b) (σ : L ≃ₐ[K] L) (hs : σ a = b)
    (he : b = algebraMap K L m*a + algebraMap K L c) :
    ∃ i : ℕ, 0 < i ∧ m^i = 1 := by
  have he' : σ (b-a) = algebraMap K L m * (b-a) := by
    have h := congrArg σ he
    rw [map_add,map_mul,σ.commutes,σ.commutes,hs] at h
    rw [map_sub,hs,h]
    linear_combination -he
  have iter (i : ℕ) : (σ^i) (b-a) = algebraMap K L (m^i)*(b-a) := by
    induction i with
    | zero => rw [pow_zero,pow_zero,AlgEquiv.one_apply,map_one,one_mul]
    | succ i ih =>
      rw [pow_succ',AlgEquiv.mul_apply,ih,map_mul,σ.commutes,he',pow_succ,map_mul,mul_assoc]
  refine ⟨orderOf σ,orderOf_pos _,?_⟩
  have h := iter (orderOf σ)
  rw [pow_orderOf_eq_one, AlgEquiv.one_apply] at h
  apply (algebraMap K L).injective
  apply mul_right_cancel₀ (sub_ne_zero.mpr ha.symm)
  rw [map_one,one_mul,← h]

lemma integral_scale (F : Type) [Field F] [Algebra F[X] K] [IsFractionRing F[X] K]
    {m : K} {i : ℕ} (hi : 0 < i) (he : m^i = 1) :
    ∃ c : F, algebraMap F[X] K (C c) = m := by
  have h : IsIntegral F[X] m := IsIntegral.of_pow hi (by rw [he]; exact isIntegral_one)
  obtain ⟨g,rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h
  have hg : g^i = 1 := IsFractionRing.injective F[X] K (by rw [map_pow,he,map_one])
  have hd := congrArg natDegree hg
  rw [natDegree_pow,natDegree_one,mul_eq_zero] at hd
  exact ⟨_,congrArg _ (eq_C_of_natDegree_eq_zero (hd.resolve_left hi.ne')).symm⟩

variable [Algebra F[X] K] [IsFractionRing F[X] K] [Algebra F[X] L] [IsScalarTower F[X] K L]
    [Normal K L] {f : F[X][X]}

lemma root_degree (K : Type) [Field K] [Algebra F[X] K] [IsFractionRing F[X] K]
    [Algebra K L] [IsScalarTower F[X] K L] [FiniteDimensional K L]
    (hf : f ≠ 0) (ha : aeval a f = 0) :
    finrank K (Algebra.adjoin K {a}) ≤ f.natDegree := by
  have he : aeval a (f.map (algebraMap F[X] K)) = 0 := by rw [aeval_map_algebraMap,ha]
  have hne := (Polynomial.map_ne_zero_iff (IsFractionRing.injective F[X] K)).mpr hf
  rw [(Algebra.adjoin.powerBasis (IsIntegral.of_finite K a)).finrank,
    Algebra.adjoin.powerBasis_dim]
  exact (natDegree_le_of_dvd (minpoly.dvd K a he) hne).trans natDegree_map_le

lemma relation_scale (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (ha : aeval a f = 0) (hb : aeval b f = 0) (hne : a ≠ b)
    {v w z : K} (hn : v ≠ 0 ∨ w ≠ 0)
    (he : algebraMap K L v * a + algebraMap K L w * b = algebraMap K L z) :
    ∃ (c : F) (g : K), b - algebraMap F[X] L (C c) * a = algebraMap K L g := by
  have hp := root_irred K hf hd
  have hc : IsConjRoot K b a := by
    exact (minpoly.eq_of_irreducible hp (x := b) (by rw [aeval_map_algebraMap,hb])).symm.trans
      (minpoly.eq_of_irreducible hp (x := a) (by rw [aeval_map_algebraMap,ha]))
  obtain ⟨σ,hs⟩ := hc.exists_algEquiv
  have hw : w ≠ 0 := by
    intro h
    have hv := hn.resolve_right (not_not.mpr h)
    rw [h,map_zero,zero_mul,add_zero] at he
    have he' := congrArg σ he
    rw [map_mul,σ.commutes,σ.commutes,hs] at he'
    exact hne (mul_left_cancel₀ ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hv)
      (he.trans he'.symm))
  have hw' := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hw
  have hlin : b = algebraMap K L (-v/w)*a + algebraMap K L (z/w) := by
    rw [map_div₀,map_neg,map_div₀]
    field_simp
    linear_combination he
  obtain ⟨i,hi,hpow⟩ := aut_scale hne σ hs hlin
  obtain ⟨c,hc⟩ := integral_scale F hi hpow
  exact ⟨c,z/w,by rw [IsScalarTower.algebraMap_apply F[X] K L,hc,hlin,add_sub_cancel_left]⟩

end
end LCResearch

namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical
noncomputable section

variable {F K L : Type} [Field F] [Field K] [Field L]
    [Algebra F L] [Algebra F[X] K] [IsFractionRing F[X] K] [Algebra K L] [Algebra F[X] L]
    [IsScalarTower F[X] K L] [FiniteDimensional K L] [Normal K L]
    {f : F[X][X]} {a b : L}

lemma dependent_form (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (ha : aeval a f = 0) (hb : aeval b f = 0)
    (hc : ∀ p : F[X], aeval (algebraMap F[X] L X) p = algebraMap F[X] L p)
    (hr : ¬RootFree F K (algebraMap F[X] L X) a b) :
    ∃ (c : F) (D H : F[X]), D ≠ 0 ∧
      algebraMap F[X] L D * (b - algebraMap F[X] L (C c) * a) = algebraMap F[X] L H := by
  by_cases h : a = b
  · exact ⟨1,1,0,one_ne_zero,by simp [h]⟩
  unfold RootFree at hr
  push Not at hr
  obtain ⟨v,w,hn,z,hz⟩ := hr
  have hi := IsFractionRing.injective F[X] K
  have hn' : algebraMap F[X] K v ≠ 0 ∨ algebraMap F[X] K w ≠ 0 := by
    rwa [map_ne_zero_iff _ hi,map_ne_zero_iff _ hi]
  rw [hc,hc,IsScalarTower.algebraMap_apply F[X] K L,IsScalarTower.algebraMap_apply F[X] K L w] at hz
  obtain ⟨c,g,hg⟩ := relation_scale hf hd ha hb h hn' hz.symm
  obtain ⟨H,D,hD,he⟩ := IsFractionRing.div_surjective F[X] g
  have hd0 := nonZeroDivisors.ne_zero hD
  have h' := (div_eq_iff ((map_ne_zero_iff _ hi).mpr hd0)).mp he
  refine ⟨c,D,H,hd0,?_⟩
  rw [hg,IsScalarTower.algebraMap_apply F[X] K L D,IsScalarTower.algebraMap_apply F[X] K L H,
    h',map_mul,mul_comm]

lemma monic_offset {u v D H : F[X]} {c : F} {n : ℕ} (hD : D ≠ 0) (hn : H.natDegree < n)
    (hu : u.Monic ∧ u.natDegree = n) (hv : v.Monic ∧ v.natDegree = n)
    (he : D*(v-C c*u) = H) : c = 1 := by
  have hlt : (v-C c*u).natDegree < n := by
    by_cases h : H = 0
    · rw [h] at he
      rw [(mul_eq_zero.mp he).resolve_left hD,natDegree_zero]
      omega
    exact (natDegree_le_of_dvd (dvd_of_mul_left_eq _ he) h).trans_lt hn
  have h0 := coeff_eq_zero_of_natDegree_lt hlt
  have cu : u.coeff n = 1 := by rw [← hu.2,coeff_natDegree,hu.1]
  have cv : v.coeff n = 1 := by rw [← hv.2,coeff_natDegree,hv.1]
  rw [coeff_sub,coeff_C_mul,cu,cv,mul_one,sub_eq_zero] at h0
  exact h0.symm

variable {A : Type} [CommRing A] [IsDedekindDomain A] [Algebra F[X] A]
    [Module.Finite F[X] A] [Module.Free F[X] A] [Algebra A L]
    [IsScalarTower F[X] A L] [IsFractionRing A L]

def MatchAt (s : Spot F A) (a : L) (u : F[X]) :=
  Vn s 1 (a - algebraMap F[X] L u)

omit [Algebra F L] [Algebra F[X] K] [IsFractionRing F[X] K] [Algebra K L]
    [IsScalarTower F[X] K L] [FiniteDimensional K L] [Normal K L] in
lemma read_relation {c : F} {D H : F[X]} {n : ℕ} {s : Spot F A} {u v : F[X]}
    (he : algebraMap F[X] L D * (b - algebraMap F[X] L (C c) * a) = algebraMap F[X] L H)
    (hu : u.natDegree = n) (hv : v.natDegree = n)
    (hp : n+(D.natDegree+H.natDegree) < s.p.natDegree)
    (hma : MatchAt s a u) (hmb : MatchAt s b v) : D*(v-C c*u) = H := by
  have hdiv : s.p ∣ H-D*(v-C c*u) := by
    apply base_dvd (L := L)
    rw [map_sub,map_mul,map_sub,map_mul,← he,← mul_sub]
    apply vn_mul_reg (base_reg _ _)
    rw [show b - algebraMap F[X] L (C c) * a -
        (algebraMap F[X] L v - algebraMap F[X] L (C c) * algebraMap F[X] L u) =
        (b-algebraMap F[X] L v) - algebraMap F[X] L (C c) * (a-algebraMap F[X] L u) by ring]
    exact Vn.sub hmb (vn_mul_reg (base_reg _ _) hma)
  by_contra h
  have hh := natDegree_le_of_dvd hdiv (sub_ne_zero.mpr (Ne.symm h))
  have hj : (v-C c*u).natDegree ≤ n :=
    (natDegree_sub_le _ _).trans (max_le hv.le ((natDegree_C_mul_le _ _).trans hu.le))
  exact hp.not_ge (hh.trans ((natDegree_sub_le _ _).trans (max_le (by omega)
    (natDegree_mul_le.trans (by omega)))))

lemma dependent_cutoff (A : Type) [CommRing A] [IsDedekindDomain A] [Algebra F[X] A]
    [Module.Finite F[X] A] [Module.Free F[X] A] [Algebra A L]
    [IsScalarTower F[X] A L] [IsFractionRing A L]
    (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (ha : aeval a f = 0) (hb : aeval b f = 0)
    (hc : ∀ p : F[X], aeval (algebraMap F[X] L X) p = algebraMap F[X] L p)
    (hr : ¬RootFree F K (algebraMap F[X] L X) a b) :
    ∃ B : ℕ, ∀ n > B, ∀ s : Spot F A, n+B < s.p.natDegree →
      ∀ u v : F[X], (u.Monic ∧ u.natDegree = n) → (v.Monic ∧ v.natDegree = n) →
      MatchAt s a u → MatchAt s b v → f.eval u = f.eval v := by
  obtain ⟨c,D,H,hD,he⟩ := dependent_form hf hd ha hb hc hr
  refine ⟨D.natDegree+H.natDegree,fun n hn s hs u v hu hv hma hmb => ?_⟩
  have h := read_relation he hu.2 hv.2 hs hma hmb
  have hc' := monic_offset hD (by omega) hu hv h
  rw [hc',C_1,one_mul] at h
  rw [hc',C_1,map_one,one_mul,← h,map_mul] at he
  exact translation_value K hf hd ha hb (mul_left_cancel₀
    ((map_ne_zero_iff _ (field_base_inj F K L)).mpr hD) he)

end
end LCResearch

/-
26. From a divisor to a hit.
Clear one common denominator of the finite root set. At the same
selected place, factor both evaluations into regular linear factors.
The Carlitz denominators are units up to index n.
-/

namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical
noncomputable section

variable {F A L : Type} [Field F] [CommRing A] [IsDedekindDomain A]
    [Algebra F[X] A] [Module.Finite F[X] A] [Module.Free F[X] A] [Field L]
    [Algebra A L] [IsFractionRing A L] {s : Spot F A} {x y : L}

lemma vn_mul_prime (hx : Vn s 0 x) (hy : Vn s 0 y) (h : Vn s 1 (x*y)) :
    Vn s 1 x ∨ Vn s 1 y := by
  obtain ⟨b,hb,a,_,he⟩ := hx
  obtain ⟨d,hd,c,_,hf⟩ := hy
  have hv := vn_mul_reg (vn_regular s (b*d)) h
  rw [map_mul,mul_mul_mul_comm,he,hf,← map_mul] at hv
  have hmem := vn_mem hv
  rw [pow_one] at hmem
  rcases s.prime.mem_or_mem hmem with ha | hc
  · exact Or.inl ⟨b,hb,a,by rwa [pow_one],he⟩
  · exact Or.inr ⟨d,hd,c,by rwa [pow_one],hf⟩

lemma vn_product (r : Multiset L) (z : L) (hz : Vn s 0 z)
    (hr : ∀ a ∈ r, Vn s 0 a) :
    Vn s 0 (r.map (fun a => z-a)).prod ∧
      (Vn s 1 (r.map (fun a => z-a)).prod → ∃ a ∈ r, Vn s 1 (a-z)) := by
  induction r using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero,Multiset.prod_zero]
    refine ⟨vn_one s,fun h => ?_⟩
    have hn : Vn s 1 (algebraMap A L 1) := by rwa [map_one]
    exact (s.prime.one_notMem (by simpa only [pow_one] using vn_mem hn)).elim
  | @cons a r ih =>
    obtain ⟨h0,h1⟩ := ih (fun u hu => hr u (Multiset.mem_cons_of_mem hu))
    have ha := hz.sub (hr a (Multiset.mem_cons_self _ _))
    rw [Multiset.map_cons,Multiset.prod_cons]
    refine ⟨vn_mul_reg ha h0,fun h => ?_⟩
    rcases vn_mul_prime ha h0 h with h' | h'
    · exact ⟨a,Multiset.mem_cons_self _ _,by simpa only [neg_sub] using h'.neg⟩
    obtain ⟨a',ha',hv⟩ := h1 h'
    exact ⟨a',Multiset.mem_cons_of_mem ha',hv⟩

variable [Algebra F[X] L] [IsScalarTower F[X] A L] {f : F[X][X]}

omit [IsFractionRing A L] in
lemma roots_regular {K : Type} [Field K] [Algebra F[X] K] [IsFractionRing F[X] K]
    [Algebra K L] [IsScalarTower F[X] K L] [FiniteDimensional K L]
    [IsIntegralClosure A F[X] L] (R : Finset L) :
    ∃ B : ℕ, ∀ s : Spot F A, B < s.p.natDegree → ∀ a ∈ R, Vn s 0 a := by
  obtain ⟨D,hD,hi⟩ := exists_integral_multiples F[X] K R
  refine ⟨D.natDegree,fun s hs a ha => ?_⟩
  let z := IsIntegralClosure.mk' A (D • a) (hi a ha)
  have hn : ¬ s.p ∣ D := fun h => hs.not_ge (natDegree_le_of_dvd h hD)
  refine ⟨algebraMap F[X] A D,mt (s.base _).mp hn,z,by simp,?_⟩
  rw [← IsScalarTower.algebraMap_apply F[X] A L,
    show algebraMap A L z = D • a from IsIntegralClosure.algebraMap_mk' _ _ _,Algebra.smul_def]

lemma match_root (hf : f ≠ 0) (hi : Function.Injective (algebraMap F[X] L))
    (hs : (f.map (algebraMap F[X] L)).Splits)
    (hd : f.leadingCoeff.natDegree < s.p.natDegree)
    (hr : ∀ a ∈ (f.map (algebraMap F[X] L)).roots.toFinset, Vn s 0 a)
    {u : F[X]} (hp : s.p ∣ f.eval u) :
    ∃ a ∈ (f.map (algebraMap F[X] L)).roots.toFinset, MatchAt s a u := by
  have hn := leadingCoeff_ne_zero.mpr hf
  have hn' : ¬ s.p ∣ f.leadingCoeff := fun h => hd.not_ge (natDegree_le_of_dvd h hn)
  have hz := base_vanish (L := L) hp
  rw [← eval_map_apply,hs.eval_eq_prod_roots,leadingCoeff_map_of_injective hi] at hz
  have hh := vn_mul_reg (base_inv hn') hz
  rw [← mul_assoc,inv_mul_cancel₀ ((map_ne_zero_iff _ hi).mpr hn),one_mul] at hh
  obtain ⟨a,ha,h⟩ := (vn_product _ _ (base_reg _ _)
    (fun a ha => hr a (Multiset.mem_toFinset.mpr ha))).2 hh
  exact ⟨a,Multiset.mem_toFinset.mpr ha,h⟩

variable [Fintype F] [Algebra F L] {n : ℕ}

omit [IsFractionRing A L] in
lemma car_vanish (hn : n < s.p.natDegree) (h : Vn s 1 x) :
    Vn s 1 (car F (algebraMap F[X] L X) n x) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have hi := ih (by omega)
    have nd : ¬s.p ∣ X^(Fintype.card F^(n+1))-X := by
      rw [← Nat.card_eq_fintype_card]
      exact fun hh => hn.not_ge (Nat.le_of_dvd (Nat.succ_pos _)
        (s.good.1.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X hh))
    have hv := base_inv (L := L) nd
    rw [map_sub,map_pow] at hv
    rw [car_succ,div_eq_mul_inv,mul_comm]
    exact vn_mul_reg hv (((hi.pow _).of_le (by rw [one_mul]; exact Fintype.card_pos)).sub hi)

omit [IsFractionRing A L] in
lemma match_hit (hi : Function.Injective (algebraMap F[X] L))
    (hc : ∀ p : F[X], aeval (algebraMap F[X] L X) p = algebraMap F[X] L p)
    (hn : n < s.p.natDegree) {u : F[X]} (hu : u.Monic ∧ u.natDegree = n)
    (hm : MatchAt s x u) : HasHit x n s := by
  have h := car_vanish hn hm
  have he := car_monic (long_orbit_map (F := F) _ hi n) hu.1 hu.2
  rw [hc] at he
  rw [map_sub,he] at h
  exact h

end
end LCResearch

/-
27. Finish the count.
Choose one place per shared prime. A uniform cutoff works for every
dependent pair. Sum over the remaining finite set of pairs in the
splitting field of f times X^(q^d)-T.
-/

namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical
noncomputable section

lemma sparse_sum {I : Type} {q : ℕ} (w : I → ℕ → ℕ) (S : Finset I)
    (h : ∀ i ∈ S, SparseCount q (w i)) :
    SparseCount q (fun n => ∑ i ∈ S, w i n) := by
  induction S using Finset.induction_on with
  | empty => exact fun _ => Eventually.of_forall fun _ => by simp
  | @insert a S ha ih =>
    have hu := ih fun i hi => h i (mem_insert_of_mem hi)
    intro M
    filter_upwards [h a (mem_insert_self _ _) (2*M),hu (2*M)] with n hn hn'
    rw [sum_insert ha,mul_add]
    rw [mul_assoc] at hn hn'
    omega

variable {F A L : Type} [Field F] [CommRing A] [IsDedekindDomain A]
    [Algebra F[X] A] [Module.Finite F[X] A] [Module.Free F[X] A] [Field L]
    [Algebra A L]

lemma lift_spots (A : Type) [CommRing A] [IsDedekindDomain A]
    [Algebra F[X] A] [Module.Finite F[X] A] [Module.Free F[X] A]
    (S : Finset F[X]) (hS : ∀ p ∈ S, goodPrime p) :
    ∃ J : Finset (Spot F A), J.image Spot.p = S ∧ Set.InjOn (fun s : Spot F A => s.p) ↑J := by
  have h (p : S) := choose_spot A (hS p.val p.property)
  choose lift hl using h
  refine ⟨S.attach.image lift,?_,?_⟩
  · ext p
    rw [image_image,mem_image]
    constructor
    · rintro ⟨u,_,rfl⟩
      rw [Function.comp_apply,hl]
      exact u.property
    exact fun hp => ⟨⟨p,hp⟩,mem_attach _ _,hl _⟩
  · intro x hx y hy he
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    change (lift a).p = (lift b).p at he
    rw [hl,hl] at he
    exact congrArg lift (Subtype.ext he)

variable [Fintype F] [Algebra F L] [Algebra F[X] L]

def hitPairs (J : ℕ → Finset (Spot F A)) (i : L × L) (n : ℕ) :=
  (J n).filter fun s => HasHit i.1 n s ∧ HasHit i.2 n s

lemma cover_sparse (R : Finset (L × L)) (J : ℕ → Finset (Spot F A))
    (h : ∀ i ∈ R, SparseCount (Fintype.card F) (fun n => (hitPairs J i n).card))
    (hc : ∀ᶠ n in atTop, ∀ s ∈ J n, ∃ i ∈ R, HasHit i.1 n s ∧ HasHit i.2 n s) :
    SparseCount (Fintype.card F) (fun n => (J n).card) := by
  intro M
  filter_upwards [hc,sparse_sum (fun i n => (hitPairs J i n).card) R h M] with n hn hs
  have hle : J n ⊆ R.biUnion (fun i => hitPairs J i n) := by
    intro s hsn
    obtain ⟨i,hi,hh⟩ := hn s hsn
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hsn,hh⟩⟩
  exact (Nat.mul_le_mul_left M ((card_le_card hle).trans card_biUnion_le)).trans hs

end
end LCResearch

namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical
noncomputable section

variable {F A K L : Type} [Field F] [Field K] [Field L] [CommRing A] [IsDedekindDomain A]
    [Algebra F[X] A] [Module.Finite F[X] A] [Module.Free F[X] A] [Algebra A L]
    [Algebra F L] [Algebra F[X] L] [IsScalarTower F[X] A L] [IsFractionRing A L]
    [Algebra F[X] K] [IsFractionRing F[X] K] [Algebra K L] [IsScalarTower F[X] K L]
    [FiniteDimensional K L] [Normal K L] {f : F[X][X]}

lemma uniform_free (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (hc : ∀ p : F[X], aeval (algebraMap F[X] L X) p = algebraMap F[X] L p)
    (R : Finset L) (hR : ∀ a ∈ R, aeval a f = 0) :
    ∀ᶠ B : ℕ in atTop, ∀ i ∈ R ×ˢ R, ∀ n > B, ∀ s : Spot F A, n+B < s.p.natDegree →
      ∀ u v : F[X], (u.Monic ∧ u.natDegree = n) → (v.Monic ∧ v.natDegree = n) →
      MatchAt s i.1 u → MatchAt s i.2 v → f.eval u ≠ f.eval v →
      RootFree F K (algebraMap F[X] L X) i.1 i.2 := by
  rw [eventually_all_finset]
  intro i hi
  by_cases hr : RootFree F K (algebraMap F[X] L X) i.1 i.2
  · exact Eventually.of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ => hr
  obtain ⟨ha,hb⟩ := mem_product.mp hi
  obtain ⟨C,hC⟩ := dependent_cutoff A hf hd (hR _ ha) (hR _ hb) hc hr
  filter_upwards [eventually_ge_atTop C] with B hB
  intro n hn s hs u v hu hv h1 h2 hne
  exact (hne (hC n (by omega) s (by omega) u v hu hv h1 h2)).elim

variable [Fintype F] [IsIntegralClosure A F[X] L]

set_option maxHeartbeats 900000 in
lemma shared_cover (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (hs : (f.map (algebraMap F[X] L)).Splits)
    (hc : ∀ p : F[X], aeval (algebraMap F[X] L X) p = algebraMap F[X] L p) :
    ∃ (B : ℕ) (R : Finset (L × L)), f.leadingCoeff.natDegree ≤ B ∧
      (∀ i ∈ R, aeval i.1 f = 0 ∧ aeval i.2 f = 0 ∧
        RootFree F K (algebraMap F[X] L X) i.1 i.2) ∧
      ∀ n > B, ∀ s : Spot F A, s.p ∈ shared (values f n) (n+B) →
        ∃ i ∈ R, HasHit i.1 n s ∧ HasHit i.2 n s := by
  let U := (f.map (algebraMap F[X] L)).roots.toFinset
  have hi := field_base_inj F K L
  have hU (a) (ha : a ∈ U) : aeval a f = 0 := by
    rw [aeval_def,← eval_map]
    exact (mem_roots ((Polynomial.map_ne_zero_iff hi).mpr hf.ne_zero)).mp
      (Multiset.mem_toFinset.mp ha)
  obtain ⟨C,hC⟩ := roots_regular (F := F) (K := K) (A := A) U
  obtain ⟨B,hB⟩ := (uniform_free (K := K) (A := A) hf hd hc U hU).exists
  let R := (U ×ˢ U).filter fun i => RootFree F K (algebraMap F[X] L X) i.1 i.2
  refine ⟨B+C+f.leadingCoeff.natDegree,R,Nat.le_add_left _ _,?_,?_⟩
  · intro i hi'
    obtain ⟨hi'',hr⟩ := mem_filter.mp hi'
    exact ⟨hU _ (mem_product.mp hi'').1,hU _ (mem_product.mp hi'').2,hr⟩
  intro n hn s hsn
  obtain ⟨_,hp,z,hz,w,hw,hne,hpz,hpw⟩ := mem_filter.mp hsn
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
  have hm := mem_inputs.mp hu
  have hm' := mem_inputs.mp hv
  obtain ⟨a,ha,hm₁⟩ := match_root hf.ne_zero hi hs (by omega) (hC s (by omega)) hpz
  obtain ⟨b,hb,hm₂⟩ := match_root hf.ne_zero hi hs (by omega) (hC s (by omega)) hpw
  have hab : (a,b) ∈ U ×ˢ U := mem_product.mpr ⟨ha,hb⟩
  have he := hB (a,b) hab n (by omega) s (by omega) u v hm hm' hm₁ hm₂ hne
  exact ⟨(a,b),mem_filter.mpr ⟨hab,he⟩,match_hit hi hc (by omega) hm hm₁,
    match_hit hi hc (by omega) hm' hm₂⟩

end
end LCResearch

namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical Topology
noncomputable section

variable {F A L : Type} [Field F] [Fintype F] [Field L]
    [Algebra F L] [Algebra (RatFunc F) L] [IsScalarTower F (RatFunc F) L]
    [Algebra F[X] L] [IsScalarTower F[X] (RatFunc F) L]
    [FiniteDimensional (RatFunc F) L] [Normal (RatFunc F) L] {f : F[X][X]} {u : L}

set_option maxHeartbeats 1000000 in
lemma shared_sparse (A : Type) [CommRing A] [IsDedekindDomain A]
    [Algebra F[X] A] [Module.Finite F[X] A] [Module.Free F[X] A]
    [Algebra A L] [IsScalarTower F[X] A L] [IsFractionRing A L] [IsIntegralClosure A F[X] L]
    (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (hs : (f.map (algebraMap F[X] L)).Splits)
    (hu : u^(Fintype.card F^f.natDegree) = algebraMap F[X] L X)
    (hc : ∀ p : F[X], aeval (algebraMap F[X] L X) p = algebraMap F[X] L p) :
    ∃ B : ℕ, f.leadingCoeff.natDegree ≤ B ∧
      SparseCount (Fintype.card F) (fun n => (shared (values f n) (n+B)).card) := by
  obtain ⟨B,R,hbound,hR,hcov⟩ := shared_cover (K := RatFunc F) (A := A) hf hd hs hc
  let S (n : ℕ) := shared (values f n) (n+B)
  have hl (n : ℕ) := lift_spots A (S n) (fun _ h => shared_good h)
  choose J hJ hinj using hl
  have hm (n) (s) (h : s ∈ J n) : s.p ∈ shared (values f n) (n+B) := by
    rw [show shared (values f n) (n+B) = (J n).image Spot.p from (hJ n).symm]
    exact mem_image_of_mem _ h
  have hcard (n) : (shared (values f n) (n+B)).card = (J n).card :=
    (congrArg Finset.card (hJ n).symm).trans (card_image_of_injOn (hinj n))
  refine ⟨B,hbound,?_⟩
  simp only [hcard]
  apply cover_sparse R
  · intro i hi
    obtain ⟨ha,hb,hr⟩ := hR i hi
    have hj : Simultaneous i.1 i.2 (hitPairs J i) := by
      refine Eventually.of_forall fun n s h => ?_
      obtain ⟨h',h''⟩ := mem_filter.mp h
      exact ⟨(Nat.le_add_right n B).trans_lt (mem_filter.mp (hm n s h')).2.1,h''⟩
    have hj' (n) : Set.InjOn (fun s : Spot F A => s.p) ↑(hitPairs J i n) :=
      (hinj n).mono (show hitPairs J i n ⊆ J n from filter_subset _ _)
    exact pairfield_sparse (Module.finBasis F[X] A) hc hu
      (root_degree (RatFunc F) hf.ne_zero ha) (root_degree (RatFunc F) hf.ne_zero hb)
      hj hj' (carlitz_pair hr)
  · filter_upwards [eventually_gt_atTop B] with n hn
    exact fun s h => hcov n hn s (hm n s h)

set_option maxHeartbeats 1000000 in
lemma count_in_extension (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (hs : (f.map (algebraMap F[X] L)).Splits)
    (hu : u^(Fintype.card F^f.natDegree) = algebraMap F[X] L X) :
    ∃ B : ℕ, f.leadingCoeff.natDegree ≤ B ∧ Tendsto (collisionRate f B) atTop (𝓝 0) := by
  let K := RatFunc F
  let A := integralClosure F[X] L
  have : Module.Finite F[X] A := closure_finite F K L
  have : IsDedekindDomain A := closure_dedekind F K L
  have : IsFractionRing A L := IsIntegralClosure.isFractionRing_of_finite_extension F[X] K L A
  have : IsTorsionFree F[X] L :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (field_base_inj F K L)
  have : IsTorsionFree F[X] A := IsIntegralClosure.isTorsionFree F[X] L
  have : Free F[X] A := Module.free_of_finite_type_torsion_free'
  have : IsScalarTower F F[X] L := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply F (RatFunc F) L,
      IsScalarTower.algebraMap_apply F[X] (RatFunc F) L,Polynomial.algebraMap_eq,
      RatFunc.algebraMap_C]
    rfl
  have hc (p : F[X]) : aeval (algebraMap F[X] L X) p = algebraMap F[X] L p := by
    rw [aeval_algebraMap_apply,aeval_X_left_apply]
  obtain ⟨B,hbound,hB⟩ := shared_sparse A hf hd hs hu hc
  exact ⟨B,hbound,hB.limit Fintype.card_pos⟩

end
end LCResearch

namespace LCResearch
open Polynomial Filter
open scoped Classical Topology
noncomputable section

set_option maxHeartbeats 1200000 in
lemma collision_limit {F : Type} [Field F] [Fintype F] {f : F[X][X]}
    (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    ∃ B : ℕ, f.leadingCoeff.natDegree ≤ B ∧ Tendsto (collisionRate f B) atTop (𝓝 0) := by
  let K := RatFunc F
  let g := f.map (algebraMap F[X] K)
  let t := algebraMap F[X] K X
  let e := Fintype.card F ^ f.natDegree
  let r : K[X] := X ^ e - C t
  have he : 0 < e := by unfold e; positivity
  have hg : g ≠ 0 := (Polynomial.map_ne_zero_iff (IsFractionRing.injective F[X] K)).mpr hf.ne_zero
  have hr : r ≠ 0 := X_pow_sub_C_ne_zero he t
  let L := (g*r).SplittingField
  have hs : ((g*r).map (algebraMap K L)).Splits := SplittingField.splits _
  rw [Polynomial.map_mul,splits_mul
    ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr hg)
    ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr hr)] at hs
  obtain ⟨hsg,hsr⟩ := hs
  have hs' : (f.map (algebraMap F[X] L)).Splits := by
    rw [IsScalarTower.algebraMap_eq F[X] K L,← Polynomial.map_map]
    exact hsg
  have hr' : (r.map (algebraMap K L)).degree ≠ 0 := by
    intro h
    have hh := natDegree_eq_of_degree_eq_some (n := 0) h
    rw [natDegree_map_eq_of_injective (algebraMap K L).injective,
      show r.natDegree = e from natDegree_X_pow_sub_C] at hh
    exact he.ne' hh
  obtain ⟨u,hu⟩ := hsr.exists_eval_eq_zero hr'
  have hu' : u^e = algebraMap F[X] L X := by
    change eval u ((X^e - C t).map (algebraMap K L)) = 0 at hu
    rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,
      eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] at hu
    rw [IsScalarTower.algebraMap_apply F[X] K L]
    exact hu
  exact count_in_extension hf hd hs' hu'

end
end LCResearch

/-
28. Identify the two constructions with the fixed definitions.
Taking an image removes duplicate values without affecting the LCM.
The symmetry set enumerates precisely the translations counted in the
normalizing factor.
-/

namespace LCResearch
open Polynomial OMA.S_arxiv_2310_04164
open scoped Classical

lemma board_lcm {F : Type} [Field F] [Fintype F] (f : F[X][X]) (n : ℕ) :
    (values f n).lcm id = valueLCM f n := by
  rw [values,inputs,box,Finset.image_image,Finset.image_image,Finset.lcm_image]
  rfl

lemma board_translations {F : Type} [Field F] {f : F[X][X]} (hd : 0 < f.natDegree) :
    (symmetries f).card = translationCount f := by
  have e : ↥(symmetries f) ≃ {g : F[X] // f.comp (X + C g) = f} :=
    Equiv.subtypeEquivRight fun _ => mem_symmetries hd
  rw [translationCount,← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

end LCResearch

open LCResearch
theorem OMA.solution : type_of% @OMA.S_arxiv_2310_04164.main := by
  intro F _ _ f hf hd
  obtain ⟨B,_,hB⟩ := collision_limit hf hd
  have h := (main_equiv_count hf hd (small_estimate hf hd B)).mpr hB
  simpa only [board_lcm,threshold,board_translations (show 0 < f.natDegree by omega)] using h
