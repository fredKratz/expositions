import OMAStatements.S_arxiv_2608_11378

open scoped BigOperators ENNReal NNReal
open Finset MeasureTheory

namespace OMA.S_arxiv_2608_11378

private abbrev Site := Fin 16
private abbrev Sample := Site → Fin 3
private def before : List Bool := [true, false, true, true, false, false]
private def after : List Bool := [true, true, true, false, false, false]

private def value (a : Fin 3) : ℤ := if a = 0 then 2 else if a = 1 then 3 else 0

private def good (p : List Bool) (f : Sample) : Bool :=
  (paths 3).all fun q => decide (score 3 (value ∘ f) q ≤ score 3 (value ∘ f) p)

private def contrast (f : Sample) : ℤ :=
  (if good before f then 1 else 0) - (if good after f then 1 else 0)

private def mark (b : Bool) : Fin 3 := if b then 1 else 2

private def one (x : Site) (b : Bool) : Sample :=
  fun i => if i = x then mark b else 0

private def two (x y : Site) (a b : Bool) : Sample :=
  fun i => if i = x then mark a else if i = y then mark b else 0

private def contrast1 (x : Site) : ℤ := contrast (one x true) + 10 * contrast (one x false)

private def contrast2 (x y : Site) : ℤ :=
  if x < y then
    contrast (two x y true true) + 10 * contrast (two x y true false) +
    10 * contrast (two x y false true) + 100 * contrast (two x y false false)
  else 0

private theorem bump : IsBump before after := by
  refine ⟨true, [], [], 1, 1, 2, 2, ?_⟩
  decide

private theorem before_mem : before ∈ paths 3 := by decide
private theorem after_mem : after ∈ paths 3 := by decide

private theorem contrast_zero : contrast (fun _ => 0) = 0 := by decide

-- Only configurations with at most two exceptional vertices are evaluated.
-- The factors 10 and 100 reflect the relative probability of a low weight.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem contrast_one_sum : ∑ x : Site, contrast1 x = 0 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem contrast_two_sum : ∑ x : Site, ∑ y : Site, contrast2 x y = 4 := by decide +kernel

private noncomputable def rare : ℝ≥0 := 1 / 10 ^ 12
private noncomputable def common : ℝ≥0 := 999999999989 / 10 ^ 12

private noncomputable def atom (a : Fin 3) : ℝ≥0 :=
  if a = 0 then common else if a = 1 then rare else 10 * rare

private noncomputable def pmf : PMF (Fin 3) :=
  PMF.ofFintype (fun a => (atom a : ℝ≥0∞)) (by
    rw [← ENNReal.ofNNReal_finsetSum]
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    norm_num [Fin.sum_univ_three, atom, rare, common, h20, h21])

private noncomputable def law : Measure (Fin 3) := pmf.toMeasure

private noncomputable instance law_isProb : IsProbabilityMeasure law := by
  unfold law
  infer_instance

private noncomputable def weight (a : Fin 3) : ℝ := value a

private def active (f : Sample) : Finset Site := univ.filter fun i => f i ≠ 0

private def low (k : ℕ) : Finset Sample := univ.filter fun f => (active f).card = k

private def twos (f : Sample) : Finset Site := univ.filter fun i => f i = 2

private noncomputable def massAt (k : ℕ) : ℝ :=
  (common : ℝ) ^ (16 - k) * (rare : ℝ) ^ k

private noncomputable def mass (f : Sample) : ℝ :=
  massAt (active f).card * 10 ^ (twos f).card

private theorem singletonMass (f : Sample) :
    (Measure.pi (fun _ : Site => law)).real {f} = mass f := by
  simp only [measureReal_def, Measure.pi_singleton, law,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    pmf, PMF.ofFintype_apply, ENNReal.toReal_prod, ENNReal.coe_toReal]
  have hatom (i : Site) : (atom (f i) : ℝ) =
      (if f i ≠ 0 then (rare : ℝ) else (common : ℝ)) *
        (if f i = 2 then 10 else 1) := by
    generalize f i = a
    have H (i : Fin 3) : (atom i : ℝ) =
        (if i ≠ 0 then (rare : ℝ) else (common : ℝ)) *
          (if i = 2 then 10 else 1) := by
      have h02 : (0 : Fin 3) ≠ 2 := by decide
      have h12 : (1 : Fin 3) ≠ 2 := by decide
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      fin_cases i
      · change (atom 0 : ℝ) = _
        simp [atom, h02]
      · change (atom 1 : ℝ) = _
        simp [atom, h10, h12]
      · change (atom 2 : ℝ) = _
        simp [atom, h20, h21, mul_comm]
    exact H a
  simp_rw [hatom, Finset.prod_mul_distrib]
  have hb : (∏ i : Site, if f i = 2 then (10 : ℝ) else 1) =
      (10 : ℝ) ^ (twos f).card := by
    rw [← Finset.prod_filter, Finset.prod_const]
    rfl
  rw [hb, mass]
  congr 1
  let s : Finset Site := active f
  rw [← Finset.prod_filter_mul_prod_filter_not univ (fun i => f i ≠ 0)]
  have hs : (univ.filter fun i => ¬ f i ≠ 0) = sᶜ := by
    ext i
    simp [s, active]
  rw [hs]
  change (∏ i ∈ s, if f i ≠ 0 then (rare : ℝ) else (common : ℝ)) *
    (∏ i ∈ sᶜ, if f i ≠ 0 then (rare : ℝ) else (common : ℝ)) = massAt s.card
  have hr : (∏ i ∈ s, if f i ≠ 0 then (rare : ℝ) else (common : ℝ)) =
      (rare : ℝ) ^ s.card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl ?_
    intro i hi
    have h : f i ≠ 0 := (Finset.mem_filter.mp hi).2
    simp [h]
  have hc : (∏ i ∈ sᶜ, if f i ≠ 0 then (rare : ℝ) else (common : ℝ)) =
      (common : ℝ) ^ (16 - s.card) := by
    rw [← show (sᶜ).card = 16 - s.card by rw [Finset.card_compl, Fintype.card_fin], ← Finset.prod_const]
    refine Finset.prod_congr rfl ?_
    intro i hi
    have h : f i = 0 := by simpa [s, active] using hi
    simp [h]
  rw [hr, hc, massAt, mul_comm]

private theorem flag_iff (p : List Bool) (f : Sample) :
    good p f = true ↔ isGeodesic 3 (weight ∘ f) p := by
  simp only [good, List.all_eq_true, decide_eq_true_eq, isGeodesic]
  have hs (q : List Bool) : score 3 (weight ∘ f) q =
      ((score 3 (value ∘ f) q : ℤ) : ℝ) := by
    simp [score, weight, Int.cast_list_sum, Function.comp_def, List.map_map]
  simp only [hs, Int.cast_le]

private theorem prob_eq (p : List Bool) :
    geodesicProb 3 law weight p =
      ∑ f : Sample, if good p f then mass f else 0 := by
  classical
  let A : Finset Sample := univ.filter fun f => good p f
  have hA : (A : Set Sample) = {f | isGeodesic 3 (weight ∘ f) p} := by
    ext f
    simpa [A] using flag_iff p f
  unfold geodesicProb
  rw [← hA, ← sum_measureReal_singleton A]
  simp only [A, sum_filter]
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs
  · exact singletonMass f
  · rfl

private theorem mark_ne_zero (b : Bool) : mark b ≠ 0 := by cases b <;> decide

private theorem mark_injective : Function.Injective mark := by
  intro a b h
  cases a <;> cases b <;> first | rfl | contradiction

private theorem exists_mark (a : Fin 3) (h : a ≠ 0) : ∃ b, mark b = a := by
  fin_cases a
  · exact (h rfl).elim
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

private theorem active_one (x : Site) (b : Bool) : active (one x b) = {x} := by
  ext i
  by_cases hi : i = x
  · simp [active, one, hi, mark_ne_zero]
  · simp [active, one, hi]

private theorem active_two (x y : Site) (a b : Bool) :
    active (two x y a b) = {x, y} := by
  ext i
  have hmem : i ∈ active (two x y a b) ↔ two x y a b i ≠ 0 :=
    ⟨fun hi => (Finset.mem_filter.mp hi).2, fun hi => Finset.mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  rw [hmem, mem_insert, mem_singleton]
  unfold two
  split_ifs <;> simp_all [mark_ne_zero]

private theorem active_zero : active (fun _ => 0) = ∅ := by simp [active]

private theorem zero_low : low 0 = {fun _ => 0} := by
  classical
  ext f
  simp only [low, mem_filter, mem_univ, true_and, mem_singleton, card_eq_zero]
  constructor
  · intro h
    funext i
    by_contra hi
    have : i ∈ active f := by simp [active, hi]
    simp [h] at this
  · rintro rfl
    exact active_zero

private def lowOne (z : Site × Bool) : {f // f ∈ low 1} :=
  ⟨one z.1 z.2, by simp [low, active_one]⟩

private theorem lowOne_bijective : Function.Bijective lowOne := by
  constructor
  · rintro ⟨x, a⟩ ⟨y, b⟩ h
    have hf : one x a = one y b := congrArg Subtype.val h
    have he : x = y := by
      simpa [active_one] using congrArg active hf
    subst y
    have hm : mark a = mark b := by
      simpa [one] using congrFun hf x
    rw [mark_injective hm]
  · intro f
    have hc : (active f.1).card = 1 := by simpa [low] using f.2
    obtain ⟨x, hx⟩ := card_eq_one.mp hc
    have hx0 : f.1 x ≠ 0 := by
      have : x ∈ active f.1 := by simp [hx]
      exact (mem_filter.mp this).2
    obtain ⟨b, hb⟩ := exists_mark (f.1 x) hx0
    refine ⟨(x, b), Subtype.ext (funext fun i => ?_)⟩
    by_cases hi : i = x
    · simp [lowOne, one, hi, hb]
    · have hzero : f.1 i = 0 := by
        by_contra h
        have : i ∈ active f.1 := by simp [active, h]
        simp [hx, hi] at this
      simp [lowOne, one, hi, hzero]

private abbrev OrderedPair := {t : Site × Site // t.1 < t.2}

private def lowTwo (z : OrderedPair × Bool × Bool) : {f // f ∈ low 2} :=
  ⟨two z.1.1.1 z.1.1.2 z.2.1 z.2.2, by
    simp [low, active_two, card_insert_of_notMem, ne_of_lt z.1.2]⟩

private theorem ordered_rep {s : Finset Site} (h : s.card = 2) :
    ∃ x y : Site, x < y ∧ s = {x, y} := by
  obtain ⟨x, y, hxy, hs⟩ := card_eq_two.mp h
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact ⟨x, y, hlt, hs⟩
  · exact ⟨y, x, hgt, by rw [hs, Finset.pair_comm]⟩

private theorem ordered_unique {x y u v : Site} (hxy : x < y) (huv : u < v)
    (h : ({x, y} : Finset Site) = {u, v}) : x = u ∧ y = v := by
  have hx : x = u ∨ x = v := by
    have : x ∈ ({u, v} : Finset Site) := by rw [← h]; simp
    simpa using this
  have hy : y = u ∨ y = v := by
    have : y ∈ ({u, v} : Finset Site) := by rw [← h]; simp
    simpa using this
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> subst_vars
  · exact (lt_irrefl _ hxy).elim
  · exact ⟨rfl, rfl⟩
  · exact (not_lt_of_gt hxy huv).elim
  · exact (lt_irrefl _ hxy).elim

private theorem lowTwo_bijective : Function.Bijective lowTwo := by
  constructor
  · rintro ⟨⟨⟨x, y⟩, hxy⟩, a, b⟩ ⟨⟨⟨u, v⟩, huv⟩, c, d⟩ h
    have hf : two x y a b = two u v c d := congrArg Subtype.val h
    obtain ⟨rfl, rfl⟩ := ordered_unique hxy huv (by simpa only [active_two] using congrArg active hf)
    have ha : mark a = mark c := by simpa [two] using congrFun hf x
    have hb : mark b = mark d := by
      simpa [two, ne_of_gt hxy] using congrFun hf y
    rw [mark_injective ha, mark_injective hb]
  · intro f
    have hc : (active f.1).card = 2 := by simpa [low] using f.2
    obtain ⟨x, y, hxy, he⟩ := ordered_rep hc
    have hn (i : Site) (hi : i ∈ ({x,y} : Finset Site)) : f.1 i ≠ 0 := by
      have hx : i ∈ active f.1 := he.symm ▸ hi
      exact (Finset.mem_filter.mp hx).2
    obtain ⟨a, ha⟩ := exists_mark (f.1 x) (hn x (by simp))
    obtain ⟨b, hb⟩ := exists_mark (f.1 y) (hn y (by simp))
    refine ⟨(⟨(x,y), hxy⟩, a, b), Subtype.ext (funext fun i => ?_)⟩
    by_cases hx : i = x
    · simp [lowTwo, two, hx, ha]
    by_cases hy : i = y
    · subst i
      simp [lowTwo, two, ne_of_gt hxy, hb]
    · have hzero : f.1 i = 0 := by
        by_contra h
        have : i ∈ active f.1 := by simp [active, h]
        simp [he, hx, hy] at this
      simp [lowTwo, two, hx, hy, hzero]

private theorem mem_twos (f : Sample) (i : Site) : i ∈ twos f ↔ f i = 2 :=
  ⟨fun hi => (Finset.mem_filter.mp hi).2, fun hi => Finset.mem_filter.mpr ⟨mem_univ i, hi⟩⟩

private def weightedContrast (f : Sample) : ℤ := 10 ^ (twos f).card * contrast f

private theorem twos_two (x y : Site) (a b : Bool) (h : x ≠ y) :
    (twos (two x y a b)).card = (if a then 0 else 1) + (if b then 0 else 1) := by
  have he : twos (two x y a b) = (if a then ∅ else {x}) ∪ (if b then ∅ else {y}) := by
    ext i
    rw [mem_twos]
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    by_cases hx : i = x
    · subst i
      cases a <;> cases b <;> simp [two, mark, h, h12]
    · by_cases hy : i = y
      · subst i
        cases a <;> cases b <;> simp [two, mark, Ne.symm h, h12]
      · cases a <;> cases b <;> simp [two, hx, hy, h02]
  rw [he]
  cases a <;> cases b <;> simp [h, card_insert_of_notMem]

private theorem twos_one (x : Site) (a : Bool) :
    (twos (one x a)).card = if a then 0 else 1 := by
  have he : twos (one x a) = if a then ∅ else {x} := by
    ext i
    rw [mem_twos]
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    by_cases hx : i = x <;> cases a <;> simp [one, mark, hx, h02, h12]
  rw [he]
  cases a <;> simp

private theorem smallInt0 : ∑ f ∈ low 0, weightedContrast f = 0 := by
  simp [zero_low, weightedContrast, contrast_zero]

private theorem smallInt1 : ∑ f ∈ low 1, weightedContrast f = 0 := by
  rw [← Finset.sum_coe_sort, ← (Equiv.ofBijective lowOne lowOne_bijective).sum_comp]
  rw [Fintype.sum_prod_type, ← contrast_one_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [lowOne, weightedContrast, twos_one, contrast1]

private theorem smallInt2 : ∑ f ∈ low 2, weightedContrast f = 4 := by
  classical
  rw [← Finset.sum_coe_sort, ← (Equiv.ofBijective lowTwo lowTwo_bijective).sum_comp]
  rw [Fintype.sum_prod_type]
  calc
    (∑ x : OrderedPair, ∑ b : Bool × Bool,
        weightedContrast (lowTwo (x, b)).1) =
        ∑ x : OrderedPair, contrast2 x.1.1 x.1.2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type]
      simp [lowTwo, weightedContrast, twos_two, ne_of_lt x.2, contrast2, x.2, add_assoc]
    _ = ∑ x ∈ (univ : Finset (Site × Site)) with x.1 < x.2, contrast2 x.1 x.2 := by
      rw [← Finset.sum_subtype_eq_sum_filter]
      simp
    _ = ∑ x : Site × Site, contrast2 x.1 x.2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x.1 < x.2 <;> simp [contrast2, hx]
    _ = 4 := by
      rw [Fintype.sum_prod_type]
      exact contrast_two_sum

private noncomputable def diffTerm (f : Sample) : ℝ := mass f * (contrast f : ℝ)

private theorem smallReal (k : ℕ) :
    (∑ f ∈ low k, diffTerm f) = massAt k * ((∑ f ∈ low k, weightedContrast f : ℤ) : ℝ) := by
  rw [Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f hf => ?_
  have hk : (active f).card = k := by simpa [low] using hf
  simp only [diffTerm, mass, hk, weightedContrast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    mul_assoc]

private theorem diff_eq :
    geodesicProb 3 law weight before - geodesicProb 3 law weight after =
      ∑ f : Sample, diffTerm f := by
  rw [prob_eq, prob_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  unfold diffTerm contrast
  cases good before f <;> cases good after f <;> simp

private def tailProfiles : Finset Sample := univ.filter fun f => 3 ≤ (active f).card

private theorem split_diff :
    (∑ f : Sample, diffTerm f) =
        (∑ f ∈ low 0, diffTerm f) + (∑ f ∈ low 1, diffTerm f) +
        (∑ f ∈ low 2, diffTerm f) + (∑ f ∈ tailProfiles, diffTerm f) := by
  simp only [low, tailProfiles, sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs <;> (try omega) <;> simp

private theorem mass_tail_le (f : Sample) (hf : f ∈ tailProfiles) :
    mass f ≤ (10 * (rare : ℝ)) ^ 3 := by
  set k := (active f).card with hk
  have hk3 : 3 ≤ k := by simpa [tailProfiles, hk] using hf
  have ht : (twos f).card ≤ k := by
    apply Finset.card_le_card
    intro i hi
    have h2 : f i = 2 := (mem_filter.mp hi).2
    simp [active, h2, show (2 : Fin 3) ≠ 0 by decide]
  have hc₀ : (0 : ℝ) ≤ common := by positivity
  have hc₁ : (common : ℝ) ≤ 1 := by norm_num [common]
  have hr₀ : (0 : ℝ) ≤ 10 * (rare : ℝ) := by positivity
  have hr₁ : 10 * (rare : ℝ) ≤ 1 := by norm_num [rare]
  calc
    mass f = (common : ℝ) ^ (16 - k) * ((rare : ℝ) ^ k * 10 ^ (twos f).card) := by
      rw [mass, massAt, ← hk, mul_assoc]
    _ ≤ (rare : ℝ) ^ k * 10 ^ (twos f).card := by
      apply mul_le_of_le_one_left (by positivity)
      simpa using pow_le_pow_left₀ hc₀ hc₁ (16 - k)
    _ ≤ (rare : ℝ) ^ k * 10 ^ k := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) ht) (by positivity)
    _ = (10 * (rare : ℝ)) ^ k := by rw [mul_pow, mul_comm]
    _ ≤ (10 * (rare : ℝ)) ^ 3 := pow_le_pow_of_le_one hr₀ hr₁ hk3

-- Every remaining configuration has probability at most the cube of the larger rare mass.
private theorem tail_lb :
    -((3 : ℝ) ^ 16 * (10 * (rare : ℝ)) ^ 3) ≤ ∑ f ∈ tailProfiles, diffTerm f := by
  have h₁ : ∀ f ∈ tailProfiles, -((10 * (rare : ℝ)) ^ 3) ≤ diffTerm f := by
    intro f hf
    have hm : 0 ≤ mass f := by unfold mass massAt; positivity
    have htail := mass_tail_le f hf
    unfold diffTerm contrast
    cases good before f <;> cases good after f <;> simp <;> linarith
  have hsum := Finset.sum_le_sum h₁
  have hcard := Finset.card_le_univ tailProfiles
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcard
  rw [Finset.sum_const, nsmul_eq_mul, mul_neg] at hsum
  refine le_trans ?_ hsum
  exact neg_le_neg (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity))

private theorem strict_reverse :
    geodesicProb 3 law weight after < geodesicProb 3 law weight before := by
  apply sub_pos.mp
  rw [diff_eq, split_diff, smallReal 0, smallReal 1, smallReal 2, smallInt0, smallInt1, smallInt2]
  simp only [Int.cast_zero, mul_zero, zero_add, Int.cast_ofNat]
  have hb := tail_lb
  have hpos : 0 < massAt 2 * 4 - ((3 : ℝ) ^ 16 * (10 * (rare : ℝ)) ^ 3) := by
    norm_num [massAt, common, rare]
  linarith

end OMA.S_arxiv_2608_11378

open OMA.S_arxiv_2608_11378 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2608_11378.main) := by
  intro h
  exact (not_lt_of_ge (h 3 (Fin 3) law weight (measurable_of_countable weight)
    before after before_mem after_mem (.single (Or.inl bump)))) strict_reverse
