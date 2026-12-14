import OMAStatements.S_mo_488744
import Mathlib.Data.Finite.Prod
import Mathlib.Order.FixedPoints
import Mathlib.Order.PiLex
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Topology.Order.IsLUB

namespace OMA.S_mo_488744

open Set TopologicalSpace Filter
open scoped Cardinal Ordinal Topology

universe u v w

noncomputable section

/-- The digits are the countable ordinals, in a carrier of the desired universe. -/
private abbrev Digit := (ω₁ : Ordinal.{w}).ToType
private abbrev Words := Lex (ℕ → Digit.{w})
private abbrev Line := WithTop (Words.{w})

private def digitOrd : Digit.{w} ≃o Iio (ω₁ : Ordinal.{w}) :=
  Ordinal.ToType.mk.symm

private theorem omegaOneLimit : Order.IsSuccLimit (ω₁ : Ordinal.{w}) := by
  rw [← Cardinal.ord_aleph]
  exact Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph _)

private def zeroDigit : Digit.{w} :=
  digitOrd.symm ⟨0, omegaOneLimit.pos⟩

private theorem digitOrd_lt (a : Digit.{w}) : (digitOrd a).val < ω₁ := (digitOrd a).prop

private def nextDigit (a : Digit.{w}) : Digit.{w} :=
  digitOrd.symm ⟨Order.succ (digitOrd a).val, omegaOneLimit.succ_lt (digitOrd_lt a)⟩

private theorem zeroDigit_le (a : Digit.{w}) : zeroDigit ≤ a := by
  apply digitOrd.le_iff_le.mp
  change (digitOrd (digitOrd.symm _)).val ≤ (digitOrd a).val
  rw [OrderIso.apply_symm_apply]
  exact bot_le

private theorem digitOrd_next (a : Digit.{w}) :
    (digitOrd (nextDigit a)).val = Order.succ (digitOrd a).val := by
  simp only [nextDigit, OrderIso.apply_symm_apply]

private theorem lt_nextDigit (a : Digit.{w}) : a < nextDigit a := by
  apply digitOrd.lt_iff_lt.mp
  change (digitOrd a).val < (digitOrd (nextDigit a)).val
  rw [digitOrd_next]
  exact Order.lt_succ _

private theorem le_of_lt_nextDigit {a b : Digit.{w}} (h : a < nextDigit b) : a ≤ b := by
  apply digitOrd.le_iff_le.mp
  have h' := digitOrd.lt_iff_lt.mpr h
  change (digitOrd a).val < (digitOrd (nextDigit b)).val at h'
  rw [digitOrd_next] at h'
  change (digitOrd a).val ≤ (digitOrd b).val
  exact Order.lt_succ_iff.mp h'

private theorem exists_digit_bound (a : ℕ → Digit.{w}) : ∃ b, ∀ n, a n < b := by
  let f : ℕ → Ordinal.{w} := fun n => Order.succ (digitOrd (a n)).val
  have h : (⨆ n, f n) < ω₁ :=
    Ordinal.iSup_lt_omega_one fun n => omegaOneLimit.succ_lt (digitOrd_lt (a n))
  let b : Digit.{w} := digitOrd.symm ⟨⨆ n, f n, h⟩
  refine ⟨b, fun n => digitOrd.lt_iff_lt.mp ?_⟩
  change (digitOrd (a n)).val < (digitOrd (digitOrd.symm ⟨⨆ n, f n, h⟩)).val
  rw [OrderIso.apply_symm_apply]
  exact (Order.lt_succ _).trans_le (Ordinal.le_iSup f n)

private theorem words_lt_iff {x y : Words.{w}} :
    x < y ↔ ∃ n : ℕ, (∀ i < n, ofLex x i = ofLex y i) ∧ ofLex x n < ofLex y n :=
  Iff.rfl

/-- Increment one digit and put zeroes after it. -/
private def bump (x : Words.{w}) (n : ℕ) : Words.{w} :=
  toLex fun i => if i < n then ofLex x i else
    if i = n then nextDigit (ofLex x n) else zeroDigit

private theorem bump_before (x : Words.{w}) {i n : ℕ} (h : i < n) :
    ofLex (bump x n) i = ofLex x i := by simp [bump, h]

private theorem bump_at (x : Words.{w}) (n : ℕ) :
    ofLex (bump x n) n = nextDigit (ofLex x n) := by simp [bump]

private theorem bump_after (x : Words.{w}) {i n : ℕ} (h : n < i) :
    ofLex (bump x n) i = zeroDigit := by
  simp [bump, Nat.not_lt.mpr h.le, h.ne']

private theorem lt_bump (x : Words.{w}) (n : ℕ) : x < bump x n := by
  exact words_lt_iff.mpr
    ⟨n, fun i hi => (bump_before x hi).symm, by rw [bump_at]; exact lt_nextDigit _⟩

private theorem bump_lt_of_lt {x y : Words.{w}} (h : x < y) :
    ∃ n, bump x n < y := by
  obtain ⟨k, hk, hxy⟩ := words_lt_iff.mp h
  refine ⟨k + 1, words_lt_iff.mpr ⟨k, fun j hj => ?_, ?_⟩⟩
  · exact (bump_before x (hj.trans (Nat.lt_succ_self _))).trans (hk _ hj)
  · rwa [bump_before x (Nat.lt_succ_self _)]

private theorem right_sequence (x : Line.{w}) (hx : x < ⊤) :
    ∃ d : ℕ → Line.{w}, (∀ n, x < d n) ∧ ∀ y, x < y → ∃ n, d n < y := by
  lift x to Words.{w} using hx.ne
  refine ⟨fun n => ↑(bump x n), fun n => WithTop.coe_lt_coe.mpr (lt_bump x n), ?_⟩
  intro y hy
  by_cases h : y = ⊤
  · subst y
    exact ⟨0, WithTop.coe_lt_top _⟩
  lift y to Words.{w} using h
  obtain ⟨n, hn⟩ := bump_lt_of_lt (WithTop.coe_lt_coe.mp hy)
  exact ⟨n, WithTop.coe_lt_coe.mpr hn⟩

/-- A bump has uncountable cofinality from the left. -/
private theorem left_bound_bump (x : Words.{w}) (n : ℕ) (z : ℕ → Line.{w})
    (hz : ∀ j, z j < (↑(bump x n) : Line.{w})) :
    ∃ y : Line.{w}, y < ↑(bump x n) ∧ ∀ j, z j ≤ y := by
  have hex (j : ℕ) : ∃ a : Words.{w}, z j = ↑a := by
    have hne : z j ≠ ⊤ := (lt_of_lt_of_le (hz j) le_top).ne
    exact WithTop.ne_top_iff_exists.mp hne |>.imp fun _ h => h.symm
  choose a ha using hex
  obtain ⟨b, hb⟩ := exists_digit_bound (fun j => ofLex (a j) (n + 1))
  let y : Words.{w} := toLex (Function.update (ofLex x) (n + 1) b)
  have hy (k : ℕ) (hk : k ≤ n) : ofLex y k = ofLex x k := by
    exact Function.update_of_ne (by omega) _ _
  refine ⟨↑y, WithTop.coe_lt_coe.mpr ?_, fun j => ?_⟩
  · exact words_lt_iff.mpr ⟨n, fun k hk => (hy k hk.le).trans (bump_before x hk).symm,
      by rw [hy n le_rfl, bump_at]; exact lt_nextDigit _⟩
  rw [ha j, WithTop.coe_le_coe]
  apply le_of_lt
  apply words_lt_iff.mpr
  obtain ⟨k, hk, hl⟩ := words_lt_iff.mp (WithTop.coe_lt_coe.mp (ha j ▸ hz j))
  have hkn : k ≤ n := by
    by_contra! h
    rw [bump_after x h] at hl
    exact (zeroDigit_le _).not_gt hl
  rcases hkn.lt_or_eq with h | rfl
  · exact ⟨k, fun i hi => (hk i hi).trans
      ((bump_before x (hi.trans h)).trans (hy i (hi.trans h).le).symm),
      by rwa [hy k h.le, ← bump_before x h]⟩
  have hle : ofLex (a j) k ≤ ofLex x k := by
    apply le_of_lt_nextDigit
    simpa only [bump_at] using hl
  have hp (i : ℕ) (hi : i < k) : ofLex (a j) i = ofLex y i :=
    (hk i hi).trans ((bump_before x hi).trans (hy i hi.le).symm)
  rcases hle.lt_or_eq with h | h
  · exact ⟨k, hp, by rwa [hy k le_rfl]⟩
  · refine ⟨k + 1, fun i hi => ?_, ?_⟩
    · rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with h' | rfl
      · exact hp i h'
      · exact h.trans (hy i le_rfl).symm
    · simpa only [y, ofLex_toLex, Function.update_self] using hb j

/-- Keep the words attaining the minimum possible next digit. -/
private def leastDigit (S : {s : Set Words.{w} // s.Nonempty}) (n : ℕ) : Digit.{w} :=
  (wellFounded_lt (α := Digit.{w})).min ((fun x : Words.{w} => ofLex x n) '' S.val) (S.prop.image _)

private def narrow (S : {s : Set Words.{w} // s.Nonempty}) (n : ℕ) :
    {s : Set Words.{w} // s.Nonempty} := by
  refine ⟨{x ∈ S.val | ofLex x n = leastDigit S n}, ?_⟩
  exact (wellFounded_lt (α := Digit.{w})).min_mem _ (S.prop.image _)

private def levels (S : {s : Set Words.{w} // s.Nonempty}) :
    ℕ → {s : Set Words.{w} // s.Nonempty}
  | 0 => S
  | n + 1 => narrow (levels S n) n

/-- For a nonempty family, successive minima of digits determine its lexicographic infimum. -/
private theorem words_has_glb (S : Set Words.{w}) (hS : S.Nonempty) : ∃ x, IsGLB S x := by
  let T := (⟨S, hS⟩ : {s : Set Words.{w} // s.Nonempty})
  let x : Words.{w} := toLex fun n => leastDigit (levels T n) n
  have hprefix (n : ℕ) (y : Words.{w}) :
      y ∈ (levels T n).val ↔ y ∈ S ∧ ∀ k < n, ofLex y k = ofLex x k := by
    induction n with
    | zero => simp [levels, T]
    | succ n ih =>
      change (y ∈ (levels T n).val ∧ ofLex y n = ofLex x n) ↔ _
      rw [ih]
      constructor
      · rintro ⟨⟨h, h'⟩, hn⟩
        exact ⟨h, fun k hk => ((Nat.lt_succ_iff.mp hk).lt_or_eq).elim (h' k) (fun e => e ▸ hn)⟩
      · rintro ⟨h, h'⟩
        exact ⟨⟨h, fun k hk => h' k (Nat.lt_succ_of_lt hk)⟩, h' n (Nat.lt_succ_self _)⟩
  refine ⟨x, ?_, ?_⟩
  · intro y hy
    by_contra! h
    obtain ⟨n, hn, hn'⟩ := words_lt_iff.mp h
    have hm : y ∈ (levels T n).val := (hprefix n y).2 ⟨hy, hn⟩
    exact (wellFounded_lt (α := Digit.{w})).not_lt_min _
      (mem_image_of_mem (fun z : Words.{w} => ofLex z n) hm) hn'
  · intro y hy
    by_contra! h
    obtain ⟨n, hn, hn'⟩ := words_lt_iff.mp h
    obtain ⟨z, hz⟩ := (levels T (n + 1)).prop
    obtain ⟨hzS, hz'⟩ := (hprefix (n + 1) z).mp hz
    exact (hy hzS).not_gt (words_lt_iff.mpr
      ⟨n, fun k hk => (hz' k (Nat.lt_succ_of_lt hk)).trans (hn k hk),
        (hz' n (Nat.lt_succ_self _)).trans_lt hn'⟩)

private theorem line_has_glb (S : Set Line.{w}) : ∃ x, IsGLB S x := by
  let T : Set Words.{w} := (fun x => (↑x : Line.{w})) ⁻¹' S
  by_cases h : T.Nonempty
  · obtain ⟨x, hx⟩ := words_has_glb T h
    refine ⟨(↑x : Line.{w}), ?_, ?_⟩
    · intro y hy
      by_cases ht : y = ⊤
      · subst y
        exact le_top
      lift y to Words.{w} using ht
      exact WithTop.coe_le_coe.mpr (hx.1 hy)
    · intro y hy
      obtain ⟨z, hz⟩ := h
      have ht : y ≠ ⊤ := ((hy hz).trans_lt (WithTop.coe_lt_top z)).ne
      lift y to Words.{w} using ht
      exact WithTop.coe_le_coe.mpr (hx.2 fun z hz => WithTop.coe_le_coe.mp (hy hz))
  · refine ⟨⊤, ?_, fun _ _ => le_top⟩
    intro y hy
    by_cases ht : y = ⊤
    · subst y
      exact le_rfl
    lift y to Words.{w} using ht
    exact (h ⟨y, hy⟩).elim

private instance : InfSet Line.{w} := ⟨fun S => (line_has_glb S).choose⟩

private instance : CompleteLattice Line.{w} where
  top := (⊤ : WithTop Words.{w})
  le_top := fun _ => le_top
  __ := completeLatticeOfInf _ fun S => (line_has_glb S).choose_spec

private instance : TopologicalSpace Line.{w} := Preorder.topology _
private instance : OrderTopology Line.{w} := ⟨rfl⟩

private theorem exists_left_bound_point {x y : Line.{w}} (h : x < y) :
    ∃ c ∈ Ioo x y, ∀ z : ℕ → Line.{w}, (∀ n, z n < c) →
      ∃ b < c, ∀ n, z n ≤ b := by
  have hx : x ≠ ⊤ := (h.trans_le le_top).ne
  lift x to Words.{w} using hx
  suffices ∃ n, (↑(bump x n) : Line.{w}) < y by
    obtain ⟨n, hn⟩ := this
    exact ⟨_, ⟨WithTop.coe_lt_coe.mpr (lt_bump x n), hn⟩, left_bound_bump x n⟩
  by_cases hy : y = ⊤
  · subst y
    exact ⟨0, WithTop.coe_lt_top _⟩
  lift y to Words.{w} using hy
  obtain ⟨n, hn⟩ := bump_lt_of_lt (WithTop.coe_lt_coe.mp h)
  exact ⟨n, WithTop.coe_lt_coe.mpr hn⟩

private instance : DenselyOrdered Line.{w} where
  dense _ _ h := by
    obtain ⟨c, hc, _⟩ := exists_left_bound_point h
    exact ⟨c, hc.1, hc.2⟩

/-- At the last crossing of a level of uncountable left cofinality, a decreasing
crossing would give a countable sequence cofinal below that level. -/
private theorem monotone_continuous_line {f : Line.{w} → Line.{w}} (hf : Continuous f) :
    Monotone f := by
  intro a b hab
  by_contra! h
  obtain ⟨c, hc, hbound⟩ := exists_left_bound_point h
  let S := Icc a b ∩ f ⁻¹' Ici c
  have hs : S.Nonempty := ⟨a, ⟨le_rfl, hab⟩, hc.2.le⟩
  have hclosed : IsClosed S := isClosed_Icc.inter (isClosed_Ici.preimage hf)
  let t := sSup S
  have ht : t ∈ S := (isLUB_sSup S).mem_of_isClosed hs hclosed
  have htb : t < b := lt_of_le_of_ne ht.1.2 fun e => hc.1.not_ge (e ▸ ht.2)
  obtain ⟨d, hd, hcoinitial⟩ := right_sequence t (htb.trans_le le_top)
  let e : ℕ → Line.{w} := fun n => min (d n) b
  have het (n : ℕ) : t < e n := lt_min_iff.mpr ⟨hd n, htb⟩
  have hef (n : ℕ) : f (e n) < c := by
    by_contra! h'
    have hs' : e n ∈ S := ⟨⟨ht.1.1.trans (het n).le, min_le_right _ _⟩, h'⟩
    have hle : e n ≤ sSup S := le_sSup hs'
    exact (het n).not_ge hle
  obtain ⟨q, hq, heq⟩ := hbound (f ∘ e) hef
  have hmem : f ⁻¹' Ioi q ∈ 𝓝 t :=
    (isOpen_Ioi.preimage hf).mem_nhds (hq.trans_le ht.2)
  obtain ⟨r, htr, hr⟩ := exists_Ico_subset_of_mem_nhds hmem ⟨b, htb⟩
  obtain ⟨n, hn⟩ := hcoinitial r htr
  exact (heq n).not_gt (hr ⟨(het n).le, (min_le_left _ _).trans_lt hn⟩)

private theorem finite_range_pair {ι : Type*} {A : Type*} {B : Type*} {a : ι → A} {b : ι → B}
    (ha : (range a).Finite) (hb : (range b).Finite) :
    (range fun i => (a i, b i)).Finite :=
  (ha.prod hb).subset (by rintro _ ⟨i, rfl⟩; exact ⟨mem_range_self i, mem_range_self i⟩)

/-- Every open neighborhood contains a box with finitely many distinct coordinate sets. -/
private theorem open_has_box {ι : Type u} {X : Type w} [TopologicalSpace X] {κ : Cardinal.{v}}
    {U : Set (ι → X)} (hU : @IsOpen _ (fineTopology κ) U) :
    ∀ x ∈ U, ∃ V : ι → Set X, (range V).Finite ∧ x ∈ univ.pi V ∧ univ.pi V ⊆ U := by
  change GenerateOpen (boxes κ) U at hU
  induction hU with
  | basic B hB =>
    obtain ⟨V, _, _, hV, rfl⟩ := hB
    exact fun x hx => ⟨V, hV, hx, Subset.rfl⟩
  | univ =>
    intro x _
    refine ⟨fun _ => univ, finite_range_const, ?_, subset_univ _⟩
    exact fun _ _ => mem_univ _
  | inter U W _ _ ihU ihW =>
    intro x hx
    obtain ⟨V, hV, hxV, hVU⟩ := ihU x hx.1
    obtain ⟨Z, hZ, hxZ, hZW⟩ := ihW x hx.2
    have hfinite := (finite_range_pair hV hZ).image (fun p => p.1 ∩ p.2)
    refine ⟨fun i => V i ∩ Z i, hfinite.subset ?_, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨_, mem_range_self i, rfl⟩
    · exact fun i hi => ⟨hxV i hi, hxZ i hi⟩
    · exact fun y hy => ⟨hVU (fun i hi => (hy i hi).1), hZW (fun i hi => (hy i hi).2)⟩
  | sUnion S _ ih =>
    intro x hx
    obtain ⟨U, hUS, hxU⟩ := mem_sUnion.mp hx
    obtain ⟨V, hV, hxV, hVU⟩ := ih U hUS x hxU
    exact ⟨V, hV, hxV, hVU.trans (subset_sUnion_of_mem hUS)⟩

/-- A coordinate projection is continuous since its open preimages are one-coordinate boxes. -/
private theorem continuous_eval {ι : Type u} {X : Type w} [TopologicalSpace X] {κ : Cardinal.{v}}
    (hκ : ℵ₀ < κ) (i : ι) :
    @Continuous _ _ (fineTopology κ) _ (fun x : ι → X => x i) := by
  classical
  rw [continuous_def]
  intro U hU
  let V : ι → Set X := fun j => if j = i then U else univ
  have hV (j : ι) : IsOpen (V j) := by
    by_cases h : j = i <;> simp [V, h, hU, isOpen_univ]
  have hs : #{j | V j ≠ univ} ≤ (1 : Cardinal.{u}) := by
    rw [← Cardinal.mk_singleton i]
    apply Cardinal.mk_subtype_mono
    intro j hj
    by_contra h
    have hji : j ≠ i := by simpa only [mem_singleton_iff] using h
    exact hj (by simp [V, hji])
  have hf : (range V).Finite := by
    refine (finite_singleton (univ : Set X)).insert U |>.subset ?_
    rintro _ ⟨j, rfl⟩
    by_cases h : j = i <;> simp [V, h]
  refine GenerateOpen.basic _ ⟨V, hV, ?_, hf, ?_⟩
  · calc
      Cardinal.lift.{v} #{j | V j ≠ univ} ≤ 1 := Cardinal.lift_le_one_iff.mpr hs
      _ < ℵ₀ := Cardinal.one_lt_aleph0
      _ < Cardinal.lift.{u} κ := by simpa only [Cardinal.lift_aleph0] using Cardinal.lift_lt.mpr hκ
  · ext x
    constructor
    · intro hx j _
      by_cases h : j = i
      · simpa [V, h] using hx
      · simp [V, h]
    · intro hx
      simpa [V] using hx i (mem_univ i)

/-- Clamp one parameter to the coordinate intervals of a finite-range pair. -/
private theorem continuous_clamp {ι : Type u} {X : Type w} [LinearOrder X]
    [TopologicalSpace X] [OrderTopology X] {κ : Cardinal.{v}}
    {x y : ι → X} (hx : (range x).Finite) (hy : (range y).Finite) :
    @Continuous _ _ _ (fineTopology κ) (fun t : X => fun i => max (x i) (min t (y i))) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨U, hU, _, hfin, rfl⟩
  let p (i : ι) := (U i, x i, y i)
  have hp : (range p).Finite := finite_range_pair hfin (finite_range_pair hx hy)
  let V (a : Set X × X × X) := {t : X | max a.2.1 (min t a.2.2) ∈ a.1}
  have heq : (fun t : X => fun i => max (x i) (min t (y i))) ⁻¹' univ.pi U =
      ⋂ a ∈ range p, V a := by
    ext t
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, mem_iInter]
    constructor
    · intro ht a ha
      obtain ⟨i, hi⟩ := mem_range.mp ha
      rw [← hi]
      exact ht i
    · intro ht i
      exact ht (p i) (mem_range_self i)
  rw [heq]
  apply hp.isOpen_biInter
  rintro _ ⟨i, rfl⟩
  exact (hU i).preimage (continuous_const.max (continuous_id.min continuous_const))

/-- Two nonempty boxes around a comparable pair contain a comparable finite-range pair. -/
private theorem approximate_pair {ι : Type u} {X : Type w} [Preorder X]
    {x y : ι → X} (hxy : x ≤ y) {U V : ι → Set X}
    (hU : (range U).Finite) (hV : (range V).Finite)
    (hx : x ∈ univ.pi U) (hy : y ∈ univ.pi V) :
    ∃ x' y' : ι → X, x' ∈ univ.pi U ∧ y' ∈ univ.pi V ∧ x' ≤ y' ∧
      (range x').Finite ∧ (range y').Finite := by
  classical
  let p (i : ι) := (U i, V i)
  let : Finite (range p) := (finite_range_pair hU hV).to_subtype
  let rep (a : range p) : ι := a.prop.choose
  let r (i : ι) : ι := rep ⟨p i, mem_range_self i⟩
  have hr (i : ι) : p (r i) = p i := (mem_range_self (f := p) i).choose_spec
  have hfin : (range r).Finite := (finite_range rep).subset
    (by rintro _ ⟨i, rfl⟩; exact ⟨⟨p i, mem_range_self i⟩, rfl⟩)
  refine ⟨x ∘ r, y ∘ r, ?_, ?_, fun i => hxy (r i), ?_, ?_⟩
  · intro i _
    change x (r i) ∈ U i
    have heq : U (r i) = U i := congrArg Prod.fst (hr i)
    exact heq ▸ hx (r i) (mem_univ _)
  · intro i _
    change y (r i) ∈ V i
    have heq : V (r i) = V i := congrArg Prod.snd (hr i)
    exact heq ▸ hy (r i) (mem_univ _)
  · rw [range_comp]
    exact hfin.image x
  · rw [range_comp]
    exact hfin.image y

private theorem monotone_fine {ι : Type u} {κ : Cardinal.{v}} {g : (ι → Line.{w}) → Line.{w}}
    (hg : @Continuous _ _ (fineTopology κ) _ g) : Monotone g := by
  let : TopologicalSpace (ι → Line.{w}) := fineTopology κ
  intro x y hxy
  by_contra! h
  obtain ⟨c, hyc, hcx⟩ := exists_between h
  obtain ⟨U, hU, hxU, hsubU⟩ :=
    open_has_box (isOpen_Ioi.preimage hg) x hcx
  obtain ⟨V, hV, hyV, hsubV⟩ :=
    open_has_box (isOpen_Iio.preimage hg) y hyc
  obtain ⟨x', y', hx', hy', hxy', hfx, hfy⟩ := approximate_pair hxy hU hV hxU hyV
  let clamp (t : Line.{w}) (i : ι) := max (x' i) (min t (y' i))
  have hclamp : @Continuous _ _ _ (fineTopology κ) clamp := continuous_clamp hfx hfy
  have hmono : Monotone (g ∘ clamp) := monotone_continuous_line (hg.comp hclamp)
  have hbot : clamp ⊥ = x' := by
    funext i
    change max (x' i) (min (⊥ : Line.{w}) (y' i)) = x' i
    rw [min_eq_left bot_le, max_eq_left bot_le]
  have htop : clamp ⊤ = y' := by
    funext i
    change max (x' i) (min (⊤ : Line.{w}) (y' i)) = y' i
    rw [min_eq_right le_top, max_eq_right (hxy' i)]
  have hle := hmono (show (⊥ : Line.{w}) ≤ ⊤ from bot_le)
  change g (clamp ⊥) ≤ g (clamp ⊤) at hle
  rw [hbot, htop] at hle
  have hx'lt : c < g x' := hsubU hx'
  have hy'lt : g y' < c := hsubV hy'
  exact lt_asymm hy'lt (hx'lt.trans_le hle)

private theorem line_nontrivial : Nontrivial Line.{w} := by
  let x : Words.{w} := toLex fun _ : ℕ => zeroDigit
  exact ⟨⟨(↑x : Line.{w}), ⊤, (WithTop.coe_lt_top x).ne⟩⟩

end

end OMA.S_mo_488744

open OMA.S_mo_488744

theorem OMA.solution : type_of% @OMA.S_mo_488744.main := by
  intro ι _ κ hκ
  refine ⟨Line, inferInstance, line_nontrivial, inferInstance, inferInstance, ?_⟩
  intro f hf
  let : TopologicalSpace (ι → Line) := fineTopology κ
  have hmono : Monotone f := fun x y hxy i =>
    monotone_fine ((continuous_eval hκ i).comp hf) hxy
  let F : (ι → Line) →o (ι → Line) := ⟨f, hmono⟩
  exact ⟨F.lfp, F.map_lfp⟩
