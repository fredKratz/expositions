import OMAStatements.S_arxiv_2607_25979
import Mathlib

/-!
# Proof of Diamond → ∃ L : LadderSystem, ¬ SigmaAdditive L (arXiv:2607.25979)

Under Jensen's diamond principle `◊` on `ω₁`:
1. We decode sequences `s : ℕ → ℕ` from `guess` at countable ordinals `y ≥ ω` and assign `d n (succ y)`
   accordingly, ensuring that for every `s : ℕ → ℕ` the set of successor ordinals `x` with
   `∀ n, d n x = s n` is uncountable.
2. By diagonalizing over arbitrary colorings `c : CountableOrdinal → ℕ`, for every `c` there exist
   `n, M : ℕ` such that for every `k : ℕ`, `{x succ | c x ≤ M ∧ k ≤ d n x}` is uncountable, so its
   limit points form a club in `CountableOrdinal`.
3. Encoding `c` via `enc x k = ω * x + k` and restricting to a closure club + `guess`, every
   coloring `c` is killed at some limit ordinal `a ∈ L.carrier` where `L.ladder a` stays below `M`
   under `c` while `d n (L.ladder a r) ≥ r`. Partitioning `L.carrier` by `n` yields countably many
   `Colorable` sets whose union is `L.carrier` and not `Colorable`.
-/

namespace OMA.P_arxiv_2607_25979

open Set Order Ordinal Cardinal
open OMA.S_arxiv_2607_25979

noncomputable section

private lemma omega1_eq : (ω₁ : Ordinal.{0}) = (ℵ_ 1).ord :=
  (Cardinal.ord_aleph 1).symm

private lemma lt_omega1_iff_card {o : Ordinal.{0}} : o < ω₁ ↔ o.card ≤ ℵ₀ := by
  rw [omega1_eq, Cardinal.lt_ord, Cardinal.lt_aleph_one_iff]

private lemma cof_countableOrdinal : Order.cof CountableOrdinal = (ℵ_ 1 : Cardinal.{1}) := by
  rw [Ordinal.cof_Iio, omega1_eq]
  have hlift : Ordinal.lift.{1, 0} (ℵ_ (1 : Ordinal.{0})).ord = (ℵ_ (1 : Ordinal.{1})).ord := by
    rw [Cardinal.lift_ord, Cardinal.lift_aleph, Ordinal.lift_one]
  rw [hlift]
  exact Cardinal.isRegular_aleph_one.cof_ord

private lemma cof_countableOrdinal_ne_aleph0 : Order.cof CountableOrdinal ≠ ℵ₀ := by
  rw [cof_countableOrdinal]
  exact ne_of_gt Cardinal.aleph0_lt_aleph_one

private lemma bddAbove_of_countable {s : Set CountableOrdinal} (hs : s.Countable) :
    ∃ b : CountableOrdinal, ∀ x ∈ s, x < b := by
  have hlt : #↑s < Order.cof CountableOrdinal := by
    rw [cof_countableOrdinal]
    exact Cardinal.lt_aleph_one_iff.mpr (Cardinal.le_aleph0_iff_set_countable.mpr hs)
  have hnc : ¬ IsCofinal s := fun hc =>
    not_le_of_gt hlt (Order.le_cof_iff.mp le_rfl s hc)
  simp only [IsCofinal, not_forall, not_exists, not_and, not_le] at hnc
  exact hnc

private lemma club_Ici (b : CountableOrdinal) : IsClub (Set.Ici b) where
  dirSupClosed d hd hne _ a hlub := by
    rcases hne with ⟨x, hx⟩
    exact (hd hx).trans (hlub.1 hx)
  isCofinal x := ⟨max x b, show b ≤ max x b from le_max_right x b, le_max_left x b⟩

private lemma uncountable_of_stationary {s : Set CountableOrdinal} (hs : IsStationary s) :
    ¬ s.Countable := by
  intro hsc
  obtain ⟨b, hb⟩ := bddAbove_of_countable hsc
  obtain ⟨x, hxs, hxb⟩ := hs (club_Ici b)
  exact not_lt_of_ge hxb (hb x hxs)

private lemma countable_Iio (a : CountableOrdinal) : (Set.Iio a).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable]
  have hinj : Function.Injective (fun x : Set.Iio a => (⟨x.val.val, x.prop⟩ : Set.Iio a.val)) := by
    rintro ⟨⟨x, hx1⟩, hx2⟩ ⟨⟨y, hy1⟩, hy2⟩ h
    have h' : x = y := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext h')
  have hcard1 : #(Set.Iio a) ≤ #(Set.Iio a.val) := Cardinal.mk_le_of_injective hinj
  rw [Cardinal.mk_Iio_ordinal] at hcard1
  have ha : a.val.card ≤ ℵ₀ := lt_omega1_iff_card.mp a.prop
  have hlift : Cardinal.lift.{1, 0} a.val.card ≤ (ℵ₀ : Cardinal.{1}) := by
    rw [← Cardinal.lift_aleph0.{1, 0}]
    exact Cardinal.lift_le.mpr ha
  exact hcard1.trans hlift

private lemma succ_lt_omega1 {o : Ordinal.{0}} (ho : o < ω₁) : o + 1 < ω₁ := by
  rw [lt_omega1_iff_card] at ho ⊢
  rw [Ordinal.card_add, Ordinal.card_one]
  calc o.card + 1 ≤ ℵ₀ + ℵ₀ := add_le_add ho Cardinal.one_lt_aleph0.le
    _ = ℵ₀ := Cardinal.aleph0_add_aleph0

private def coSucc (x : CountableOrdinal) : CountableOrdinal :=
  ⟨x.val + 1, succ_lt_omega1 x.prop⟩

private lemma coSucc_injective : Function.Injective coSucc := by
  intro x y h
  apply Subtype.ext
  have hval : x.val + 1 = y.val + 1 := congrArg Subtype.val h
  rw [← Order.succ_eq_add_one, ← Order.succ_eq_add_one] at hval
  exact Order.succ_injective hval

private def IsSuccCo (x : CountableOrdinal) : Prop :=
  ∃ y : CountableOrdinal, x.val = y.val + 1

private lemma isSuccCo_coSucc (y : CountableOrdinal) : IsSuccCo (coSucc y) :=
  ⟨y, rfl⟩

private lemma not_isSuccLimit_of_isSuccCo {x : CountableOrdinal} (hx : IsSuccCo x) :
    ¬ Order.IsSuccLimit x.val := by
  rcases hx with ⟨y, hy⟩
  rw [hy, ← Order.succ_eq_add_one]
  exact Order.not_isSuccLimit_succ y.val

private lemma omega0_lt_omega1 : (ω : Ordinal.{0}) < ω₁ := by
  rw [omega1_eq, Cardinal.lt_ord, Ordinal.card_omega0]
  exact Cardinal.aleph0_lt_aleph_one

private lemma nat_lt_omega1 (n : ℕ) : (n : Ordinal.{0}) < ω₁ :=
  (Ordinal.natCast_lt_omega0 n).trans omega0_lt_omega1

private lemma enc_lt_omega1 (x : CountableOrdinal) (k : ℕ) :
    ω * x.val + (k : Ordinal.{0}) < ω₁ := by
  rw [lt_omega1_iff_card, Ordinal.card_add, Ordinal.card_mul, Ordinal.card_omega0, Ordinal.card_nat]
  have hx : x.val.card ≤ ℵ₀ := lt_omega1_iff_card.mp x.prop
  calc ℵ₀ * x.val.card + (k : Cardinal.{0})
      ≤ ℵ₀ * ℵ₀ + ℵ₀ := add_le_add (mul_le_mul' le_rfl hx) (Cardinal.natCast_lt_aleph0 (n := k)).le
    _ = ℵ₀ := by rw [Cardinal.aleph0_mul_aleph0, Cardinal.aleph0_add_aleph0]

private def enc (x : CountableOrdinal) (k : ℕ) : CountableOrdinal :=
  ⟨ω * x.val + (k : Ordinal.{0}), enc_lt_omega1 x k⟩

private lemma enc_injective_aux {x₁ x₂ : CountableOrdinal} {k₁ k₂ : ℕ}
    (h : enc x₁ k₁ = enc x₂ k₂) : x₁ = x₂ ∧ k₁ = k₂ := by
  have hval : ω * x₁.val + (k₁ : Ordinal.{0}) = ω * x₂.val + (k₂ : Ordinal.{0}) :=
    congrArg Subtype.val h
  have hx : x₁ = x₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : ω * x₁.val + (k₁ : Ordinal.{0}) < ω * x₁.val + ω :=
        (add_lt_add_iff_left (ω * x₁.val)).mpr (Ordinal.natCast_lt_omega0 k₁)
      have h2 : ω * x₁.val + ω = ω * (x₁.val + 1) := by rw [mul_add, mul_one]
      have h3 : x₁.val + 1 ≤ x₂.val :=
        Order.succ_le_of_lt (by simpa [Order.succ_eq_add_one] using hlt)
      have h4 : ω * (x₁.val + 1) ≤ ω * x₂.val := mul_le_mul' le_rfl h3
      have h5 : ω * x₂.val ≤ ω * x₂.val + (k₂ : Ordinal.{0}) := le_self_add
      exact absurd hval (ne_of_lt (lt_of_lt_of_le (h1.trans_eq h2) (h4.trans h5)))
    · have h1 : ω * x₂.val + (k₂ : Ordinal.{0}) < ω * x₂.val + ω :=
        (add_lt_add_iff_left (ω * x₂.val)).mpr (Ordinal.natCast_lt_omega0 k₂)
      have h2 : ω * x₂.val + ω = ω * (x₂.val + 1) := by rw [mul_add, mul_one]
      have h3 : x₂.val + 1 ≤ x₁.val :=
        Order.succ_le_of_lt (by simpa [Order.succ_eq_add_one] using hlt)
      have h4 : ω * (x₂.val + 1) ≤ ω * x₁.val := mul_le_mul' le_rfl h3
      have h5 : ω * x₁.val ≤ ω * x₁.val + (k₁ : Ordinal.{0}) := le_self_add
      exact absurd hval.symm (ne_of_lt (lt_of_lt_of_le (h1.trans_eq h2) (h4.trans h5)))
  refine ⟨hx, ?_⟩
  subst hx
  have hk : (k₁ : Ordinal.{0}) = (k₂ : Ordinal.{0}) := add_left_cancel hval
  exact Nat.cast_injective hk

private def decode (S : Set CountableOrdinal) (x : CountableOrdinal) : ℕ :=
  sInf { k : ℕ | enc x k ∈ S }

private def GraphCode (c : CountableOrdinal → ℕ) : Set CountableOrdinal :=
  Set.range fun x => enc x (c x)

private def closureClub : Set CountableOrdinal :=
  { a : CountableOrdinal | ∀ x < a, ∀ k : ℕ, enc x k < a }

private lemma closureClub_isClub : IsClub closureClub := by
  refine ⟨?_, ?_⟩
  · intro d hd _ _ a hlub x hx k
    have hnx : ¬ ∀ s ∈ d, s ≤ x := fun hle => not_lt_of_ge (hlub.2 hle) hx
    push Not at hnx
    rcases hnx with ⟨s, hsd, hxs⟩
    exact (hd hsd x hxs k).trans_le (hlub.1 hsd)
  · intro b₀
    have step_lt : ∀ b : CountableOrdinal, ω * b.val + ω < ω₁ := by
      intro b
      rw [lt_omega1_iff_card, Ordinal.card_add, Ordinal.card_mul, Ordinal.card_omega0]
      have hb : b.val.card ≤ ℵ₀ := lt_omega1_iff_card.mp b.prop
      calc ℵ₀ * b.val.card + ℵ₀ ≤ ℵ₀ * ℵ₀ + ℵ₀ :=
            add_le_add (mul_le_mul' (le_refl ℵ₀) hb) le_rfl
        _ = ℵ₀ := by rw [Cardinal.aleph0_mul_aleph0, Cardinal.aleph0_add_aleph0]
    let step : CountableOrdinal → CountableOrdinal := fun b =>
      max b ⟨ω * b.val + ω, step_lt b⟩
    let seq : ℕ → CountableOrdinal := fun n => Nat.rec b₀ (fun _ prev => step prev) n
    obtain ⟨u, hu⟩ := bddAbove_of_countable (Set.countable_range seq)
    let aVal : Ordinal.{0} := ⨆ n : ℕ, (seq n).val
    have ha_lt : aVal < ω₁ := (ciSup_le (fun n => (hu _ ⟨n, rfl⟩).le)).trans_lt u.prop
    let a : CountableOrdinal := ⟨aVal, ha_lt⟩
    have hseq_le : ∀ n, seq n ≤ a := fun n =>
      le_ciSup (⟨u.val, fun _ ⟨m, hm⟩ => hm ▸ (hu _ ⟨m, rfl⟩).le⟩) n
    refine ⟨a, ?_, hseq_le 0⟩
    intro x hx k
    have hnot : ¬ ∀ n : ℕ, (seq n).val ≤ x.val := by
      intro hall
      exact not_lt_of_ge (ciSup_le hall) hx
    push Not at hnot
    rcases hnot with ⟨n, hn⟩
    have hlt : (enc x k).val < (seq (n + 1)).val := by
      have h1 : ω * x.val + (k : Ordinal.{0}) < ω * x.val + ω :=
        (add_lt_add_iff_left (ω * x.val)).mpr (Ordinal.natCast_lt_omega0 k)
      have h2 : ω * x.val + ω ≤ ω * (seq n).val + ω :=
        add_le_add (mul_le_mul' le_rfl hn.le) le_rfl
      exact (h1.trans_le h2).trans_le (le_max_right _ _)
    exact hlt.trans_le (hseq_le (n + 1))

private lemma decode_guess_eq {guess : CountableOrdinal → Set CountableOrdinal}
    {c : CountableOrdinal → ℕ} {a : CountableOrdinal}
    (hclub : a ∈ closureClub) (hguess : guess a = GraphCode c ∩ Set.Iio a)
    {x : CountableOrdinal} (hx : x < a) : decode (guess a) x = c x := by
  have hmem : c x ∈ { k : ℕ | enc x k ∈ guess a } := by
    rw [hguess]
    exact ⟨⟨x, rfl⟩, hclub x hx (c x)⟩
  have hle : decode (guess a) x ≤ c x := Nat.sInf_le hmem
  have hge : c x ≤ decode (guess a) x := by
    have hsat : enc x (decode (guess a) x) ∈ guess a := Nat.sInf_mem ⟨c x, hmem⟩
    have hsat1 : enc x (decode (guess a) x) ∈ GraphCode c ∩ Set.Iio a := hguess ▸ hsat
    rcases hsat1.1 with ⟨y, hy⟩
    obtain ⟨hxy, hkc⟩ := enc_injective_aux hy
    rw [hxy] at hkc
    exact hkc.le
  exact le_antisymm hle hge

private def limPts (X : Set CountableOrdinal) : Set CountableOrdinal :=
  { a : CountableOrdinal | Order.IsSuccLimit a.val ∧ ∀ b < a, ∃ x ∈ X, b < x ∧ x < a }

private lemma limPts_isClub {X : Set CountableOrdinal} (hX : ¬ X.Countable) :
    IsClub (limPts X) := by
  refine ⟨?_, ?_⟩
  · intro d hd hne _ a hlub
    have hlim : Order.IsSuccLimit a.val := by
      by_cases ha : a ∈ d
      · exact (hd ha).1
      · rw [Order.isSuccLimit_iff]
        refine ⟨?_, ?_⟩
        · rcases hne with ⟨s, hs⟩
          intro hmin
          have hs_le : s ≤ a := hlub.1 hs
          have hnotmin : ¬ IsMin s.val := ((Order.isSuccLimit_iff s.val).mp (hd hs).1).1
          rw [not_isMin_iff] at hnotmin
          rcases hnotmin with ⟨t, ht⟩
          exact not_lt_of_ge (hmin (ht.le.trans hs_le)) (ht.trans_le hs_le)
        · intro b hb
          have hb_lt : (⟨b, hb.1.trans a.prop⟩ : CountableOrdinal) < a := hb.1
          have hns : ¬ ∀ s ∈ d, s ≤ ⟨b, hb.1.trans a.prop⟩ := fun hle =>
            not_lt_of_ge (hlub.2 hle) hb_lt
          push Not at hns
          rcases hns with ⟨s, hsd, hbs⟩
          have hsa : s < a := lt_of_le_of_ne (hlub.1 hsd) fun heq => ha (heq ▸ hsd)
          exact hb.2 hbs hsa
    refine ⟨hlim, ?_⟩
    intro b hb
    have hns : ¬ ∀ s ∈ d, s ≤ b := fun hle => not_lt_of_ge (hlub.2 hle) hb
    push Not at hns
    rcases hns with ⟨s, hsd, hbs⟩
    obtain ⟨x, hxX, hbx, hxs⟩ := (hd hsd).2 b hbs
    exact ⟨x, hxX, hbx, hxs.trans_le (hlub.1 hsd)⟩
  · intro b₀
    have step : ∀ b : CountableOrdinal, ∃ x ∈ X, b < x := by
      intro b
      by_contra hno
      push Not at hno
      have hsub : X ⊆ Set.Iic b := fun x hx => hno x hx
      have hIic : (Set.Iic b).Countable := by
        have heq : Set.Iic b = Set.Iio (coSucc b) := by
          ext x
          change x.val ≤ b.val ↔ x.val < b.val + 1
          rw [← Order.succ_eq_add_one, Order.lt_succ_iff]
        rw [heq]
        exact countable_Iio (coSucc b)
      exact hX (hIic.mono hsub)
    let f : ℕ → CountableOrdinal := fun n =>
      Nat.rec (Classical.choose (step b₀))
        (fun _ prev => Classical.choose (step prev)) n
    have hf_mem : ∀ n, f n ∈ X := by
      intro n
      cases n with
      | zero => exact (Classical.choose_spec (step b₀)).1
      | succ k => exact (Classical.choose_spec (step (f k))).1
    have hb0_lt : b₀ < f 0 := (Classical.choose_spec (step b₀)).2
    have hf_step : ∀ n, f n < f (n + 1) := fun n =>
      (Classical.choose_spec (step (f n))).2
    obtain ⟨u, hu⟩ := bddAbove_of_countable (Set.countable_range f)
    let aVal : Ordinal.{0} := ⨆ n : ℕ, (f n).val
    have ha_lt : aVal < ω₁ := (ciSup_le (fun n => (hu _ ⟨n, rfl⟩).le)).trans_lt u.prop
    let a : CountableOrdinal := ⟨aVal, ha_lt⟩
    have hf_lt_a : ∀ n, f n < a := fun n =>
      lt_of_lt_of_le (hf_step n) (le_ciSup (⟨u.val, fun _ ⟨m, hm⟩ => hm ▸ (hu _ ⟨m, rfl⟩).le⟩) (n + 1))
    have hlim : Order.IsSuccLimit a.val := by
      rw [Order.isSuccLimit_iff]
      refine ⟨?_, ?_⟩
      · intro hmin
        exact not_lt_of_ge (hmin bot_le) (bot_le.trans_lt (hf_lt_a 0))
      · intro c hc
        have hnot : ¬ ∀ n, (f n).val ≤ c := fun hall =>
          not_lt_of_ge (ciSup_le hall) hc.1
        push Not at hnot
        rcases hnot with ⟨n, hn⟩
        exact hc.2 hn (hf_lt_a n)
    refine ⟨a, ⟨hlim, ?_⟩, (hb0_lt.trans (hf_lt_a 0)).le⟩
    intro c hc
    have hnot : ¬ ∀ n, (f n).val ≤ c.val := fun hall =>
      not_lt_of_ge (ciSup_le hall) hc
    push Not at hnot
    rcases hnot with ⟨n, hn⟩
    exact ⟨f n, hf_mem n, hn, hf_lt_a n⟩

theorem main : Diamond → ∃ L : LadderSystem, ¬ SigmaAdditive L := by
  classical
  rintro ⟨guess, hdiamond⟩
  let d : ℕ → CountableOrdinal → ℕ := fun n x =>
    if hx : IsSuccCo x then
      let y := Classical.choose hx
      sInf { k : ℕ | (⟨Nat.pair n k, nat_lt_omega1 _⟩ : CountableOrdinal) ∈ guess y }
    else 0
  have hd_univ : ∀ s : ℕ → ℕ,
      ¬ { x : CountableOrdinal | IsSuccCo x ∧ ∀ n : ℕ, d n x = s n }.Countable := by
    intro s
    let seqCode : Set CountableOrdinal :=
      Set.range fun n : ℕ => (⟨Nat.pair n (s n), nat_lt_omega1 _⟩ : CountableOrdinal)
    have hstat := hdiamond seqCode
    have hclub : IsClub (Set.Ici (⟨ω, omega0_lt_omega1⟩ : CountableOrdinal)) :=
      club_Ici (⟨ω, omega0_lt_omega1⟩ : CountableOrdinal)
    have hstat' : IsStationary { y : CountableOrdinal |
        ω ≤ y.val ∧ guess y = seqCode ∩ Set.Iio y } := by
      intro t ht
      obtain ⟨y, hy1, hy2⟩ := hstat (hclub.inter cof_countableOrdinal_ne_aleph0 ht)
      exact ⟨y, ⟨hy2.1, hy1⟩, hy2.2⟩
    have hunc := uncountable_of_stationary hstat'
    intro hc
    apply hunc
    refine (hc.preimage coSucc_injective).mono ?_
    rintro y ⟨hy_omega, hy_guess⟩
    refine ⟨isSuccCo_coSucc y, ?_⟩
    intro n
    have hx : IsSuccCo (coSucc y) := isSuccCo_coSucc y
    have hy_eq : Classical.choose hx = y := by
      have hval : (Classical.choose hx).val + 1 = y.val + 1 :=
        (Classical.choose_spec hx).symm
      exact coSucc_injective (Subtype.ext hval)
    have hd_eq : d n (coSucc y) =
        sInf { k : ℕ | (⟨Nat.pair n k, nat_lt_omega1 _⟩ : CountableOrdinal) ∈ guess y } := by
      simp only [d, dif_pos hx, hy_eq]
    rw [hd_eq]
    have hmem : s n ∈ { k : ℕ | (⟨Nat.pair n k, nat_lt_omega1 _⟩ : CountableOrdinal) ∈ guess y } := by
      rw [hy_guess]
      exact ⟨⟨n, rfl⟩, (Ordinal.natCast_lt_omega0 _).trans_le hy_omega⟩
    refine le_antisymm (Nat.sInf_le hmem) ?_
    have hsat := Nat.sInf_mem ⟨s n, hmem⟩
    have hsat1 : (⟨Nat.pair n (sInf { k : ℕ | (⟨Nat.pair n k, nat_lt_omega1 _⟩ : CountableOrdinal) ∈ guess y }),
        nat_lt_omega1 _⟩ : CountableOrdinal) ∈ seqCode ∩ Set.Iio y := hy_guess ▸ hsat
    rcases hsat1.1 with ⟨m, hm⟩
    have hpair : Nat.pair m (s m) =
        Nat.pair n (sInf { k : ℕ | (⟨Nat.pair n k, nat_lt_omega1 _⟩ : CountableOrdinal) ∈ guess y }) :=
      Nat.cast_injective (congrArg Subtype.val hm)
    have hmn := congrArg (fun p => (Nat.unpair p).1) hpair
    have hks := congrArg (fun p => (Nat.unpair p).2) hpair
    simp only [Nat.unpair_pair] at hmn hks
    rw [← hks, hmn]
  let IsKillable (a : CountableOrdinal) (n M : ℕ) : Prop :=
    ∀ k : ℕ, ∀ b < a, ∃ x : CountableOrdinal, b < x ∧ x < a ∧ IsSuccCo x ∧
      decode (guess a) x ≤ M ∧ k ≤ d n x
  let carrier : Set CountableOrdinal :=
    { a : CountableOrdinal | Order.IsSuccLimit a.val ∧ ∃ n M, IsKillable a n M }
  have build_ladder : ∀ a ∈ carrier,
      ∃ (n M : ℕ) (f : ℕ → CountableOrdinal),
        IsKillable a n M ∧ StrictMono f ∧ (∀ r, f r < a) ∧
        (∀ b < a, ∃ r, b < f r) ∧ (∀ r, f r ∉ carrier) ∧
        (∀ r, decode (guess a) (f r) ≤ M) ∧ (∀ r, r ≤ d n (f r)) := by
    intro a ha
    rcases ha with ⟨hlim, n, M, hkill⟩
    have hIio_ne : (Set.Iio a).Nonempty := by
      have hnotmin : ¬ IsMin a.val := ((Order.isSuccLimit_iff a.val).mp hlim).1
      rw [not_isMin_iff] at hnotmin
      rcases hnotmin with ⟨b, hb⟩
      exact ⟨⟨b, hb.trans a.prop⟩, hb⟩
    have : Nonempty (Set.Iio a) := ⟨⟨hIio_ne.some, hIio_ne.some_mem⟩⟩
    have : Countable (Set.Iio a) := countable_Iio a
    obtain ⟨seq, hseq⟩ := countable_iff_exists_surjective.mp ‹Countable (Set.Iio a)›
    let step0 := hkill 0 (seq 0).val (seq 0).prop
    let x0 := Classical.choose step0
    let stepK : ∀ (r : ℕ) (prev : CountableOrdinal), prev < a →
        { x : CountableOrdinal // max prev (seq (r + 1)).val < x ∧ x < a ∧ IsSuccCo x ∧
          decode (guess a) x ≤ M ∧ r + 1 ≤ d n x } := fun r prev hprev =>
      let hmax : max prev (seq (r + 1)).val < a := max_lt hprev (seq (r + 1)).prop
      let h := hkill (r + 1) (max prev (seq (r + 1)).val) hmax
      ⟨Classical.choose h, Classical.choose_spec h⟩
    let recPair : ℕ → { x : CountableOrdinal // x < a ∧ IsSuccCo x ∧
        decode (guess a) x ≤ M } := fun r =>
      Nat.rec ⟨x0, (Classical.choose_spec step0).2.1, (Classical.choose_spec step0).2.2.1,
        (Classical.choose_spec step0).2.2.2.1⟩
        (fun k prev =>
          let s := stepK k prev.val prev.prop.1
          ⟨s.val, s.prop.2.1, s.prop.2.2.1, s.prop.2.2.2.1⟩) r
    let f : ℕ → CountableOrdinal := fun r => (recPair r).val
    have hf_lt_succ : ∀ r, f r < f (r + 1) := by
      intro r
      have hspec := (stepK r (recPair r).val (recPair r).prop.1).prop.1
      exact (le_max_left _ _).trans_lt hspec
    have hf_d : ∀ r, r ≤ d n (f r) := by
      intro r
      cases r with
      | zero => exact Nat.zero_le _
      | succ k => exact (stepK k (recPair k).val (recPair k).prop.1).prop.2.2.2.2
    refine ⟨n, M, f, hkill, strictMono_nat_of_lt_succ hf_lt_succ,
      fun r => (recPair r).prop.1, ?_, ?_, fun r => (recPair r).prop.2.2, hf_d⟩
    · intro b hb
      obtain ⟨r, hr⟩ := hseq ⟨b, hb⟩
      have hb_eq : b = (seq r).val := (congrArg Subtype.val hr).symm
      cases r with
      | zero =>
        refine ⟨0, ?_⟩
        rw [hb_eq]
        exact (Classical.choose_spec step0).1
      | succ k =>
        refine ⟨k + 1, ?_⟩
        have hspec := (stepK k (recPair k).val (recPair k).prop.1).prop.1
        rw [hb_eq]
        exact (le_max_right _ _).trans_lt hspec
    · intro r hmem
      exact not_isSuccLimit_of_isSuccCo (recPair r).prop.2.1 hmem.1
  let L : LadderSystem :=
    { carrier := carrier
      ladder := fun a => Classical.choose (Classical.choose_spec (Classical.choose_spec (build_ladder a.val a.prop)))
      strict := fun a => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (build_ladder a.val a.prop)))).2.1
      below := fun a r => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (build_ladder a.val a.prop)))).2.2.1 r
      cofinal := fun a b hb =>
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (build_ladder a.val a.prop)))).2.2.2.1 b hb
      isolated := fun a r => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (build_ladder a.val a.prop)))).2.2.2.2.1 r }
  let chosenN : L.carrier → ℕ := fun a => Classical.choose (build_ladder a.val a.prop)
  let A : ℕ → Set L.carrier := fun n => { a : L.carrier | chosenN a = n }
  refine ⟨L, fun hsig => ?_⟩
  have hcolor_n : ∀ n : ℕ, Colorable L (A n) := by
    intro n
    refine ⟨d n, fun a ha k => ⟨k, fun r hr => ?_⟩⟩
    have hbuild := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (build_ladder a.val a.prop)))
    have hd_r : r ≤ d (chosenN a) (L.ladder a r) := hbuild.2.2.2.2.2.2 r
    rw [ha] at hd_r
    exact hr.trans hd_r
  obtain ⟨c, hc⟩ := hsig A hcolor_n
  have hex_nM : ∃ n M : ℕ, ∀ k : ℕ,
      ¬ { x : CountableOrdinal | IsSuccCo x ∧ c x ≤ M ∧ k ≤ d n x }.Countable := by
    by_contra hno
    push Not at hno
    let K : ℕ → ℕ := fun n => Classical.choose (hno n n)
    have hK_cnt : ∀ n, { x : CountableOrdinal | IsSuccCo x ∧ c x ≤ n ∧ K n ≤ d n x }.Countable :=
      fun n => Classical.choose_spec (hno n n)
    have hU_cnt : (⋃ n : ℕ, { x : CountableOrdinal | IsSuccCo x ∧ c x ≤ n ∧ K n ≤ d n x }).Countable :=
      Set.countable_iUnion hK_cnt
    let s : ℕ → ℕ := fun n => K n + 1
    have hunc := hd_univ s
    have hex : ∃ x : CountableOrdinal,
        (IsSuccCo x ∧ ∀ n, d n x = s n) ∧
        x ∉ ⋃ n : ℕ, { x : CountableOrdinal | IsSuccCo x ∧ c x ≤ n ∧ K n ≤ d n x } := by
      by_contra hsub
      push Not at hsub
      exact hunc (hU_cnt.mono hsub)
    rcases hex with ⟨x, ⟨hxsucc, hxd⟩, hxnot⟩
    apply hxnot
    refine Set.mem_iUnion.mpr ⟨c x, hxsucc, le_rfl, ?_⟩
    rw [hxd (c x)]
    exact Nat.le_succ _
  rcases hex_nM with ⟨n, M, hX_unc⟩
  let X : ℕ → Set CountableOrdinal := fun k =>
    { x : CountableOrdinal | IsSuccCo x ∧ c x ≤ M ∧ k ≤ d n x }
  have hclub_lim : IsClub (⋂ k : ℕ, limPts (X k)) := by
    refine IsClub.iInter cof_countableOrdinal_ne_aleph0 ?_ (fun k => limPts_isClub (hX_unc k))
    rw [cof_countableOrdinal, Cardinal.mk_nat, Cardinal.lift_aleph0]
    exact Cardinal.aleph0_lt_lift.mpr Cardinal.aleph0_lt_aleph_one
  have hclub_all : IsClub ((⋂ k : ℕ, limPts (X k)) ∩ closureClub) :=
    hclub_lim.inter cof_countableOrdinal_ne_aleph0 closureClub_isClub
  obtain ⟨a, ha_guess, ha_lim_club⟩ := hdiamond (GraphCode c) hclub_all
  have ha_lim : Order.IsSuccLimit a.val := (Set.mem_iInter.mp ha_lim_club.1 0).1
  have ha_kill : IsKillable a n M := by
    intro k b hb
    obtain ⟨x, hxX, hbx, hxa⟩ := (Set.mem_iInter.mp ha_lim_club.1 k).2 b hb
    refine ⟨x, hbx, hxa, hxX.1, ?_, hxX.2.2⟩
    rw [decode_guess_eq ha_lim_club.2 ha_guess hxa]
    exact hxX.2.1
  have ha_car : a ∈ carrier := ⟨ha_lim, n, M, ha_kill⟩
  let a' : L.carrier := ⟨a, ha_car⟩
  have ha'_mem : a' ∈ ⋃ m : ℕ, A m := Set.mem_iUnion.mpr ⟨chosenN a', rfl⟩
  let M_a := Classical.choose (Classical.choose_spec (build_ladder a ha_car))
  have hM_a := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (build_ladder a ha_car)))).2.2.2.2.2.1
  obtain ⟨m, hm⟩ := hc a' ha'_mem (M_a + 1)
  have hle1 : M_a + 1 ≤ c (L.ladder a' m) := hm m le_rfl
  have hlt_a : L.ladder a' m < a := L.below a' m
  have hdec : decode (guess a) (L.ladder a' m) = c (L.ladder a' m) :=
    decode_guess_eq ha_lim_club.2 ha_guess hlt_a
  have hle2 : c (L.ladder a' m) ≤ M_a := by
    rw [← hdec]
    exact hM_a m
  omega

end

end OMA.P_arxiv_2607_25979

/-- Proof of the main claim from `OMA.S_arxiv_2607_25979`. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_25979.main :=
  OMA.P_arxiv_2607_25979.main
