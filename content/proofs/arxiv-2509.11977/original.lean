import OMAStatements.S_arxiv_2509_11977
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finsupp.Lex
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ring

/-!
An exponent in the ith homological shift is a base plus the indicator of an i-element
deletion set. Each deleted coordinate must be replaceable by a coordinate outside that
set. For a sum of bases, at most i summands suffice to retain all these replacements.
-/

namespace Proof_S_arxiv_2509_11977

open OMA.S_arxiv_2509_11977
open Finset BigOperators

variable {n : ℕ}

private noncomputable def unit (j : Fin n) : Exponent n := Finsupp.single j 1

@[local simp] private lemma unit_apply (j k : Fin n) :
    unit j k = if k = j then 1 else 0 := by simp [unit, Finsupp.single_apply, eq_comm]

private noncomputable def move (a : Exponent n) (d r : Fin n) := a - unit d + unit r

@[local simp] private lemma move_apply (a : Exponent n) (d r k : Fin n) :
    move a d r k = a k - (if k = d then 1 else 0) + (if k = r then 1 else 0) := by
  simp [move, Finsupp.add_apply, Finsupp.tsub_apply]

private def Edge (B : Set (Exponent n)) (a : Exponent n) (d r : Fin n) : Prop :=
  0 < a d ∧ d ≠ r ∧ move a d r ∈ B

private def Exchange (B : Set (Exponent n)) : Prop :=
  ∀ ⦃a b⦄, a ∈ B → b ∈ B → ∀ ⦃d⦄, b d < a d →
    ∃ r, a r < b r ∧ Edge B a d r

private lemma of_polymatroidal {U : Finset (Exponent n)} (h : IsPolymatroidalSet U) :
    Exchange (↑U : Set (Exponent n)) := by
  intro a b ha hb d hd
  obtain ⟨r, hr, hm⟩ := h.2 a ha b hb d hd
  exact ⟨r, hr, by omega, by rintro rfl; omega, hm⟩

private def weight (D : Finset (Fin n)) (a : Exponent n) := ∑ j ∈ D, a j

private def degree (a : Exponent n) := weight univ a

@[local simp] private lemma weight_add (D : Finset (Fin n)) (a b : Exponent n) :
    weight D (a+b) = weight D a + weight D b := by
  simp [weight, Finsupp.add_apply, sum_add_distrib]

@[local simp] private lemma weight_sum {κ : Type*} (D : Finset (Fin n)) (T : Finset κ)
    (f : κ → Exponent n) : weight D (∑ t ∈ T, f t) = ∑ t ∈ T, weight D (f t) := by
  simp only [weight, Finsupp.finsetSum_apply]
  exact sum_comm

private def dist (a b : Exponent n) := ∑ j : Fin n, (a j - b j + (b j - a j))

private lemma dist_move {a b : Exponent n} {d r : Fin n}
    (hd : b d < a d) (hr : a r < b r) : dist (move a d r) b < dist a b := by
  classical
  apply sum_lt_sum
  · intro k _
    by_cases hkd : k = d
    · subst k
      have h : d ≠ r := by rintro rfl; omega
      simp only [move_apply, if_true, if_neg h, add_zero]
      omega
    · by_cases hkr : k = r
      · subst k
        simp only [move_apply, if_neg hkd, if_true, Nat.sub_zero]
        omega
      · simp [move_apply, hkd, hkr]
  · refine ⟨d, mem_univ _, ?_⟩
    have h : d ≠ r := by rintro rfl; omega
    simp only [move_apply, if_true, if_neg h, add_zero]
    omega

/-- If no unit can leave a set of coordinates, the base has minimum weight on that set. -/
private lemma no_cross_min {B : Set (Exponent n)} (hB : Exchange B)
    {a : Exponent n} (ha : a ∈ B) (D : Finset (Fin n))
    (h : ∀ d ∈ D, ∀ r ∉ D, ¬ Edge B a d r) {b : Exponent n} (hb : b ∈ B) :
    weight D a ≤ weight D b := by
  classical
  let P := fun m : ℕ => ∃ c ∈ B, weight D c ≤ weight D b ∧ dist c a = m
  have hex : ∃ m, P m := ⟨_, b, hb, le_rfl, rfl⟩
  obtain ⟨c, hc, hcb, hdist⟩ := Nat.find_spec hex
  have hca : ∀ j ∈ D, c j ≤ a j := by
    intro j hj
    by_contra! hj'
    obtain ⟨r, hr, hed⟩ := hB hc ha hj'
    have hwt : weight D (move c j r) ≤ weight D c := by
      unfold weight
      rw [← sum_erase_add _ _ hj, ← sum_erase_add _ _ hj]
      by_cases hrD : r ∈ D
      · have hre : r ∈ D.erase j := mem_erase.mpr ⟨hed.2.1.symm, hrD⟩
        rw [← sum_erase_add _ _ hre, ← sum_erase_add _ _ hre]
        have he : ∑ k ∈ (D.erase j).erase r, move c j r k =
            ∑ k ∈ (D.erase j).erase r, c k := by
          apply sum_congr rfl
          intro k hk
          have hk' := mem_erase.mp hk
          simp [move_apply, hk'.1, (mem_erase.mp hk'.2).1]
        rw [he]
        simp only [move_apply, if_true, if_neg hed.2.1, if_neg hed.2.1.symm,
          add_zero, Nat.sub_zero]
        omega
      · have he : ∑ k ∈ D.erase j, move c j r k = ∑ k ∈ D.erase j, c k := by
          apply sum_congr rfl
          intro k hk
          have hk' := mem_erase.mp hk
          have hkr : k ≠ r := by rintro rfl; exact hrD hk'.2
          simp [move_apply, hk'.1, hkr]
        rw [he]
        simp [move_apply, hed.2.1]
    have hlt := dist_move hj' hr
    exact (Nat.not_lt_of_ge
      (Nat.find_min' hex ⟨_, hed.2.2, hwt.trans hcb, rfl⟩)) (hdist ▸ hlt)
  by_contra! hlt
  have hne : ∃ j ∈ D, c j < a j := by
    by_contra! he
    exact (not_lt_of_ge (sum_le_sum he)) (hcb.trans_lt hlt)
  obtain ⟨j, hj, hj'⟩ := hne
  obtain ⟨r, hr, hed⟩ := hB ha hc hj'
  exact h j hj r (fun hrD => (not_lt_of_ge (hca r hrD)) hr) hed

private lemma edge_trans {B : Set (Exponent n)} (hB : Exchange B)
    {a : Exponent n} {d j r : Fin n} (hdj : Edge B a d j) (hjr : Edge B a j r)
    (hdr : d ≠ r) : Edge B a d r := by
  have hd : move a d j d < move a j r d := by
    have := hdj.1
    simp [move_apply, hdj.2.1, hdr]
    omega
  have hr' : move a d j r < move a j r r := by
    simp [move_apply, hdr.symm, hjr.2.1.symm]
  obtain ⟨k, hk, hm⟩ := hB hjr.2.2 hdj.2.2 hd
  have hkj : k = j := by
    by_contra hne
    by_cases hkd : k = d
    · subst k
      omega
    by_cases hkr : k = r
    · subst k
      omega
    simp [move_apply, hne, hkd, hkr] at hk
  subst k
  refine ⟨hdj.1, hdr, ?_⟩
  convert hm.2.2 using 1
  ext k
  by_cases hkd : k = d
  · subst k
    simp [move_apply, hdj.2.1, hdr]
  by_cases hkj : k = j
  · subst k
    have := hjr.1
    simp [move_apply, hdj.2.1.symm, hjr.2.1]
    omega
  by_cases hkr : k = r
  · subst k
    simp [move_apply, hdr.symm, hjr.2.1.symm]
  simp [move_apply, hkd, hkj, hkr]

private def bases {κ : Type*} (B : Set (Exponent n)) (T : Finset κ) :
    Set (Exponent n) :=
  {a | ∃ f : κ → Exponent n, (∀ k ∈ T, f k ∈ B) ∧ a = ∑ k ∈ T, f k}

private lemma update_sum {κ : Type*} [DecidableEq κ] (T : Finset κ)
    (f : κ → Exponent n) {t : κ} (ht : t ∈ T) {d r : Fin n} (hd : 0 < f t d) :
    (∑ k ∈ T, Function.update f t (move (f t) d r) k) = move (∑ k ∈ T, f k) d r := by
  rw [← sum_erase_add _ _ ht, ← sum_erase_add _ _ ht]
  have he : ∑ k ∈ T.erase t, Function.update f t (move (f t) d r) k =
      ∑ k ∈ T.erase t, f k := by
    apply sum_congr rfl
    intro k hk
    exact Function.update_of_ne (mem_erase.mp hk).1 _ _
  rw [he, Function.update_self]
  ext j
  simp only [Finsupp.add_apply, move_apply]
  by_cases hj : j = d
  · subst j
    simp only [if_true]
    omega
  · simp [hj, Nat.add_assoc]

private lemma move_move {a : Exponent n} {d j r : Fin n} :
    move (move a d j) j r = move a d r := by
  ext k
  simp only [move_apply]
  split <;> simp_all

/-- Move one unit across a tuple of bases. Each exchange decreases the distance to a
fixed decomposition of the target, until the unit reaches a deficient coordinate. -/
private lemma bases_exchange {κ : Type*} (T : Finset κ) {B : Set (Exponent n)}
    (hB : Exchange B) : Exchange (bases B T) := by
  classical
  intro x y hx hy d hd
  obtain ⟨f, hf, hxf⟩ := hx
  obtain ⟨g, hg, hyg⟩ := hy
  by_contra! H
  let P := fun v : ℕ => ∃ (j : Fin n) (u : κ → Exponent n),
    (j = d ∨ y j ≤ x j) ∧ (∀ k ∈ T, u k ∈ B) ∧
    (∑ k ∈ T, u k) = move x d j ∧ (∑ k ∈ T, dist (u k) (g k)) = v
  have hxd : 0 < x d := by omega
  have hxx : move x d d = x := by
    ext k
    by_cases hk : k = d
    · subst k; simp [move_apply]; omega
    · simp [move_apply, hk]
  have hex : ∃ v, P v := ⟨_, d, f, Or.inl rfl, hf, hxf.symm.trans hxx.symm, rfl⟩
  obtain ⟨j, u, hj, hu, hsum, hv⟩ := Nat.find_spec hex
  have hjgt : y j < (∑ k ∈ T, u k) j := by
    rw [hsum]
    rcases hj with rfl | hj
    · simpa [hxx] using hd
    · by_cases h : j = d
      · subst j; simpa [hxx] using hd
      · simp [move_apply,h]; omega
  have ht : ∃ t ∈ T, g t j < u t j := by
    by_contra! Ht
    apply (not_lt_of_ge ?_) hjgt
    rw [hyg]
    simp only [Finsupp.finsetSum_apply]
    exact sum_le_sum Ht
  obtain ⟨t, ht, htgt⟩ := ht
  obtain ⟨r, hr, hed⟩ := hB (hu t ht) (hg t ht) htgt
  let u' := Function.update u t (move (u t) j r)
  have hu' : ∀ k ∈ T, u' k ∈ B := by
    intro k hk
    by_cases h : k = t
    · subst k; simpa [u'] using hed.2.2
    · simpa [u', Function.update_of_ne h] using hu k hk
  have hs' : (∑ k ∈ T, u' k) = move x d r := by
    rw [update_sum T u ht hed.1, hsum, move_move]
  have hdlt : (∑ k ∈ T, dist (u' k) (g k)) < ∑ k ∈ T, dist (u k) (g k) := by
    apply sum_lt_sum
    · intro k _
      by_cases h : k = t
      · subst k
        simpa [u'] using (dist_move htgt hr).le
      · simp [u', Function.update_of_ne h]
    · exact ⟨t, ht, by simpa [u'] using dist_move htgt hr⟩
  by_cases hry : y r ≤ x r
  · have hmin := Nat.find_min' hex (show P _ from ⟨r, u', Or.inr hry, hu', hs', rfl⟩)
    omega
  · have hxr : x r < y r := by omega
    exact H r hxr ⟨hxd, by rintro rfl; omega, u', hu', hs'.symm⟩

private lemma bases_degree {κ : Type*} (T : Finset κ) {B : Set (Exponent n)} {D : ℕ}
    (hB : ∀ a ∈ B, degree a = D) {a : Exponent n} (ha : a ∈ bases B T) :
    degree a = T.card * D := by
  obtain ⟨f, hf, rfl⟩ := ha
  unfold degree at *
  rw [weight_sum]
  calc
    _ = ∑ _ ∈ T, D := sum_congr rfl (fun k hk => hB _ (hf k hk))
    _ = _ := by simp

private lemma edge_sum_lift {κ : Type*} [DecidableEq κ] {T V : Finset κ}
    {B : Set (Exponent n)} {f : κ → Exponent n} (hf : ∀ k ∈ V, f k ∈ B)
    (hTV : T ⊆ V) {d r : Fin n} (h : Edge (bases B T) (∑ k ∈ T, f k) d r) :
    Edge (bases B V) (∑ k ∈ V, f k) d r := by
  classical
  have hsplit : ∑ k ∈ V, f k = (∑ k ∈ V \ T, f k) + ∑ k ∈ T, f k :=
    (sum_sdiff hTV).symm
  rw [hsplit]
  obtain ⟨g, hg, hgg⟩ := h.2.2
  have hmove : move ((∑ k ∈ V \ T, f k) + ∑ k ∈ T, f k) d r =
      (∑ k ∈ V \ T, f k) + move (∑ k ∈ T, f k) d r := by
    ext j
    simp only [move_apply, Finsupp.add_apply]
    by_cases hj : j = d
    · subst j
      simp only [if_true]
      have := h.1
      omega
    · simp [hj, Nat.add_assoc]
  refine ⟨by simp only [Finsupp.add_apply]; have := h.1; omega, h.2.1, ?_⟩
  let u := fun k => if k ∈ T then g k else f k
  refine ⟨u, ?_, ?_⟩
  · intro k hk
    by_cases hkt : k ∈ T
    · simpa [u, hkt] using hg k hkt
    · simpa [u, hkt] using hf k hk
  · rw [hmove, hgg, ← sum_sdiff hTV (f := u)]
    congr 1
    · apply sum_congr rfl
      intro k hk
      simp [u, (mem_sdiff.mp hk).2]
    · apply sum_congr rfl
      intro k hk
      simp [u, hk]

private lemma single_edge_lift {κ : Type*} [DecidableEq κ] {T : Finset κ}
    {B : Set (Exponent n)} {f : κ → Exponent n} (hf : ∀ k ∈ T, f k ∈ B)
    {t : κ} (ht : t ∈ T) {d r : Fin n} (h : Edge B (f t) d r) :
    Edge (bases B T) (∑ k ∈ T, f k) d r := by
  refine ⟨?_, h.2.1, Function.update f t (move (f t) d r), ?_,
    (update_sum T f ht h.1).symm⟩
  · rw [Finsupp.finsetSum_apply, ← sum_erase_add _ _ ht]
    have := h.1
    omega
  · intro k hk
    by_cases he : k = t
    · subst k; simpa using h.2.2
    · simpa [Function.update_of_ne he] using hf k hk


private def Escapes (B : Set (Exponent n)) (a : Exponent n) (F : Support n)
    (r : Fin n) := ∃ d ∉ F, Edge B a d r

/-- If some deleted coordinate cannot yet be replaced, a cut separates it from the
already replaceable coordinates and the outside of the deletion set. An exchange
across that cut adds a new replaceable coordinate using one more summand. -/
private lemma choose_factors {κ : Type*} [DecidableEq κ] {V : Finset κ}
    {B : Set (Exponent n)} (hB : Exchange B) (f : κ → Exponent n)
    (hf : ∀ k ∈ V, f k ∈ B) (F : Support n) (hF : F.card ≤ V.card)
    (hfull : ∀ r ∈ F, Escapes (bases B V) (∑ k ∈ V, f k) F r) :
    ∃ T ⊆ V, T.card = F.card ∧
      ∀ r ∈ F, Escapes (bases B T) (∑ k ∈ T, f k) F r := by
  classical
  let good : Finset κ → Support n := fun T =>
    F.filter (Escapes (bases B T) (∑ k ∈ T, f k) F)
  have hmono : ∀ ⦃T W : Finset κ⦄, T ⊆ W → W ⊆ V → good T ⊆ good W := by
    intro T W hTW hWV r hr
    obtain ⟨hrF, d, hd, he⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨hrF, d, hd, edge_sum_lift (fun k hk => hf k (hWV hk)) hTW he⟩
  let choices := V.powerset.filter (fun T => T.card ≤ (good T).card)
  have hz : ∅ ∈ choices := by simp [choices]
  obtain ⟨T, hT, hmax⟩ := exists_max_image choices (fun T => (good T).card) ⟨∅, hz⟩
  have hTV : T ⊆ V := mem_powerset.mp (mem_filter.mp hT).1
  have hcard : T.card ≤ (good T).card := (mem_filter.mp hT).2
  have hgf : good T ⊆ F := filter_subset _ _
  have hall : good T = F := by
    by_contra hne
    have hmiss : ∃ r ∈ F, r ∉ good T := by
      by_contra! H
      exact hne (Subset.antisymm hgf H)
    obtain ⟨r, hrF, hrg⟩ := hmiss
    let D : Support n := univ \ (F \ good T)
    have hout : ∀ j ∉ F, j ∈ D := by
      intro j hj
      simp [D, hj]
    have hrD : r ∉ D := by simp [D, hrF, hrg]
    obtain ⟨d, hdF, hedge⟩ := hfull r hrF
    have hdD := hout d hdF
    have hnot : ∃ t ∈ V, ∃ j ∈ D, ∃ l ∉ D, Edge B (f t) j l := by
      by_contra! H
      obtain ⟨g, hg, hgg⟩ := hedge.2.2
      have hle : weight D (∑ t ∈ V, f t) ≤ weight D (move (∑ t ∈ V, f t) d r) := by
        rw [hgg, weight_sum, weight_sum]
        exact sum_le_sum (fun t ht => no_cross_min hB (hf t ht) D (H t ht) (hg t ht))
      have he : weight D (move (∑ t ∈ V, f t) d r) + 1 = weight D (∑ t ∈ V, f t) := by
        unfold weight
        rw [← sum_erase_add _ _ hdD, ← sum_erase_add _ _ hdD]
        have hs : (∑ j ∈ D.erase d, move (∑ t ∈ V, f t) d r j) =
            ∑ j ∈ D.erase d, (∑ t ∈ V, f t) j := by
          apply sum_congr rfl
          intro j hj
          have hj' := mem_erase.mp hj
          have hne : j ≠ r := by rintro rfl; exact hrD hj'.2
          simp [move_apply, hj'.1, hne]
        rw [hs]
        have := hedge.1
        simp only [move_apply, if_true, if_neg hedge.2.1, add_zero]
        omega
      omega
    obtain ⟨t, ht, j, hj, l, hl, he⟩ := hnot
    have hlF : l ∈ F := by
      by_contra H
      exact hl (hout l H)
    have hlg : l ∉ good T := by
      intro H
      exact hl (by simp [D,H])
    let W := insert t T
    have hWV : W ⊆ V := insert_subset ht hTV
    have hTW : T ⊆ W := subset_insert _ _
    have hgW : l ∈ good W := by
      have hEdge := single_edge_lift (fun k hk => hf k (hWV hk)) (mem_insert_self t T) he
      refine mem_filter.mpr ⟨hlF, ?_⟩
      by_cases hjF : j ∈ F
      · have hjg : j ∈ good T := by
          by_contra H
          simp [D, hjF, H] at hj
        obtain ⟨k, hk, hkEdge⟩ := (mem_filter.mp hjg).2
        refine ⟨k, hk, edge_trans (bases_exchange W hB) (edge_sum_lift
          (fun k hk => hf k (hWV hk)) hTW hkEdge) hEdge ?_⟩
        rintro rfl
        exact hk hlF
      · exact ⟨j, hjF, hEdge⟩
    have hstrict : (good T).card < (good W).card := by
      apply card_lt_card
      exact ssubset_iff_of_subset (hmono hTW hWV) |>.mpr ⟨l, hgW, hlg⟩
    have hWC : W ∈ choices := by
      refine mem_filter.mpr ⟨mem_powerset.mpr hWV, ?_⟩
      have hle := card_insert_le t T
      exact le_trans hle (by omega)
    exact (not_lt_of_ge (hmax W hWC)) hstrict
  have hTc : T.card ≤ F.card := by rwa [hall] at hcard
  obtain ⟨W, hTW, hWV, hWc⟩ := exists_subsuperset_card_eq hTV hTc hF
  refine ⟨W, hWV, hWc, fun r hr => (mem_filter.mp (hmono hTW hWV ?_)).2⟩
  simpa [hall] using hr

variable {K : Type} [Field K]

private def sign (j : Fin n) (S : Support n) : K :=
  (-1 : K) ^ (S.filter (· < j)).card

private lemma sign_insert {j v : Fin n} {S : Support n} (hv : v ∉ S) :
    (sign j (insert v S) : K) = if v < j then -sign j S else sign j S := by
  by_cases h : v < j
  · simp [sign, filter_insert, h, hv, pow_succ, mul_neg]
  · simp [sign, filter_insert, h]

private lemma sign_sq (j : Fin n) (S : Support n) : (sign j S : K) * sign j S = 1 := by
  rw [sign, ← mul_pow]
  simp

private lemma sign_cross {j v : Fin n} {S : Support n}
    (hj : j ∉ S) (hv : v ∉ S) (h : j ≠ v) :
    (sign j S : K) * sign v (insert j S) =
      -(sign v S * sign j (insert v S)) := by
  rcases lt_or_gt_of_ne h with hlt | hlt
  · rw [sign_insert hj, sign_insert hv, if_pos hlt, if_neg (not_lt_of_ge hlt.le)]
    ring
  · rw [sign_insert hj, sign_insert hv, if_neg (not_lt_of_ge hlt.le), if_pos hlt]
    ring

private lemma b_add (z w : Support n → K) (S : Support n) :
    boundary (z+w) S = boundary z S + boundary w S := by
  simp [boundary, mul_add, sum_add_distrib]

private lemma b_sub (z w : Support n → K) (S : Support n) :
    boundary (z-w) S = boundary z S - boundary w S := by
  simp [boundary, mul_sub, sum_sub_distrib]

private lemma b_apply (z : Support n → K) (S : Support n) :
    boundary z S = ∑ j ∈ univ.filter (· ∉ S), sign j S * z (insert j S) := rfl

private lemma sum_erase_eq (S : Support n) (j : Fin n) :
    (univ.filter (· ∉ insert j S) : Support n) = (univ.filter (· ∉ S)).erase j := by
  ext k
  simp

private lemma b_b (z : Support n → K) (S : Support n) :
    boundary (boundary z) S = 0 := by
  classical
  let T : Support n := univ.filter (· ∉ S)
  rw [b_apply]
  change (∑ j ∈ T, sign j S * boundary z (insert j S)) = 0
  let q := fun p : Fin n × Fin n =>
    (sign p.1 S : K) * sign p.2 (insert p.1 S) * z (insert p.2 (insert p.1 S))
  have he : (∑ j ∈ T, sign j S * boundary z (insert j S)) =
      ∑ p ∈ (T ×ˢ T).filter (fun p => p.1 ≠ p.2), q p := by
    rw [sum_filter (s := T ×ˢ T), sum_product]
    apply sum_congr rfl
    intro j _
    rw [b_apply, sum_erase_eq S j, mul_sum]
    rw [← sum_filter]
    have ht : T.filter (fun p => j ≠ p) = T.erase j := by ext k; simp [ne_comm, and_comm]
    rw [ht]
    simp only [q, mul_assoc]
    exact sum_congr (by ext k; simp [T]) (fun _ _ => rfl)
  rw [he]
  apply sum_involution (fun p _ => (p.2, p.1))
  · intro p hp
    obtain ⟨hp', hne⟩ := mem_filter.mp hp
    obtain ⟨h1,h2⟩ := mem_product.mp hp'
    have h₁ := (mem_filter.mp h1).2
    have h₂ := (mem_filter.mp h2).2
    have hsign := sign_cross (K := K) h₁ h₂ hne
    simp only [q]
    rw [insert_comm p.1 p.2, hsign, neg_mul, neg_add_cancel]
  · intro p hp _
    have h := (mem_filter.mp hp).2
    intro heq
    exact h (congrArg Prod.snd heq)
  · intro p hp
    obtain ⟨hp', hne⟩ := mem_filter.mp hp
    obtain ⟨h1,h2⟩ := mem_product.mp hp'
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h2,h1⟩, hne.symm⟩
  · intro p _
    rfl

private noncomputable def cone (v : Fin n) (z : Support n → K) (S : Support n) : K :=
  if v ∈ S then sign v (S.erase v) * z (S.erase v) else 0

private lemma b_cone (v : Fin n) (z : Support n → K) (S : Support n) :
    boundary (cone v z) S + cone v (boundary z) S = z S := by
  classical
  by_cases hv : v ∈ S
  · let T := S.erase v
    have hvt : v ∉ T := notMem_erase _ _
    have he : insert v T = S := insert_erase hv
    rw [← he, b_apply, sum_erase_eq T v]
    rw [show cone v (boundary z) (insert v T) = sign v T * boundary z T by
      simp [cone, hvt]]
    rw [b_apply, mul_sum, ← sum_erase_add _ _ (mem_filter.mpr ⟨mem_univ v, hvt⟩)]
    have hmain : (∑ j ∈ (univ.filter (· ∉ T)).erase v,
        sign j (insert v T) * cone v z (insert j (insert v T))) =
        -(∑ j ∈ (univ.filter (· ∉ T)).erase v,
          sign v T * (sign j T * z (insert j T))) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro j hj
      have hne := (mem_erase.mp hj).1
      have hjt := (mem_filter.mp (mem_erase.mp hj).2).2
      rw [insert_comm j v]
      simp only [cone, mem_insert_self, if_true]
      have hjv : v ∉ insert j T := by simp [hne.symm, hvt]
      rw [erase_insert hjv, sign_insert hvt, sign_insert hjt]
      rcases lt_or_gt_of_ne hne with hlt|hlt
      · rw [if_neg (not_lt_of_ge hlt.le), if_pos hlt]
        ring
      · rw [if_pos hlt, if_neg (not_lt_of_ge hlt.le)]
        ring
    rw [hmain]
    simp [← mul_assoc, sign_sq]
  · rw [b_apply, cone, if_neg hv, add_zero, ← sum_erase_add _ _ (mem_filter.mpr ⟨mem_univ v,hv⟩)]
    have h0 : (∑ j ∈ (univ.filter (· ∉ S)).erase v, sign j S * cone v z (insert j S)) = 0 := by
      apply sum_eq_zero
      intro j hj
      have hh : v ∉ insert j S := by simp [hv, (mem_erase.mp hj).1.symm]
      simp [cone,hh]
    rw [h0, zero_add]
    simp [cone,hv, ← mul_assoc, sign_sq]


private def Down (P : Support n → Prop) :=
  ∀ ⦃S T⦄, S ⊆ T → P T → P S

private def Carries (P : Support n → Prop) (i : ℕ) (z : Support n → K) :=
  ∀ S, z S ≠ 0 → S.card = i ∧ P S

private lemma b_zero_of (z : Support n → K) (S : Support n)
    (h : ∀ j ∉ S, z (insert j S) = 0) : boundary z S = 0 := by
  rw [b_apply]
  apply sum_eq_zero
  intro j hj
  simp [h j (mem_filter.mp hj).2]

private lemma b_carries {P : Support n → Prop} (hP : Down P) {i : ℕ}
    {z : Support n → K} (hz : Carries P (i+1) z) : Carries P i (boundary z) := by
  intro S hS
  have he : ∃ j ∉ S, z (insert j S) ≠ 0 := by
    by_contra! H
    exact hS (b_zero_of z S H)
  obtain ⟨j, hj, hjz⟩ := he
  have h := hz _ hjz
  rw [card_insert_of_notMem hj] at h
  exact ⟨by omega, hP (subset_insert _ _) h.2⟩

/-- The newly added faces form an interval of the Boolean lattice. If that interval
has a free vertex, coning to it removes the new part of a cycle. -/
private lemma cancel_layer {P : Support n → Prop} (hP : Down P)
    {C F : Support n} (hCF : C ⊆ F)
    (hnew : ∀ S ⊆ F, ¬ P S ↔ C ⊆ S)
    {i : ℕ} {z : Support n → K}
    (hz : Carries (fun S => P S ∨ S ⊆ F) i z) (hcycle : ∀ S, boundary z S = 0)
    (hi : C ≠ F ∨ F.card ≠ i) :
    ∃ w : Support n → K, Carries (fun S => P S ∨ S ⊆ F) (i+1) w ∧
      Carries P i (z-boundary w) ∧ (∀ S, boundary (z-boundary w) S = 0) := by
  classical
  by_cases h : C = F
  · refine ⟨0, by simp [Carries], ?_, ?_⟩
    · intro S hS
      have hz0 : boundary (0 : Support n → K) S = 0 := b_zero_of _ _ (by simp)
      have hSz : z S ≠ 0 := by simpa [hz0] using hS
      refine ⟨(hz S hSz).1, ?_⟩
      rcases (hz S hSz).2 with hP' | hF
      · exact hP'
      by_contra HP
      have he := Subset.antisymm hF (h ▸ (hnew S hF).mp HP)
      exact (hi.resolve_left (not_not_intro h)) ((congrArg card he).symm.trans (hz S hSz).1)
    · intro S
      rw [b_sub, hcycle, b_b, sub_zero]
  have hv : ∃ v ∈ F, v ∉ C := by
    by_contra! H
    exact h (Subset.antisymm hCF H)
  obtain ⟨v, hvF, hvC⟩ := hv
  let zz : Support n → K := fun S => if S ⊆ F ∧ C ⊆ S then z S else 0
  let w := cone v zz
  have hw : Carries (fun S => P S ∨ S ⊆ F) (i+1) w := by
    intro S hS
    by_cases hvS : v ∈ S
    · by_cases hd : S.erase v ⊆ F ∧ C ⊆ S.erase v
      · have hn : z (S.erase v) ≠ 0 := by
          intro he
          exact hS (by simp [w, cone, zz, hvS, hd, he])
        have hc := (hz _ hn).1
        have hes := card_erase_add_one hvS
        refine ⟨by omega, Or.inr ?_⟩
        rw [← insert_erase hvS]
        exact insert_subset hvF hd.1
      · exact False.elim (hS (by simp [w, cone, zz, hvS, hd]))
    · exact False.elim (hS (by simp [w, cone, hvS]))
  refine ⟨w, hw, ?_, fun S => by rw [b_sub, hcycle, b_b, sub_zero]⟩
  have hzz : ∀ S ⊆ F, C ⊆ S → boundary zz S = 0 := by
    intro S hSF hCS
    rw [← hcycle S, b_apply, b_apply]
    apply sum_congr rfl
    intro j hj
    have hsub : C ⊆ insert j S := hCS.trans (subset_insert _ _)
    by_cases hF' : insert j S ⊆ F
    · simp [zz, hF', hsub]
    · have hz0 : z (insert j S) = 0 := by
        by_contra hn
        have hp : P (insert j S) := (hz _ hn).2.resolve_right hF'
        exact (hnew S hSF).mpr hCS (hP (subset_insert _ _) hp)
      simp [zz, hF', hz0]
  intro S hS
  have hs' : S.card = i ∧ (P S ∨ S ⊆ F) := by
    by_cases hzz0 : z S = 0
    · have hb := b_carries (fun _ _ hst hT => hT.elim
          (fun hp => Or.inl (hP hst hp)) (fun hf => Or.inr (hst.trans hf))) hw
      exact hb S (by simpa [hzz0] using hS)
    · exact hz S hzz0
  refine ⟨hs'.1, ?_⟩
  by_contra hPS
  have hSF := hs'.2.resolve_left hPS
  have hCS := (hnew S hSF).mp hPS
  have hc : cone v (boundary zz) S = 0 := by
    by_cases hvS : v ∈ S
    · have hc' : C ⊆ S.erase v := fun j hj =>
        mem_erase.mpr ⟨by rintro rfl; exact hvC hj, hCS hj⟩
      simp [cone, hvS, hzz _ ((erase_subset _ _).trans hSF) hc']
    · simp [cone, hvS]
  have hb := b_cone v zz S
  rw [hc, add_zero, show zz S = z S by simp [zz,hSF,hCS]] at hb
  exact hS (by simp [w, hb])


open MvPolynomial
open scoped Pointwise

private noncomputable def monIdeal {n : ℕ} (K : Type) [Field K] (B : Set (Exponent n)) :
    Ideal (MvPolynomial (Fin n) K) := Ideal.span ((fun a => monomial a (1 : K)) '' B)

private lemma gen_eq {U : Finset (Exponent n)} :
    generatedIdeal K U = monIdeal K (↑U : Set (Exponent n)) := by
  unfold generatedIdeal monIdeal
  congr 1
  ext p
  simp [eq_comm]

private lemma mon_mem {B : Set (Exponent n)} {a : Exponent n} :
    monomial a (1 : K) ∈ monIdeal K B ↔ ∃ b ∈ B, b ≤ a := by
  rw [monIdeal, mem_ideal_span_monomial_image]
  simp

private lemma mon_mul (B C : Set (Exponent n)) :
    monIdeal K B * monIdeal K C =
      monIdeal K {a | ∃ b ∈ B, ∃ c ∈ C, a = b+c} := by
  unfold monIdeal
  rw [Ideal.span_mul_span']
  congr 1
  ext p
  constructor
  · intro hp
    obtain ⟨q,hq,r,hr,hqr⟩ := Set.mem_mul.mp hp
    obtain ⟨b,hb,rfl⟩ := hq
    obtain ⟨c,hc,rfl⟩ := hr
    exact ⟨b+c, ⟨b,hb,c,hc,rfl⟩, by rw [← hqr, monomial_mul, mul_one]⟩
  · rintro ⟨_,⟨b,hb,c,hc,rfl⟩,rfl⟩
    exact Set.mem_mul.mpr ⟨monomial b 1,⟨b,hb,rfl⟩,
      monomial c 1,⟨c,hc,rfl⟩,by rw [monomial_mul, mul_one]⟩

private lemma mon_pow {κ : Type*} (T : Finset κ) (B : Set (Exponent n)) :
    monIdeal K (bases B T) = (monIdeal K B) ^ T.card := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [card_empty, pow_zero, Ideal.one_eq_top, Ideal.eq_top_iff_one]
    rw [show (1 : MvPolynomial (Fin n) K) = monomial 0 1 by simp]
    exact mon_mem.mpr ⟨0, ⟨fun _ => 0, by simp, by simp⟩, le_rfl⟩
  | @insert t T ht ih =>
    rw [card_insert_of_notMem ht, pow_succ', ← ih, mon_mul]
    congr 1
    ext a
    constructor
    · rintro ⟨f,hf,haf⟩
      exact ⟨f t, hf _ (mem_insert_self _ _), ∑ k ∈ T, f k,
        ⟨f, fun k hk => hf k (mem_insert_of_mem hk), rfl⟩,
        haf.trans (sum_insert ht)⟩
    · rintro ⟨b,hb,_,⟨f,hf,rfl⟩,rfl⟩
      refine ⟨Function.update f t b, ?_, ?_⟩
      · intro k hk
        rcases mem_insert.mp hk with rfl|hk'
        · simpa using hb
        · simpa [Function.update_of_ne ((fun h : k = t => ht (h ▸ hk')))] using hf k hk'
      · rw [sum_insert ht, Function.update_self]
        congr 1
        apply sum_congr rfl
        intro k hk
        simp [Function.update_of_ne ((fun h : k = t => ht (h ▸ hk)))]

private noncomputable def marks (S : Support n) : Exponent n := ∑ j ∈ S, unit j

@[local simp] private lemma marks_apply (S : Support n) (j : Fin n) :
    marks S j = if j ∈ S then 1 else 0 := by
  classical
  simp [marks, Finsupp.finsetSum_apply]

private lemma degree_marks (S : Support n) : degree (marks S) = S.card := by
  classical
  simp [degree, marks, weight, unit_apply]

private def Box (a b : Exponent n) (S : Support n) : Prop := b + marks S ≤ a

private lemma box_iff (a b : Exponent n) (S : Support n) :
    Box a b S ↔ ∀ j, b j + (if j ∈ S then 1 else 0) ≤ a j := by
  simp [Box, Finsupp.le_def, Finsupp.add_apply]

private lemma box_mono {a b : Exponent n} : Down (Box a b) := by
  intro S T hST hT
  rw [box_iff] at hT ⊢
  intro j
  specialize hT j
  by_cases hj : j ∈ S
  · simpa [hj, hST hj] using hT
  · simp [hj]; split at hT <;> omega

private lemma face_iff {B : Set (Exponent n)} (a : Exponent n) (S : Support n) :
    KoszulFace (monIdeal K B) a S ↔ ∃ b ∈ B, Box a b S := by
  unfold KoszulFace
  rw [mon_mem]
  constructor
  · rintro ⟨hp,b,hb,hba⟩
    refine ⟨b,hb,(box_iff _ _ _).mpr ?_⟩
    intro j
    have hj := (Finsupp.le_def.mp hba) j
    change b j ≤ (a - marks S) j at hj
    simp only [Finsupp.tsub_apply, marks_apply] at hj
    by_cases h : j ∈ S
    · simp [h] at hj ⊢
      have := hp j h
      omega
    · simpa [h] using hj
  · rintro ⟨b,hb,hbox⟩
    have hp := (box_iff _ _ _).mp hbox
    refine ⟨fun j hj => by have := hp j; simp [hj] at this; omega, b,hb,?_⟩
    apply Finsupp.le_def.mpr
    intro j
    change b j ≤ (a - marks S) j
    have h := hp j
    simp only [Finsupp.tsub_apply, marks_apply]
    by_cases hj : j ∈ S <;> simp [hj] at h ⊢ <;> omega

private def Holes (a b : Exponent n) : Support n := univ.filter (fun j => b j < a j)

private lemma box_holes {a b : Exponent n} (h : b ≤ a) (S : Support n) :
    Box a b S ↔ S ⊆ Holes a b := by
  rw [box_iff]
  constructor
  · intro hS j hj
    have := hS j
    simp [hj] at this
    simpa [Holes] using this
  · intro hS j
    by_cases hj : j ∈ S
    · have := (mem_filter.mp (hS hj)).2
      simp [hj]; omega
    · simpa [hj] using Finsupp.le_def.mp h j

private lemma eq_of_deg_le {a b : Exponent n} (hab : a ≤ b) (hd : degree a = degree b) : a = b := by
  ext j
  have hh := Finsupp.le_def.mp hab
  by_contra! h
  have hlt : weight univ a < weight univ b :=
    sum_lt_sum (fun k _ => hh k) ⟨j, mem_univ _, by have := hh j; omega⟩
  exact (ne_of_lt hlt) hd

private lemma degree_box {B : Set (Exponent n)} {D : ℕ}
    (hB : ∀ b ∈ B, degree b = D) {a : Exponent n} {S : Support n}
    (h : ∃ b ∈ B, Box a b S) : D + S.card ≤ degree a := by
  obtain ⟨b, hb, hba⟩ := h
  have he : degree (b+marks S) ≤ degree a := by
    unfold degree weight
    exact sum_le_sum (fun j _ => (Finsupp.le_def.mp hba) j)
  have hadd : degree (b+marks S) = degree b + degree (marks S) := weight_add _ _ _
  rwa [hadd, hB b hb, degree_marks] at he

private def earlier (key : Fin n → ℕ) (c b : Exponent n) : Prop :=
  ∃ d, (∀ j, key j < key d → c j = b j) ∧ c d < b d

private lemma earlier_trans {key : Fin n → ℕ} {a b c : Exponent n}
    (hi : Function.Injective key) (hab : earlier key a b) (hbc : earlier key b c) :
    earlier key a c := by
  obtain ⟨d, hd, hd'⟩ := hab
  obtain ⟨e, he, he'⟩ := hbc
  rcases lt_trichotomy (key d) (key e) with h|h|h
  · exact ⟨d, fun j hj => (hd j hj).trans (he j (hj.trans h)), he d h ▸ hd'⟩
  · have hde := hi h
    subst e
    exact ⟨d, fun j hj => (hd j hj).trans (he j hj), hd'.trans he'⟩
  · exact ⟨e, fun j hj => (hd j (hj.trans h)).trans (he j hj), hd e h ▸ he'⟩

private lemma earlier_irrefl {key : Fin n → ℕ} {b : Exponent n} :
    ¬ earlier key b b := by
  rintro ⟨d,_,hd⟩
  exact (lt_irrefl _) hd

private lemma earlier_max (key : Fin n → ℕ) (hi : Function.Injective key)
    (A : Finset (Exponent n)) (hA : A.Nonempty) :
    ∃ b ∈ A, ∀ c ∈ A, c = b ∨ earlier key c b := by
  let ord := LinearOrder.lift' key hi
  let : LinearOrder (Lex (Exponent n)) := @Finsupp.Lex.linearOrder (Fin n) ℕ _ ord _
  obtain ⟨b,hb,hmax⟩ := exists_max_image A toLex hA
  refine ⟨b,hb,fun c hc => ?_⟩
  rcases eq_or_lt_of_le (hmax c hc) with H|H
  · exact Or.inl H
  · exact Or.inr H

private lemma move_earlier {B : Set (Exponent n)} {b : Exponent n}
    {key : Fin n → ℕ} {d r : Fin n} (h : Edge B b d r) (hkey : key d < key r) :
    earlier key (move b d r) b := by
  refine ⟨d, fun k hk => ?_, ?_⟩
  · have hkd : k ≠ d := fun he => (lt_irrefl _) (he ▸ hk)
    have hkr : k ≠ r := fun he => (not_lt_of_ge hkey.le) (he ▸ hk)
    simp [move_apply, hkd,hkr]
  · have := h.1
    simp [move_apply,h.2.1]
    omega

private lemma move_box {B : Set (Exponent n)} {a b : Exponent n} {S : Support n}
    {d r : Fin n} (hb : Box a b S) (he : Edge B b d r)
    (hr : b r + (if r ∈ S then 1 else 0) < a r) : Box a (move b d r) S := by
  rw [box_iff] at hb ⊢
  intro j
  specialize hb j
  by_cases hj : j = r
  · subst j
    simp only [move_apply, if_neg he.2.1.symm, Nat.sub_zero, if_true]
    omega
  · simp only [move_apply, if_neg hj, add_zero]
    exact (Nat.add_le_add_right (Nat.sub_le _ _) _).trans hb

private lemma earlier_cover {B : Set (Exponent n)} (hB : Exchange B)
    {a b : Exponent n} (hb : b ∈ B) {S : Support n}
    {key : Fin n → ℕ} (hk : Function.Injective key) {c : Exponent n} (hc : c ∈ B) (hcS : Box a c S)
    (hlt : earlier key c b) :
    ∃ d r, key d < key r ∧ Edge B b d r ∧ b r + (if r ∈ S then 1 else 0) < a r := by
  obtain ⟨d, hd, hd'⟩ := hlt
  obtain ⟨r, hr, he⟩ := hB hb hc hd'
  refine ⟨d,r,?_,he,?_⟩
  · by_contra! h
    rcases eq_or_lt_of_le h with hh | hh
    · exact he.2.1 (hk hh.symm)
    · exact (ne_of_lt hr) (hd r hh).symm
  · have hh := (box_iff _ _ _).mp hcS r
    omega

private def Covers (A : Finset (Exponent n)) (a : Exponent n) (S : Support n) :=
  ∃ b ∈ A, Box a b S

private lemma covers_down (A : Finset (Exponent n)) (a : Exponent n) : Down (Covers A a) := by
  rintro S T h ⟨b, hb, he⟩
  exact ⟨b, hb, box_mono h he⟩

private noncomputable def finiteBox (a : Exponent n) : Finset (Exponent n) := by
  classical
  exact univ.image (fun f : ∀ j : Fin n, Fin (a j+1) =>
    Finsupp.equivFunOnFinite.symm (fun j => (f j).val))

private lemma mem_finiteBox {a b : Exponent n} : b ∈ finiteBox a ↔ b ≤ a := by
  classical
  unfold finiteBox
  rw [mem_image, Finsupp.le_def]
  constructor
  · rintro ⟨f,_,rfl⟩ j
    simpa using Nat.le_of_lt_succ (f j).isLt
  · intro h
    refine ⟨fun j => ⟨b j, Nat.lt_succ_of_le (h j)⟩, mem_univ _, ?_⟩
    ext j
    simp

private def Initial (B : Set (Exponent n)) (a : Exponent n)
    (key : Fin n → ℕ) (A : Finset (Exponent n)) :=
  (∀ b ∈ A, b ∈ B ∧ b ≤ a) ∧
  ∀ b ∈ A, ∀ c ∈ B, c ≤ a → earlier key c b → c ∈ A

/-- Filter the faces by the lexicographic order of the bases whose boxes contain them.
Only singleton intervals contribute homology, in cardinality equal to the degree gap. -/
private lemma fill {B : Set (Exponent n)} (hB : Exchange B) {D : ℕ}
    (hD : ∀ b ∈ B, degree b = D) {a : Exponent n} {i : ℕ} (hi : degree a ≠ D+i)
    {key : Fin n → ℕ} (hk : Function.Injective key) (A : Finset (Exponent n)) :
    Initial B a key A → ∀ z : Support n → K, Carries (Covers A a) i z →
      (∀ S, boundary z S = 0) →
      ∃ w : Support n → K, Carries (Covers A a) (i+1) w ∧ ∀ S, boundary w S = z S := by
  classical
  induction A using Finset.strongInduction with
  | H A ih =>
    intro hA z hz hzcycle
    rcases A.eq_empty_or_nonempty with rfl|hNe
    · refine ⟨0, by simp [Carries], fun S => ?_⟩
      have h0 : z S = 0 := by
        by_contra H
        obtain ⟨b, hb, _⟩ := (hz S H).2
        exact notMem_empty _ hb
      rw [h0]
      exact b_zero_of _ _ (by simp)
    obtain ⟨b, hb, hmax⟩ := earlier_max key hk A hNe
    obtain ⟨hbB, hba⟩ := hA.1 b hb
    let old := A.erase b
    have hOld : Initial B a key old := by
      refine ⟨fun c hc => hA.1 c (mem_erase.mp hc).2, ?_⟩
      intro c hc e heB hea hec
      have hne : e ≠ b := by
        intro h
        subst e
        rcases hmax c (mem_erase.mp hc).2 with hc' | hc'
        · exact (mem_erase.mp hc).1 hc'
        · exact earlier_irrefl (earlier_trans hk hc' hec)
      exact mem_erase.mpr ⟨hne, hA.2 c (mem_erase.mp hc).2 e heB hea hec⟩
    let P := Covers old a
    let F := Holes a b
    have hAf : ∀ S, Covers A a S ↔ P S ∨ S ⊆ F := by
      intro S
      rw [show A = insert b old from (insert_erase hb).symm]
      simp only [Covers, mem_insert]
      constructor
      · rintro ⟨c, (rfl|hc), hS⟩
        · exact Or.inr ((box_holes hba S).mp hS)
        · exact Or.inl ⟨c,hc,hS⟩
      · rintro (⟨c,hc,hS⟩|hS)
        · exact ⟨c, Or.inr hc, hS⟩
        · exact ⟨b, Or.inl rfl, (box_holes hba S).mpr hS⟩
    have happly := ih old (erase_ssubset hb) hOld
    by_cases hPF : P F
    · obtain ⟨w,hw,hw'⟩ := happly z (fun S hS =>
        ⟨(hz S hS).1, ((hAf S).mp (hz S hS).2).elim id
          (fun hs => covers_down old a hs hPF)⟩) hzcycle
      exact ⟨w, fun S hS => ⟨(hw S hS).1, (hAf S).mpr (Or.inl (hw S hS).2)⟩,hw'⟩
    have hPiff : ∀ S ⊆ F, P S ↔
        ∃ d r, key d < key r ∧ Edge B b d r ∧ b r + (if r ∈ S then 1 else 0) < a r := by
      intro S hSF
      have hbox := (box_holes hba S).mpr hSF
      constructor
      · rintro ⟨c,hc,hcs⟩
        have hc' := (mem_erase.mp hc)
        exact earlier_cover hB hbB hk (hA.1 c hc'.2).1 hcs
          ((hmax c hc'.2).resolve_left hc'.1)
      · rintro ⟨d,r,hdr,hed,hr⟩
        have hm := move_box hbox hed hr
        have hma : move b d r ≤ a :=
          le_trans (le_add_right le_rfl) hm
        have hlt := move_earlier hed hdr
        exact ⟨_,mem_erase.mpr ⟨fun h => earlier_irrefl (h ▸ hlt),
          hA.2 b hb _ hed.2.2 hma hlt⟩, hm⟩
    let C := F.filter (fun r => ∃ d, key d < key r ∧ Edge B b d r)
    have hCF : C ⊆ F := filter_subset _ _
    have hgap : ∀ r ∈ C, a r = b r + 1 := by
      intro r hr
      obtain ⟨hrF,d,hd,he⟩ := mem_filter.mp hr
      have hbr : b r < a r := (mem_filter.mp hrF).2
      by_contra H
      apply hPF ((hPiff F (Subset.refl _)).mpr ⟨d,r,hd,he,?_⟩)
      simp [hrF]
      omega
    have hNew : ∀ S ⊆ F, ¬ P S ↔ C ⊆ S := by
      intro S hSF
      rw [hPiff S hSF]
      constructor
      · intro h r hr
        by_contra hrs
        obtain ⟨hrF,d,hd,he⟩ := mem_filter.mp hr
        exact h ⟨d,r,hd,he,by simpa [hrs] using (mem_filter.mp hrF).2⟩
      · rintro hs ⟨d,r,hd,he,hr⟩
        have hr' : b r < a r := by split at hr <;> omega
        have hc : r ∈ C := mem_filter.mpr ⟨by simp [F,Holes,hr'], d,hd,he⟩
        simp [hs hc, hgap r hc] at hr
    have hc : C ≠ F ∨ F.card ≠ i := by
      by_contra! H
      obtain ⟨he,hci⟩ := H
      have hae : a = b + marks F := by
        ext j
        by_cases hj : j ∈ F
        · simpa [Finsupp.add_apply, hj] using hgap j (he.symm ▸ hj)
        · have hb' := Finsupp.le_def.mp hba j
          have ha' : ¬ b j < a j := by simpa [F,Holes] using hj
          simp [Finsupp.add_apply,hj]
          omega
      exact hi (by rw [hae]; change weight univ (b+marks F) = D+i
                   rw [weight_add, ← degree, ← degree, hD b hbB, degree_marks, hci])
    obtain ⟨w,hw,hwold,hwcycle⟩ := cancel_layer (covers_down old a) hCF hNew
      (fun S hS => ⟨(hz S hS).1, (hAf S).mp (hz S hS).2⟩) hzcycle hc
    obtain ⟨u,hu,hu'⟩ := happly _ hwold hwcycle
    refine ⟨u+w, ?_, fun S => ?_⟩
    · intro S hS
      rw [Pi.add_apply] at hS
      by_cases h0 : u S = 0
      · have h1 : w S ≠ 0 := by simpa [h0] using hS
        exact ⟨(hw S h1).1,(hAf S).mpr (hw S h1).2⟩
      · exact ⟨(hu S h0).1,(hAf S).mpr (Or.inl (hu S h0).2)⟩
    · rw [b_add, hu', Pi.sub_apply]
      ring

private def shifts (B : Set (Exponent n)) (i : ℕ) : Set (Exponent n) :=
  {a | ∃ b ∈ B, ∃ F : Support n, F.card = i ∧ a = b + marks F ∧
    ∀ r ∈ F, Escapes B b F r}

private lemma box_base_le {a b : Exponent n} {S : Support n} (h : Box a b S) : b ≤ a :=
  le_trans (le_add_right le_rfl) h

private lemma box_mark {b : Exponent n} (F : Support n) : Box (b+marks F) b F := le_rfl

private lemma exact_box {B : Set (Exponent n)} {D : ℕ}
    (hD : ∀ b ∈ B, degree b = D) {a b : Exponent n} (hb : b ∈ B)
    {S : Support n} (h : Box a b S) (ha : degree a = D+S.card) :
    a = b + marks S := by
  apply (eq_of_deg_le h ?_).symm
  show degree (b+marks S) = degree a
  rw [show degree (b+marks S) = degree b + degree (marks S) from weight_add _ _ _,
    hD b hb, degree_marks, ha]

private lemma key_priority (F : Support n) :
    ∃ key : Fin n → ℕ, Function.Injective key ∧
      ∀ d ∉ F, ∀ r ∈ F, key d < key r := by
  let key := fun j : Fin n => if j ∈ F then n + j.val else j.val
  refine ⟨key, ?_, ?_⟩
  · intro d r h
    apply Fin.ext
    unfold key at h
    split at h <;> split at h <;> omega
  · intro d hd r hr
    simp [key, hd, hr]
    omega

/-- A nonzero top cycle provides a replacement for each vertex of any face with
nonzero coefficient. Conversely, order all outside vertices first to place every
proper subface of the chosen face in the earlier part of the filtration. -/
private lemma shifts_iff {B : Set (Exponent n)} (hB : Exchange B) {D : ℕ}
    (hD : ∀ b ∈ B, degree b = D) {i : ℕ} (hi : 0 < i) (a : Exponent n) :
    HasKoszulHomology (monIdeal K B) a i ↔ a ∈ shifts B i := by
  classical
  constructor
  · rintro ⟨z, hz, hcycle, hn⟩
    let A := (finiteBox a).filter (· ∈ B)
    have hA : ∀ b, b ∈ A ↔ b ∈ B ∧ b ≤ a := by
      intro b
      simp [A, mem_finiteBox, and_comm]
    have hCov : ∀ S, Covers A a S ↔ KoszulFace (monIdeal K B) a S := by
      intro S
      rw [face_iff]
      constructor
      · rintro ⟨b,hb,hbox⟩
        exact ⟨b,(hA b).mp hb |>.1,hbox⟩
      · rintro ⟨b,hb,hbox⟩
        exact ⟨b,(hA b).mpr ⟨hb,box_base_le hbox⟩,hbox⟩
    have ha : degree a = D+i := by
      by_contra H
      have hInit : Initial B a Fin.val A :=
        ⟨fun b => (hA b).mp, fun _ _ c hc hca _ => (hA c).mpr ⟨hc,hca⟩⟩
      obtain ⟨w,hw,hw'⟩ := fill hB hD H Fin.val_injective A hInit z
        (fun S hS => ⟨(hz S hS).1, (hCov S).mpr (hz S hS).2⟩) hcycle
      exact hn ⟨w, fun S hS => ⟨(hw S hS).1, (hCov S).mp (hw S hS).2⟩,hw'⟩
    have hnonzero : ∃ F, z F ≠ 0 := by
      by_contra! H
      exact hn ⟨0, by simp [IsKoszulChain], fun S => by
        rw [H S]; exact b_zero_of _ _ (by simp)⟩
    obtain ⟨F,hF⟩ := hnonzero
    obtain ⟨hc,hface⟩ := hz F hF
    obtain ⟨b,hb,hbox⟩ := (face_iff a F).mp hface
    have hab := exact_box hD hb hbox (hc ▸ ha)
    refine ⟨b,hb,F,hc,hab,?_⟩
    intro r hr
    let S := F.erase r
    have hrS : r ∉ S := notMem_erase _ _
    have hSF : insert r S = F := insert_erase hr
    have hother : ∃ d ∉ S, d ≠ r ∧ z (insert d S) ≠ 0 := by
      by_contra! H
      have hnz : (sign r S : K) * z F ≠ 0 := by
        exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hF
      apply hnz
      have hj : r ∈ univ.filter (· ∉ S) := mem_filter.mpr ⟨mem_univ _, hrS⟩
      have hsingle : boundary z S = sign r S * z F := by
        calc
          boundary z S = sign r S * z (insert r S) := by
            rw [b_apply]
            apply sum_eq_single r
            · intro d hd hne
              rw [H d (mem_filter.mp hd).2 hne, mul_zero]
            · exact fun h => False.elim (h hj)
          _ = _ := by rw [hSF]
      rw [← hsingle, hcycle]
    obtain ⟨d,hdS,hdr,hdz⟩ := hother
    have hdF : d ∉ F := by
      intro hd
      exact hdS (mem_erase.mpr ⟨hdr,hd⟩)
    obtain ⟨c,hcB,hcbox⟩ := (face_iff a (insert d S)).mp (hz _ hdz).2
    have hac := exact_box hD hcB hcbox ((hz _ hdz).1 ▸ ha)
    have happ : ∀ j, b j + (if j ∈ F then 1 else 0) =
        c j + (if j ∈ insert d S then 1 else 0) := by
      intro j
      have h := congrArg (fun x : Exponent n => x j) (hab.symm.trans hac)
      simpa [Finsupp.add_apply] using h
    have hbd : 0 < b d := by
      have h := happ d
      simp [hdF] at h
      omega
    have hm : move b d r = c := by
      ext j
      have hj := happ j
      by_cases hjd : j = d
      · subst j; simp [hdF, hdr] at hj ⊢; omega
      by_cases hjr : j = r
      · subst j
        simp [hjd, hr, hrS] at hj ⊢
        omega
      by_cases hjF : j ∈ F
      · have hjS : j ∈ S := mem_erase.mpr ⟨hjr,hjF⟩
        simp [hjd,hjr,hjF,hjS] at hj ⊢
        omega
      · have hjS : j ∉ S := fun h => hjF (erase_subset _ _ h)
        simpa [hjd,hjr,hjF,hjS] using hj
    exact ⟨d,hdF,hbd,hdr,hm ▸ hcB⟩
  · rintro ⟨b,hb,F,hc,rfl,hEsc⟩
    let a := b + marks F
    have ha : degree a = D+i := by
      change weight univ (b+marks F) = D+i
      rw [weight_add, ← degree, ← degree, hD b hb, degree_marks, hc]
    have hbox : Box a b F := box_mark F
    have hba := box_base_le hbox
    obtain ⟨key,hkey,hpriority⟩ := key_priority F
    let A := (finiteBox a).filter (fun c => c ∈ B ∧ earlier key c b)
    have hA : ∀ c, c ∈ A ↔ c ∈ B ∧ c ≤ a ∧ earlier key c b := by
      intro c
      simp [A, mem_finiteBox, and_left_comm]
    have hInit : Initial B a key A := by
      refine ⟨fun c hc => ⟨((hA c).mp hc).1,((hA c).mp hc).2.1⟩, ?_⟩
      intro c hc d hd hda hdc
      exact (hA d).mpr ⟨hd,hda,earlier_trans hkey hdc ((hA c).mp hc).2.2⟩
    let z : Support n → K := fun S => if S = F then 1 else 0
    have hcarry : Carries (Covers A a) (i-1) (boundary z) := by
      intro S hS
      have hne : ∃ r ∉ S, z (insert r S) ≠ 0 := by
        by_contra! H
        exact hS (b_zero_of z S H)
      obtain ⟨r,hr,hrz⟩ := hne
      have he : insert r S = F := by by_contra H; exact hrz (by simp [z,H])
      have hrF : r ∈ F := he ▸ mem_insert_self r S
      have hsub : S ⊆ F := he ▸ subset_insert r S
      obtain ⟨d,hd,hed⟩ := hEsc r hrF
      have hS' : Box a (move b d r) S := by
        apply move_box (box_mono hsub hbox) hed
        simp [a,Finsupp.add_apply, hr, hrF]
      refine ⟨?_, _, (hA _).mpr ⟨hed.2.2,box_base_le hS',
        move_earlier hed (hpriority d hd r hrF)⟩, hS'⟩
      have he' := congrArg card he
      rw [card_insert_of_notMem hr, hc] at he'
      omega
    obtain ⟨w, hw, hbz⟩ := fill hB hD (a := a) (i := i-1) (by omega) hkey A
      hInit (boundary z) hcarry (b_b z)
    have hwF : w F = 0 := by
      by_contra hn
      obtain ⟨c,hcA,hcBox⟩ := (hw F hn).2
      have hcb := (hA c).mp hcA
      have he := exact_box hD hcb.1 hcBox (hc ▸ ha)
      have hcb' : c = b := add_right_cancel (he.symm.trans (show a = b + marks F from rfl))
      exact earlier_irrefl (hcb' ▸ hcb.2.2)
    refine ⟨z-w, ?_, ?_, ?_⟩
    · intro S hS
      by_cases hwS : w S = 0
      · have hSz : S = F := by
          by_contra H
          exact hS (by simp [z,H,hwS])
        subst S
        exact ⟨hc,(face_iff _ _).mpr ⟨b,hb,hbox⟩⟩
      · have hh := hw S hwS
        obtain ⟨c,hcA,hcB⟩ := hh.2
        exact ⟨by have := hh.1; omega, (face_iff _ _).mpr ⟨c,((hA c).mp hcA).1,hcB⟩⟩
    · intro S
      rw [b_sub, hbz, sub_self]
    · rintro ⟨u, hu, hu'⟩
      have hu0 : ∀ S, u S = 0 := by
        intro S
        by_contra H
        have huS := hu S H
        have hlt : D + S.card ≤ degree a := degree_box hD ((face_iff _ _).mp huS.2)
        rw [ha, huS.1] at hlt
        omega
      have hh := b_zero_of u F (fun j _ => hu0 (insert j F))
      rw [hu' F] at hh
      simp [z, hwF] at hh

private lemma shift_eq {B : Set (Exponent n)} (hB : Exchange B) {D : ℕ}
    (hD : ∀ b ∈ B, degree b = D) {i : ℕ} (hi : 0 < i) :
    shiftIdeal (monIdeal K B) i = monIdeal K (shifts B i) := by
  unfold shiftIdeal monIdeal
  congr 1
  ext p
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a,(shifts_iff hB hD hi a).mp ha,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a,(shifts_iff hB hD hi a).mpr ha,rfl⟩

private lemma shift_powers {B : Set (Exponent n)} (hB : Exchange B) {D : ℕ}
    (hD : ∀ b ∈ B, degree b = D) {i s : ℕ} (hi : 0 < i) (his : i ≤ s) :
    shiftIdeal ((monIdeal K B) ^ s) i =
      (monIdeal K B) ^ (s-i) * shiftIdeal ((monIdeal K B) ^ i) i := by
  classical
  let V : Finset (Fin s) := univ
  have hV : V.card = s := by simp [V]
  have hshift : ∀ T : Finset (Fin s),
      shiftIdeal ((monIdeal K B) ^ T.card) i = monIdeal K (shifts (bases B T) i) := by
    intro T
    rw [← mon_pow T B]
    exact shift_eq (bases_exchange T hB) (fun _ => bases_degree T hD) hi
  have hfull : shiftIdeal ((monIdeal K B)^s) i = monIdeal K (shifts (bases B V) i) := by
    simpa only [hV] using hshift V
  rw [hfull]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro p ⟨a,⟨b,⟨f,hf,rfl⟩,F,hc,rfl,hesc⟩,rfl⟩
    obtain ⟨T,hTV,hT,hsmall⟩ := choose_factors hB f hf F (by omega) hesc
    let W := V \ T
    have hW : W.card = s-i := by
      rw [card_sdiff_of_subset hTV, hV,hT,hc]
    have hsum : (∑ k ∈ V, f k) + marks F =
        (∑ k ∈ W, f k) + ((∑ k ∈ T, f k) + marks F) := by
      rw [← add_assoc, sum_sdiff hTV]
    change monomial ((∑ k ∈ V, f k) + marks F) (1 : K) ∈ _
    rw [hsum, ← show monomial (∑ k ∈ W, f k) (1 : K) *
      monomial ((∑ k ∈ T, f k) + marks F) (1 : K) =
      monomial ((∑ k ∈ W, f k) + ((∑ k ∈ T, f k) + marks F)) (1 : K) by
      rw [monomial_mul, mul_one]]
    apply Ideal.mul_mem_mul
    · rw [← hW, ← mon_pow W B]
      exact mon_mem.mpr ⟨_,⟨f,fun k hk => hf k (sdiff_subset hk),rfl⟩,le_rfl⟩
    · have hh : T.card = i := hT.trans hc
      rw [show shiftIdeal ((monIdeal K B)^i) i = monIdeal K (shifts (bases B T) i) from
        hh ▸ hshift T]
      exact mon_mem.mpr ⟨_, ⟨_, ⟨f,fun k hk => hf k (hTV hk),rfl⟩,
        F,hc,rfl,hsmall⟩, le_rfl⟩
  · obtain ⟨T,_,hTV,hTc⟩ := exists_subsuperset_card_eq (empty_subset V)
      (by simp : (∅ : Finset (Fin s)).card ≤ i) (by omega : i ≤ V.card)
    let W := V \ T
    have hW : W.card = s-i := by rw [card_sdiff_of_subset hTV, hV,hTc]
    have hr : shiftIdeal ((monIdeal K B)^i) i = monIdeal K (shifts (bases B T) i) :=
      hTc ▸ hshift T
    rw [hr, ← hW, ← mon_pow W B, mon_mul]
    apply Ideal.span_le.mpr
    rintro p ⟨a,⟨_,⟨g,hg,rfl⟩,_,⟨_,⟨f,hf,rfl⟩,F,hFc,rfl,hesc⟩,rfl⟩,rfl⟩
    let u : Fin s → Exponent n := fun k => if k ∈ T then f k else g k
    have hu : ∀ k ∈ V, u k ∈ B := by
      intro k hk
      by_cases h : k ∈ T
      · simpa [u,h] using hf k h
      · simpa [u,h] using hg k (mem_sdiff.mpr ⟨hk,h⟩)
    have hT : (∑ k ∈ T, u k) = ∑ k ∈ T, f k := by
      apply sum_congr rfl
      intro k hk
      simp [u,hk]
    have hW' : (∑ k ∈ W, u k) = ∑ k ∈ W, g k := by
      apply sum_congr rfl
      intro k hk
      simp [u,(mem_sdiff.mp hk).2]
    have hsum := sum_sdiff (f := u) hTV
    rw [hT,hW'] at hsum
    apply mon_mem.mpr
    refine ⟨_, ⟨_,⟨u,hu,rfl⟩,F,hFc,?_,?_⟩,le_rfl⟩
    · rw [← hsum, add_assoc]
    · intro r hrF
      obtain ⟨d,hd,he⟩ := hesc r hrF
      refine ⟨d,hd,edge_sum_lift hu hTV ?_⟩
      rwa [hT]

private lemma prove_statement (n : ℕ) (K : Type) [Field K] (U : Finset (Exponent n))
    (hU : IsPolymatroidalSet U) (i s : ℕ) (hi : 0 < i) (his : i ≤ s) :
    shiftIdeal ((generatedIdeal K U)^s) i =
      (generatedIdeal K U)^(s-i) * shiftIdeal ((generatedIdeal K U)^i) i := by
  obtain ⟨D,hD⟩ := hU.1
  rw [gen_eq]
  exact shift_powers (of_polymatroidal hU) (D := D) hD hi his

end Proof_S_arxiv_2509_11977

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_11977.main := by
  exact Proof_S_arxiv_2509_11977.prove_statement
