import OMAStatements.S_oeis_a253506
import Mathlib

/-!
# Proof of the formulas of OEIS A253506

Reading the array row by row, it is a word of row codes (Fin 2^6, bit j = column j) in which every
window of 2, 3 and 4 consecutive rows satisfies a local condition (`C2`, `C3`, `C4`, all decidable on
codes). The continuation counts `G m a b c` (valid words of length m + 3 that begin with a, b, c)
satisfy a three-row transfer recursion. The certificate lists the 636 valid triples of rows with
a class each (19 classes, a lumping of the transfer recursion); the kernel checks that the triples are
exactly the valid ones and that the sorted classes of the valid successors of every triple are the
successor list of its class. Then a(m + 1) is a fixed linear combination of the class vectors, which
are annihilated by (E - 1)^5 from m = 9 on; with the first 14 values computed by the kernel this
gives the polynomial for n > 6, and the recurrence and the generating function follow.
-/

namespace OMA.P_oeis_a253506
open Finset Classical

/-! ## Words of row codes with conditions on windows of 2, 3 and 4 consecutive rows -/

/-- The code at position `i` of a word, or 0 outside it. -/
def gv {k N : ℕ} (y : Fin k → Fin N) (i : ℕ) : ℕ := if h : i < k then (y ⟨i, h⟩ : ℕ) else 0

theorem gv_cons_zero {k N : ℕ} (a : Fin N) (z : Fin k → Fin N) :
    gv (Fin.cons a z : Fin (k + 1) → Fin N) 0 = a := by simp [gv]

theorem gv_cons_succ {k N : ℕ} (a : Fin N) (z : Fin k → Fin N) (i : ℕ) :
    gv (Fin.cons a z : Fin (k + 1) → Fin N) (i + 1) = gv z i := by
  unfold gv
  by_cases h : i < k
  · rw [dif_pos (by omega), dif_pos h]
    have : (⟨i + 1, by omega⟩ : Fin (k + 1)) = Fin.succ ⟨i, h⟩ := rfl
    rw [this, Fin.cons_succ]
  · rw [dif_neg (by omega), dif_neg h]

theorem gv_c1 {k N : ℕ} (a : Fin N) (z : Fin k → Fin N) :
    gv (Fin.cons a z : Fin (k + 1) → Fin N) 1 = gv z 0 := gv_cons_succ a z 0

theorem gv_c2 {k N : ℕ} (a : Fin N) (z : Fin k → Fin N) :
    gv (Fin.cons a z : Fin (k + 1) → Fin N) 2 = gv z 1 := gv_cons_succ a z 1

theorem gv_c3 {k N : ℕ} (a : Fin N) (z : Fin k → Fin N) :
    gv (Fin.cons a z : Fin (k + 1) → Fin N) 3 = gv z 2 := gv_cons_succ a z 2

section Words

variable (N : ℕ) (A2 : ℕ → ℕ → Bool) (A3 : ℕ → ℕ → ℕ → Bool) (A4 : ℕ → ℕ → ℕ → ℕ → Bool)

/-- Every window of 2, 3 and 4 consecutive codes satisfies `A2`, `A3` and `A4`. -/
def Valid {L : ℕ} (y : Fin L → Fin N) : Prop :=
  ∀ i, i < L → (i + 2 ≤ L → A2 (gv y i) (gv y (i + 1)) = true) ∧
    (i + 3 ≤ L → A3 (gv y i) (gv y (i + 1)) (gv y (i + 2)) = true) ∧
    (i + 4 ≤ L → A4 (gv y i) (gv y (i + 1)) (gv y (i + 2)) (gv y (i + 3)) = true)

theorem valid_cons {k : ℕ} (a : Fin N) (z : Fin (k + 3) → Fin N) :
    Valid N A2 A3 A4 (Fin.cons a z : Fin (k + 3 + 1) → Fin N) ↔
      (A2 a (gv z 0) = true ∧ A3 a (gv z 0) (gv z 1) = true ∧
        A4 a (gv z 0) (gv z 1) (gv z 2) = true) ∧ Valid N A2 A3 A4 z := by
  unfold Valid
  constructor
  · intro h
    refine ⟨⟨?_, ?_, ?_⟩, fun i hi => ?_⟩
    · have := (h 0 (by omega)).1 (by omega)
      rwa [gv_cons_zero, gv_cons_succ] at this
    · have := (h 0 (by omega)).2.1 (by omega)
      rwa [gv_cons_zero, gv_cons_succ, gv_cons_succ] at this
    · have := (h 0 (by omega)).2.2 (by omega)
      rwa [gv_cons_zero, gv_cons_succ, gv_cons_succ, gv_cons_succ] at this
    · have h' := h (i + 1) (by omega)
      rw [gv_cons_succ, gv_cons_succ, gv_cons_succ, gv_cons_succ] at h'
      exact ⟨fun hh => h'.1 (by omega), fun hh => h'.2.1 (by omega), fun hh => h'.2.2 (by omega)⟩
  · rintro ⟨⟨h2, h3, h4⟩, h⟩ i hi
    rcases i with _ | i
    · rw [gv_cons_zero, gv_cons_succ, gv_cons_succ, gv_cons_succ]
      exact ⟨fun _ => h2, fun _ => h3, fun _ => h4⟩
    · rw [gv_cons_succ, gv_cons_succ, gv_cons_succ, gv_cons_succ]
      by_cases hk : i < k + 3
      · have h' := h i hk
        exact ⟨fun hh => h'.1 (by omega), fun hh => h'.2.1 (by omega), fun hh => h'.2.2 (by omega)⟩
      · exact ⟨fun hh => absurd hh (by omega), fun hh => absurd hh (by omega),
          fun hh => absurd hh (by omega)⟩

theorem valid_three (a b c : Fin N) (z : Fin 0 → Fin N) :
    Valid N A2 A3 A4 (Fin.cons a (Fin.cons b (Fin.cons c z)) : Fin (0 + 1 + 1 + 1) → Fin N) ↔
      (A2 a b = true ∧ A2 b c = true) ∧ A3 a b c = true := by
  unfold Valid
  constructor
  · intro h
    have e1 := (h 0 (by omega)).1 (by omega)
    have e2 := (h 1 (by omega)).1 (by omega)
    have e3 := (h 0 (by omega)).2.1 (by omega)
    simp only [Nat.zero_add, Nat.reduceAdd, gv_cons_zero, gv_c1, gv_c2, gv_c3] at e1 e2 e3
    exact ⟨⟨e1, e2⟩, e3⟩
  · rintro ⟨⟨h2, h2'⟩, h3⟩ i hi
    rcases i with _ | _ | i
    · refine ⟨fun _ => ?_, fun _ => ?_, fun hh => absurd hh (by omega)⟩
      · simp only [Nat.zero_add, Nat.reduceAdd, gv_cons_zero, gv_c1, gv_c2, gv_c3]; exact h2
      · simp only [Nat.zero_add, Nat.reduceAdd, gv_cons_zero, gv_c1, gv_c2, gv_c3]; exact h3
    · refine ⟨fun _ => ?_, fun hh => absurd hh (by omega), fun hh => absurd hh (by omega)⟩
      simp only [Nat.zero_add, Nat.reduceAdd, gv_cons_zero, gv_c1, gv_c2, gv_c3]; exact h2'
    · exact ⟨fun hh => absurd hh (by omega), fun hh => absurd hh (by omega),
        fun hh => absurd hh (by omega)⟩

/-- Continuations: the number of valid words of length `m + 3` beginning with the codes `a b c`. -/
def G : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, b, c => if (A2 a b && A2 b c && A3 a b c) = true then 1 else 0
  | m + 1, a, b, c => if (A2 a b && A3 a b c) = true then
      ∑ d : Fin N, (if A4 a b c d = true then G m b c d else 0) else 0

theorem sum_cons {k : ℕ} (f : (Fin (k + 1) → Fin N) → ℕ) :
    ∑ y, f y = ∑ c : Fin N, ∑ z : Fin k → Fin N, f (Fin.cons c z) := by
  rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Fin N)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem E_eq (m : ℕ) : ∀ a b c : Fin N,
    (∑ z : Fin m → Fin N, if Valid N A2 A3 A4 (Fin.cons a (Fin.cons b (Fin.cons c z))) then 1 else 0) =
      G N A2 A3 A4 m a b c := by
  induction m with
  | zero =>
    intro a b c
    rw [Fintype.sum_unique, G]
    by_cases hh : (A2 a b && A2 b c && A3 a b c) = true
    · rw [if_pos hh, if_pos ((valid_three N A2 A3 A4 a b c _).2 (by simpa using hh))]
    · rw [if_neg hh, if_neg (fun hv => hh (by simpa using (valid_three N A2 A3 A4 a b c _).1 hv))]
  | succ m ih =>
    intro a b c
    rw [sum_cons]
    have step : ∀ (d : Fin N) (z : Fin m → Fin N),
        (if Valid N A2 A3 A4 (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d z)))) then 1 else 0) =
          if (A2 a b && A3 a b c && A4 a b c d) = true then
            (if Valid N A2 A3 A4 (Fin.cons b (Fin.cons c (Fin.cons d z))) then 1 else 0) else 0 := by
      intro d z
      rw [valid_cons]
      simp only [gv_cons_zero, gv_c1, gv_c2, Bool.and_eq_true]
      by_cases hp : (A2 a b = true ∧ A3 a b c = true) ∧ A4 a b c d = true
      · rw [if_pos hp]
        have hp' : A2 (↑a) (↑b) = true ∧ A3 ↑a ↑b ↑c = true ∧ A4 ↑a ↑b ↑c ↑d = true :=
          ⟨hp.1.1, hp.1.2, hp.2⟩
        simp only [hp', true_and]
      · rw [if_neg hp]
        have hp' : ¬ (A2 (↑a) (↑b) = true ∧ A3 ↑a ↑b ↑c = true ∧ A4 ↑a ↑b ↑c ↑d = true) :=
          fun h => hp ⟨⟨h.1, h.2.1⟩, h.2.2⟩
        simp only [hp', false_and, if_false]
    simp only [step]
    rw [G]
    by_cases h23 : (A2 a b && A3 a b c) = true
    · rw [if_pos h23]
      apply Finset.sum_congr rfl
      intro d _
      by_cases h4 : A4 a b c d = true
      · have : (A2 a b && A3 a b c && A4 a b c d) = true := by rw [h23, h4]; rfl
        simp only [if_pos this, if_pos h4]
        exact ih b c d
      · have : ¬ (A2 a b && A3 a b c && A4 a b c d) = true := by
          intro h; exact h4 (by simp only [Bool.and_eq_true] at h; exact h.2)
        simp only [if_neg this, if_neg h4, Finset.sum_const_zero]
    · rw [if_neg h23]
      apply Finset.sum_eq_zero
      intro d _
      have : ¬ (A2 a b && A3 a b c && A4 a b c d) = true := by
        intro h; exact h23 (by simp only [Bool.and_eq_true] at h ⊢; exact h.1)
      simp only [if_neg this, Finset.sum_const_zero]

theorem tot_eq (m : ℕ) : (∑ y : Fin (m + 3) → Fin N, if Valid N A2 A3 A4 y then 1 else 0) =
    ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, G N A2 A3 A4 m a b c := by
  rw [sum_cons]; refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [sum_cons]; refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [sum_cons]; refine Finset.sum_congr rfl (fun c _ => ?_)
  exact E_eq N A2 A3 A4 m a b c

theorem G_invalid (m : ℕ) : ∀ a b c : ℕ, (A2 a b && A2 b c && A3 a b c) = false →
    G N A2 A3 A4 m a b c = 0 := by
  induction m with
  | zero => intro a b c h; simp [G, h]
  | succ m ih =>
    intro a b c h
    rw [G]
    split_ifs with h1
    · apply Finset.sum_eq_zero
      intro d _
      have hbc : A2 b c = false := by
        revert h h1
        generalize A2 a b = p; generalize A2 b c = q; generalize A3 a b c = r
        cases p <;> cases q <;> cases r <;> simp
      split_ifs
      · exact ih b c d (by simp [hbc])
      · rfl
    · rfl

/-! ## The certificate: valid triples with lumped classes -/

variable (VTC : List (ℕ × ℕ × ℕ × ℕ)) (RR : List (List ℕ))

/-- The valid triples of codes, in lexicographic order. -/
def enumVT : List (ℕ × ℕ × ℕ) :=
  (List.range N).flatMap fun a => ((List.range N).filter (fun b => A2 a b)).flatMap fun b =>
    ((List.range N).filter (fun c => A2 b c && A3 a b c)).map fun c => (a, b, c)

theorem mem_enumVT (a b c : ℕ) : (a, b, c) ∈ enumVT N A2 A3 ↔
    a < N ∧ b < N ∧ c < N ∧ (A2 a b && A2 b c && A3 a b c) = true := by
  unfold enumVT
  simp only [List.mem_flatMap, List.mem_range, List.mem_filter, List.mem_map, Prod.mk.injEq,
    Bool.and_eq_true]
  constructor
  · rintro ⟨a', ha, b', ⟨hb, h2⟩, c', ⟨hc, h2', h3⟩, rfl, rfl, rfl⟩
    exact ⟨ha, hb, hc, ⟨h2, h2'⟩, h3⟩
  · rintro ⟨ha, hb, hc, ⟨h2, h2'⟩, h3⟩
    exact ⟨a, ha, b, ⟨hb, h2⟩, c, ⟨hc, h2', h3⟩, rfl, rfl, rfl⟩

/-- The class of a triple, read from the certificate. -/
def clOf (b c d : ℕ) : ℕ :=
  match VTC.find? (fun t => t.1 == b && t.2.1 == c && t.2.2.1 == d) with
  | some t => t.2.2.2
  | none => 0

/-- The sorted classes of the valid successors of a triple. -/
def succCls (a b c : ℕ) : List ℕ :=
  (((List.range N).filter (fun d => A4 a b c d && A2 c d && A3 b c d)).map (clOf VTC b c)).insertionSort
    (· ≤ ·)

def step (v : List ℕ) : List ℕ := RR.map (fun r => (r.map (fun e => v.getD e 0)).sum)

def gvec : ℕ → List ℕ
  | 0 => RR.map (fun _ => 1)
  | m + 1 => step RR (gvec m)

def g (m k : ℕ) : ℕ := (gvec RR m).getD k 0

theorem g_succ (m k : ℕ) : g RR (m + 1) k = ((RR.getD k []).map (g RR m)).sum := by
  simp only [g, gvec, step]
  by_cases hk : k < RR.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getD_eq_getElem _ _ hk]
    rfl
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
    rfl

theorem g_zero (k : ℕ) (hk : k < RR.length) : g RR 0 k = 1 := by
  simp only [g, gvec]
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]

theorem sum_fin_list (n : ℕ) (f : ℕ → ℕ) : (∑ c : Fin n, f c) = ((List.range n).map f).sum := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]; simp

theorem sum_filter_map (l : List ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) :
    ((l.filter p).map f).sum = (l.map (fun c => if p c = true then f c else 0)).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases h : p x = true
    · simp [h, ih]
    · simp [h, ih]

theorem sum_flatMap {α β : Type} (l : List α) (f : α → List β) (h : β → ℕ) :
    ((l.flatMap f).map h).sum = (l.map (fun a => ((f a).map h).sum)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem G_eq_g
    (hK1 : enumVT N A2 A3 = VTC.map (fun t => (t.1, t.2.1, t.2.2.1)))
    (hK2 : VTC.all (fun t => succCls N A2 A3 A4 VTC t.1 t.2.1 t.2.2.1 == RR.getD t.2.2.2 []) = true)
    (hK3 : VTC.all (fun t => decide (t.2.2.2 < RR.length)) = true) (m : ℕ) :
    ∀ t ∈ VTC, G N A2 A3 A4 m t.1 t.2.1 t.2.2.1 = g RR m t.2.2.2 := by
  have hval : ∀ t ∈ VTC, t.1 < N ∧ t.2.1 < N ∧ t.2.2.1 < N ∧
      (A2 t.1 t.2.1 && A2 t.2.1 t.2.2.1 && A3 t.1 t.2.1 t.2.2.1) = true := by
    intro t ht
    have : (t.1, t.2.1, t.2.2.1) ∈ enumVT N A2 A3 := by
      rw [hK1]; exact List.mem_map.2 ⟨t, ht, rfl⟩
    exact (mem_enumVT N A2 A3 _ _ _).1 this
  have hcl : ∀ b c d : ℕ, (b, c, d) ∈ enumVT N A2 A3 →
      ∃ t ∈ VTC, t.1 = b ∧ t.2.1 = c ∧ t.2.2.1 = d ∧ clOf VTC b c d = t.2.2.2 := by
    intro b c d h
    rw [hK1] at h
    obtain ⟨t0, ht0, he⟩ := List.mem_map.1 h
    have hs : (VTC.find? (fun t => t.1 == b && t.2.1 == c && t.2.2.1 == d)).isSome := by
      rw [List.find?_isSome]
      refine ⟨t0, ht0, ?_⟩
      simp only [Prod.mk.injEq] at he
      simp [he.1, he.2.1, he.2.2]
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hs
    have hmem := List.mem_of_find?_eq_some ht
    have hp := List.find?_some ht
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    refine ⟨t, hmem, hp.1.1, hp.1.2, hp.2, ?_⟩
    unfold clOf
    rw [ht]
  induction m with
  | zero =>
    intro t ht
    obtain ⟨_, _, _, hv⟩ := hval t ht
    rw [G, if_pos hv, g_zero RR _ (by
      have := List.all_eq_true.1 hK3 t ht
      simpa using this)]
  | succ m ih =>
    intro t ht
    obtain ⟨a, b, c, k⟩ := t
    obtain ⟨ha, hb, hc, hv⟩ := hval _ ht
    simp only at ha hb hc hv ⊢
    have hab : (A2 a b && A3 a b c) = true := by
      revert hv
      generalize A2 a b = p; generalize A2 b c = q; generalize A3 a b c = r
      cases p <;> cases q <;> cases r <;> simp
    have hbc : A2 b c = true := by
      revert hv
      generalize A2 a b = p; generalize A2 b c = q; generalize A3 a b c = r
      cases p <;> cases q <;> cases r <;> simp
    have h2 := List.all_eq_true.1 hK2 _ ht
    simp only [beq_iff_eq] at h2
    rw [G, if_pos hab, g_succ, ← h2]
    unfold succCls
    rw [((List.perm_insertionSort _ _).map _).sum_eq, List.map_map, sum_filter_map]
    have hterm : ∀ d : Fin N, (if A4 a b c d = true then G N A2 A3 A4 m b c d else 0) =
        (fun d : ℕ => if (A4 a b c d && A2 c d && A3 b c d) = true then
          (g RR m ∘ clOf VTC b c) d else 0) d := by
      intro d
      by_cases h4 : A4 a b c d = true
      · by_cases hd : (A2 c d && A3 b c d) = true
        · have hm : (b, c, (d : ℕ)) ∈ enumVT N A2 A3 := by
            rw [mem_enumVT]
            refine ⟨hb, hc, d.isLt, ?_⟩
            rw [hbc, Bool.true_and]; exact hd
          obtain ⟨t', ht', e1, e2, e3, e4⟩ := hcl b c d hm
          have hi := ih t' ht'
          rw [e1, e2, e3] at hi
          have : (A4 a b c d && A2 c d && A3 b c d) = true := by
            rw [h4, Bool.true_and]; exact hd
          simp only [if_pos h4, if_pos this, Function.comp_apply, e4, hi]
        · have hz : G N A2 A3 A4 m b c d = 0 := G_invalid N A2 A3 A4 m b c d (by
            rw [hbc, Bool.true_and]; simpa using hd)
          have : ¬ (A4 a b c d && A2 c d && A3 b c d) = true := by
            rw [h4, Bool.true_and]; exact hd
          simp only [if_pos h4, hz, if_neg this]
      · have : ¬ (A4 a b c d && A2 c d && A3 b c d) = true := by
          intro h; exact h4 (by simp only [Bool.and_eq_true] at h; exact h.1.1)
        simp only [if_neg h4, if_neg this]
    rw [Finset.sum_congr rfl (fun d _ => hterm d)]
    exact sum_fin_list N (fun d => if (A4 a b c d && A2 c d && A3 b c d) = true then
      (g RR m ∘ clOf VTC b c) d else 0)

theorem tot_cert
    (hK1 : enumVT N A2 A3 = VTC.map (fun t => (t.1, t.2.1, t.2.2.1)))
    (hK2 : VTC.all (fun t => succCls N A2 A3 A4 VTC t.1 t.2.1 t.2.2.1 == RR.getD t.2.2.2 []) = true)
    (hK3 : VTC.all (fun t => decide (t.2.2.2 < RR.length)) = true) (m : ℕ) :
    (∑ y : Fin (m + 3) → Fin N, if Valid N A2 A3 A4 y then 1 else 0) =
      ((VTC.map (fun t => t.2.2.2)).map (g RR m)).sum := by
  rw [tot_eq]
  have hG := G_eq_g N A2 A3 A4 VTC RR hK1 hK2 hK3 m
  -- every term outside the valid triples vanishes
  have hinner : ∀ a b : ℕ, (∑ c : Fin N, G N A2 A3 A4 m a b c) =
      (((List.range N).filter (fun c => A2 a b && A2 b c && A3 a b c)).map
        (fun c => G N A2 A3 A4 m a b c)).sum := by
    intro a b
    rw [sum_fin_list N (fun c => G N A2 A3 A4 m a b c), sum_filter_map]
    congr 1
    apply List.map_congr_left
    intro c _
    try dsimp only
    split_ifs with h
    · rfl
    · exact G_invalid N A2 A3 A4 m a b c (by simpa using h)
  have hsum : (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, G N A2 A3 A4 m a b c) =
      ((enumVT N A2 A3).map (fun t => G N A2 A3 A4 m t.1 t.2.1 t.2.2)).sum := by
    unfold enumVT
    rw [sum_flatMap, sum_fin_list N (fun a => ∑ b : Fin N, ∑ c : Fin N, G N A2 A3 A4 m a b c)]
    congr 1
    apply List.map_congr_left
    intro a _
    try dsimp only
    rw [sum_flatMap, sum_fin_list N (fun b => ∑ c : Fin N, G N A2 A3 A4 m a b c), sum_filter_map]
    congr 1
    apply List.map_congr_left
    intro b _
    try dsimp only
    rw [hinner a b, List.map_map]
    by_cases h2 : A2 a b = true
    · rw [if_pos h2]
      simp only [h2, Bool.true_and]
      rfl
    · rw [if_neg h2]
      have : ∀ c, (A2 a b && A2 b c && A3 a b c) = false := by
        intro c; simp [h2]
      simp [this]
  rw [hsum, hK1, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t ht
  exact hG t ht

end Words

/-! ## The arrays as words of row codes -/

def bt (r j : ℕ) : ℕ := r / 2 ^ j % 2

def M2 (r0 r1 j : ℕ) : ℕ := max (bt r0 j) (bt r1 (j + 1))
def m2 (r0 r1 j : ℕ) : ℕ := min (bt r0 (j + 1)) (bt r1 j)
def M3 (r0 r1 r2 j : ℕ) : ℕ := max (max (bt r0 j) (bt r1 (j + 1))) (bt r2 (j + 2))
def m3 (r0 r1 r2 j : ℕ) : ℕ := min (min (bt r0 (j + 2)) (bt r1 (j + 1))) (bt r2 j)

def C2 (W : ℕ) (a b : ℕ) : Bool := (List.range (W - 2)).all fun j =>
  Nat.ble (M2 a b j + m2 a b (j + 1)) (M2 a b (j + 1) + m2 a b j)

def C3 (W : ℕ) (a b c : ℕ) : Bool := (List.range (W - 1)).all (fun j =>
  Nat.ble (M2 a b j + m2 b c j) (M2 b c j + m2 a b j)) && (List.range (W - 3)).all (fun j =>
  Nat.ble (M3 a b c j + m3 a b c (j + 1)) (M3 a b c (j + 1) + m3 a b c j))

def C4 (W : ℕ) (a b c d : ℕ) : Bool := (List.range (W - 2)).all fun j =>
  Nat.ble (M3 a b c j + m3 b c d j) (M3 b c d j + m3 a b c j)

def getG (W R : ℕ) (x : Fin R → Fin W → Fin 2) (r c : ℕ) : ℤ :=
  if h : r < R ∧ c < W then ((x ⟨r, h.1⟩ ⟨c, h.2⟩).val : ℤ) else 0

def f2G (W R : ℕ) (x : Fin R → Fin W → Fin 2) (i j : ℕ) : ℤ :=
  max (getG W R x i j) (getG W R x (i + 1) (j + 1)) - min (getG W R x i (j + 1)) (getG W R x (i + 1) j)

def f3G (W R : ℕ) (x : Fin R → Fin W → Fin 2) (i j : ℕ) : ℤ :=
  max (max (getG W R x i j) (getG W R x (i + 1) (j + 1))) (getG W R x (i + 2) (j + 2)) -
    min (min (getG W R x i (j + 2)) (getG W R x (i + 1) (j + 1))) (getG W R x (i + 2) j)

def goodG (W R : ℕ) (x : Fin R → Fin W → Fin 2) : Prop :=
  (∀ i j : ℕ, i + 2 ≤ R → j + 2 ≤ W →
      (j + 3 ≤ W → f2G W R x i j ≤ f2G W R x i (j + 1)) ∧ (i + 3 ≤ R → f2G W R x i j ≤ f2G W R x (i + 1) j)) ∧
    (∀ i j : ℕ, i + 3 ≤ R → j + 3 ≤ W →
      (j + 4 ≤ W → f3G W R x i j ≤ f3G W R x i (j + 1)) ∧ (i + 4 ≤ R → f3G W R x i j ≤ f3G W R x (i + 1) j))

def enc (W R : ℕ) (x : Fin R → Fin W → Fin 2) : Fin R → Fin (2 ^ W) := fun i => finFunctionFinEquiv (x i)

theorem get_eq (W R : ℕ) (x : Fin R → Fin W → Fin 2) (r c : ℕ) (hr : r < R) (hc : c < W) :
    getG W R x r c = (bt (gv (enc W R x) r) c : ℤ) := by
  unfold getG gv bt enc
  rw [dif_pos ⟨hr, hc⟩, dif_pos hr]
  have h : ((x ⟨r, hr⟩ ⟨c, hc⟩ : ℕ)) = (finFunctionFinEquiv (x ⟨r, hr⟩) : ℕ) / 2 ^ c % 2 := by
    have := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv (x ⟨r, hr⟩)) ⟨c, hc⟩
    rw [Equiv.symm_apply_apply] at this
    exact this
  exact_mod_cast h

theorem f2_eq (W R : ℕ) (x : Fin R → Fin W → Fin 2) (i j : ℕ) (hi : i + 2 ≤ R) (hj : j + 2 ≤ W) :
    f2G W R x i j = (M2 (gv (enc W R x) i) (gv (enc W R x) (i + 1)) j : ℤ) -
      (m2 (gv (enc W R x) i) (gv (enc W R x) (i + 1)) j : ℤ) := by
  unfold f2G M2 m2
  rw [get_eq W R x i j (by omega) (by omega), get_eq W R x (i + 1) (j + 1) (by omega) (by omega),
    get_eq W R x i (j + 1) (by omega) (by omega), get_eq W R x (i + 1) j (by omega) (by omega)]
  simp only [Nat.cast_max, Nat.cast_min]

theorem f3_eq (W R : ℕ) (x : Fin R → Fin W → Fin 2) (i j : ℕ) (hi : i + 3 ≤ R) (hj : j + 3 ≤ W) :
    f3G W R x i j = (M3 (gv (enc W R x) i) (gv (enc W R x) (i + 1)) (gv (enc W R x) (i + 2)) j : ℤ) -
      (m3 (gv (enc W R x) i) (gv (enc W R x) (i + 1)) (gv (enc W R x) (i + 2)) j : ℤ) := by
  unfold f3G M3 m3
  rw [get_eq W R x i j (by omega) (by omega), get_eq W R x (i + 1) (j + 1) (by omega) (by omega),
    get_eq W R x (i + 2) (j + 2) (by omega) (by omega), get_eq W R x i (j + 2) (by omega) (by omega),
    get_eq W R x (i + 2) j (by omega) (by omega)]
  simp only [Nat.cast_max, Nat.cast_min]

theorem good_iff (W R : ℕ) (x : Fin R → Fin W → Fin 2) :
    goodG W R x ↔ Valid (2 ^ W) (C2 W) (C3 W) (C4 W) (enc W R x) := by
  unfold goodG Valid C2 C3 C4
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.ble_eq]
  constructor
  · rintro ⟨h2, h3⟩ i _
    refine ⟨fun hR j hj => ?_, fun hR => ⟨fun j hj => ?_, fun j hj => ?_⟩, fun hR j hj => ?_⟩
    · have := (h2 i j hR (by omega)).1 (by omega)
      rw [f2_eq W R x i j (by omega) (by omega), f2_eq W R x i (j + 1) (by omega) (by omega)] at this
      omega
    · have := (h2 i j (by omega) (by omega)).2 hR
      rw [f2_eq W R x i j (by omega) (by omega), f2_eq W R x (i + 1) j (by omega) (by omega)] at this
      simp only [Nat.add_assoc, Nat.reduceAdd] at this
      omega
    · have := (h3 i j hR (by omega)).1 (by omega)
      rw [f3_eq W R x i j (by omega) (by omega), f3_eq W R x i (j + 1) (by omega) (by omega)] at this
      omega
    · have := (h3 i j (by omega) (by omega)).2 hR
      rw [f3_eq W R x i j (by omega) (by omega), f3_eq W R x (i + 1) j (by omega) (by omega)] at this
      simp only [Nat.add_assoc, Nat.reduceAdd] at this
      omega
  · intro h
    refine ⟨fun i j hR hW => ⟨fun hW' => ?_, fun hR' => ?_⟩, fun i j hR hW => ⟨fun hW' => ?_, fun hR' => ?_⟩⟩
    · have := (h i (by omega)).1 hR j (by omega)
      rw [f2_eq W R x i j (by omega) (by omega), f2_eq W R x i (j + 1) (by omega) (by omega)]
      omega
    · have := ((h i (by omega)).2.1 hR').1 j (by omega)
      rw [f2_eq W R x i j (by omega) (by omega), f2_eq W R x (i + 1) j (by omega) (by omega)]
      simp only [Nat.add_assoc, Nat.reduceAdd]
      omega
    · have := ((h i (by omega)).2.1 hR).2 j (by omega)
      rw [f3_eq W R x i j (by omega) (by omega), f3_eq W R x i (j + 1) (by omega) (by omega)]
      omega
    · have := (h i (by omega)).2.2 hR' j (by omega)
      rw [f3_eq W R x i j (by omega) (by omega), f3_eq W R x (i + 1) j (by omega) (by omega)]
      simp only [Nat.add_assoc, Nat.reduceAdd]
      omega

theorem count_eq (W R : ℕ) : Set.ncard {x : Fin R → Fin W → Fin 2 | goodG W R x} =
    ∑ y : Fin R → Fin (2 ^ W), if Valid (2 ^ W) (C2 W) (C3 W) (C4 W) y then 1 else 0 := by
  have hs : {x : Fin R → Fin W → Fin 2 | goodG W R x} =
      ↑(Finset.univ.filter (fun x : Fin R → Fin W → Fin 2 => goodG W R x)) := by
    ext x; simp
  rw [hs, Set.ncard_coe_finset, Finset.card_filter]
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) finFunctionFinEquiv) _ _ (fun x => ?_)
  have : (Equiv.arrowCongr (Equiv.refl (Fin R)) finFunctionFinEquiv) x = enc W R x := rfl
  rw [this]
  simp only [good_iff]

/-! ## The certificate -/
def V0 : List (ℕ × ℕ × ℕ × ℕ) := [(0, 0, 0, 0), (0, 0, 1, 1), (0, 0, 32, 2), (0, 0, 33, 3), (0, 0, 48, 3), (0, 0, 49, 3), (0, 0, 56, 3), (0, 0, 57, 3), (0, 0, 60, 3), (0, 0, 61, 3), (0, 0, 62, 3), (0, 0, 63, 2), (0, 1, 60, 3), (0, 1, 61, 3), (0, 1, 62, 3), (0, 1, 63, 2), (0, 32, 32, 2), (0, 32, 33, 3), (0, 63, 0, 2), (0, 63, 32, 3), (1, 63, 0, 2), (1, 63, 32, 3), (2, 63, 0, 2), (2, 63, 1, 1), (2, 63, 32, 3), (2, 63, 33, 3), (3, 63, 0, 2), (3, 63, 1, 1), (3, 63, 32, 3), (3, 63, 33, 3), (6, 63, 0, 2), (6, 63, 1, 1), (6, 63, 3, 4), (6, 63, 32, 3), (6, 63, 33, 3), (6, 63, 35, 3), (7, 63, 0, 2), (7, 63, 1, 1), (7, 63, 3, 4), (7, 63, 32, 3), (7, 63, 33, 3), (7, 63, 35, 3), (8, 40, 40, 2), (8, 40, 41, 3), (10, 42, 42, 5), (10, 43, 40, 3), (10, 43, 41, 3), (10, 43, 42, 5), (10, 43, 43, 6), (11, 42, 42, 5), (11, 43, 40, 3), (11, 43, 41, 3), (11, 43, 42, 5), (11, 43, 43, 6), (12, 40, 40, 2), (12, 40, 41, 3), (14, 43, 40, 3), (14, 43, 41, 3), (14, 43, 42, 5), (14, 43, 43, 6), (14, 47, 32, 3), (14, 47, 33, 3), (14, 47, 35, 3), (14, 47, 39, 3), (14, 47, 40, 3), (14, 47, 41, 3), (14, 47, 43, 6), (14, 47, 47, 7), (14, 63, 0, 2), (14, 63, 1, 1), (14, 63, 3, 4), (14, 63, 7, 8), (14, 63, 32, 3), (14, 63, 33, 3), (14, 63, 35, 3), (14, 63, 39, 3), (15, 43, 40, 3), (15, 43, 41, 3), (15, 43, 42, 5), (15, 43, 43, 6), (15, 47, 32, 3), (15, 47, 33, 3), (15, 47, 35, 3), (15, 47, 39, 3), (15, 47, 40, 3), (15, 47, 41, 3), (15, 47, 43, 6), (15, 47, 47, 7), (15, 63, 0, 2), (15, 63, 1, 1), (15, 63, 3, 4), (15, 63, 7, 8), (15, 63, 32, 3), (15, 63, 33, 3), (15, 63, 35, 3), (15, 63, 39, 3), (16, 0, 32, 2), (16, 0, 33, 3), (16, 0, 48, 3), (16, 0, 49, 3), (16, 0, 56, 3), (16, 0, 57, 3), (16, 0, 60, 3), (16, 0, 61, 3), (16, 0, 62, 3), (16, 0, 63, 2), (16, 1, 60, 3), (16, 1, 61, 3), (16, 1, 62, 3), (16, 1, 63, 2), (16, 16, 16, 9), (16, 16, 17, 3), (16, 16, 48, 3), (16, 16, 49, 3), (16, 32, 32, 2), (16, 32, 33, 3), (20, 20, 20, 10), (20, 20, 21, 9), (20, 20, 52, 3), (20, 20, 53, 3)]
def V1 : List (ℕ × ℕ × ℕ × ℕ) := [(20, 21, 20, 3), (20, 21, 21, 9), (20, 21, 52, 3), (20, 21, 53, 3), (21, 21, 20, 3), (21, 21, 21, 9), (21, 21, 52, 3), (21, 21, 53, 3), (22, 20, 20, 10), (22, 20, 21, 9), (22, 20, 52, 3), (22, 20, 53, 3), (22, 21, 20, 3), (22, 21, 21, 9), (22, 21, 52, 3), (22, 21, 53, 3), (22, 23, 16, 3), (22, 23, 17, 3), (22, 23, 19, 3), (22, 23, 20, 3), (22, 23, 21, 9), (22, 23, 23, 11), (22, 23, 48, 3), (22, 23, 49, 3), (22, 23, 51, 3), (22, 23, 52, 3), (22, 23, 53, 3), (22, 23, 55, 3), (23, 21, 20, 3), (23, 21, 21, 9), (23, 21, 52, 3), (23, 21, 53, 3), (23, 23, 16, 3), (23, 23, 17, 3), (23, 23, 19, 3), (23, 23, 20, 3), (23, 23, 21, 9), (23, 23, 23, 11), (23, 23, 48, 3), (23, 23, 49, 3), (23, 23, 51, 3), (23, 23, 52, 3), (23, 23, 53, 3), (23, 23, 55, 3), (24, 0, 48, 3), (24, 0, 49, 3), (24, 0, 56, 3), (24, 0, 57, 3), (24, 0, 60, 3), (24, 0, 61, 3), (24, 0, 62, 3), (24, 0, 63, 2), (24, 1, 60, 3), (24, 1, 61, 3), (24, 1, 62, 3), (24, 1, 63, 2), (24, 16, 16, 9), (24, 16, 17, 3), (24, 16, 48, 3), (24, 16, 49, 3), (28, 0, 56, 3), (28, 0, 57, 3), (28, 0, 60, 3), (28, 0, 61, 3), (28, 0, 62, 3), (28, 0, 63, 2), (28, 1, 60, 3), (28, 1, 61, 3), (28, 1, 62, 3), (28, 1, 63, 2), (30, 0, 60, 3), (30, 0, 61, 3), (30, 0, 62, 3), (30, 0, 63, 2), (30, 1, 60, 3), (30, 1, 61, 3), (30, 1, 62, 3), (30, 1, 63, 2), (30, 3, 56, 3), (30, 3, 57, 3), (30, 3, 58, 3), (30, 3, 59, 3), (30, 3, 60, 3), (30, 3, 61, 3), (30, 3, 62, 3), (30, 3, 63, 12), (30, 7, 48, 3), (30, 7, 49, 3), (30, 7, 51, 3), (30, 7, 52, 3), (30, 7, 53, 3), (30, 7, 55, 3), (30, 7, 56, 3), (30, 7, 57, 3), (30, 7, 59, 3), (30, 7, 60, 3), (30, 7, 61, 3), (30, 7, 63, 13), (30, 15, 32, 3), (30, 15, 33, 3), (30, 15, 35, 3), (30, 15, 39, 3), (30, 15, 40, 3), (30, 15, 41, 3), (30, 15, 43, 6), (30, 15, 47, 7), (30, 15, 48, 3), (30, 15, 49, 3), (30, 15, 51, 3), (30, 15, 55, 3), (30, 15, 56, 3), (30, 15, 57, 3), (30, 15, 59, 3), (30, 15, 63, 14), (30, 23, 16, 3), (30, 23, 17, 3), (30, 23, 19, 3), (30, 23, 20, 3), (30, 23, 21, 9), (30, 23, 23, 11)]
def V2 : List (ℕ × ℕ × ℕ × ℕ) := [(30, 23, 48, 3), (30, 23, 49, 3), (30, 23, 51, 3), (30, 23, 52, 3), (30, 23, 53, 3), (30, 23, 55, 3), (30, 31, 0, 2), (30, 31, 1, 1), (30, 31, 3, 4), (30, 31, 7, 8), (30, 31, 15, 15), (30, 31, 16, 3), (30, 31, 17, 3), (30, 31, 19, 3), (30, 31, 23, 11), (30, 31, 31, 16), (30, 31, 32, 3), (30, 31, 33, 3), (30, 31, 35, 3), (30, 31, 39, 3), (30, 31, 47, 7), (30, 31, 48, 3), (30, 31, 49, 3), (30, 31, 51, 3), (30, 31, 55, 3), (30, 31, 63, 17), (30, 47, 32, 3), (30, 47, 33, 3), (30, 47, 35, 3), (30, 47, 39, 3), (30, 47, 40, 3), (30, 47, 41, 3), (30, 47, 43, 6), (30, 47, 47, 7), (30, 63, 0, 2), (30, 63, 1, 1), (30, 63, 3, 4), (30, 63, 7, 8), (30, 63, 15, 15), (30, 63, 32, 3), (30, 63, 33, 3), (30, 63, 35, 3), (30, 63, 39, 3), (30, 63, 47, 7), (31, 0, 62, 3), (31, 0, 63, 2), (31, 1, 60, 3), (31, 1, 61, 3), (31, 1, 62, 3), (31, 1, 63, 2), (31, 3, 56, 3), (31, 3, 57, 3), (31, 3, 58, 3), (31, 3, 59, 3), (31, 3, 60, 3), (31, 3, 61, 3), (31, 3, 62, 3), (31, 3, 63, 12), (31, 7, 48, 3), (31, 7, 49, 3), (31, 7, 51, 3), (31, 7, 52, 3), (31, 7, 53, 3), (31, 7, 55, 3), (31, 7, 56, 3), (31, 7, 57, 3), (31, 7, 59, 3), (31, 7, 60, 3), (31, 7, 61, 3), (31, 7, 63, 13), (31, 15, 32, 3), (31, 15, 33, 3), (31, 15, 35, 3), (31, 15, 39, 3), (31, 15, 40, 3), (31, 15, 41, 3), (31, 15, 43, 6), (31, 15, 47, 7), (31, 15, 48, 3), (31, 15, 49, 3), (31, 15, 51, 3), (31, 15, 55, 3), (31, 15, 56, 3), (31, 15, 57, 3), (31, 15, 59, 3), (31, 15, 63, 14), (31, 23, 16, 3), (31, 23, 17, 3), (31, 23, 19, 3), (31, 23, 20, 3), (31, 23, 21, 9), (31, 23, 23, 11), (31, 23, 48, 3), (31, 23, 49, 3), (31, 23, 51, 3), (31, 23, 52, 3), (31, 23, 53, 3), (31, 23, 55, 3), (31, 31, 0, 2), (31, 31, 1, 1), (31, 31, 3, 4), (31, 31, 7, 8), (31, 31, 15, 15), (31, 31, 16, 3), (31, 31, 17, 3), (31, 31, 19, 3), (31, 31, 23, 11), (31, 31, 31, 16), (31, 31, 32, 3), (31, 31, 33, 3), (31, 31, 35, 3), (31, 31, 39, 3), (31, 31, 47, 7), (31, 31, 48, 3), (31, 31, 49, 3), (31, 31, 51, 3), (31, 31, 55, 3), (31, 31, 63, 17), (31, 47, 32, 3), (31, 47, 33, 3)]
def V3 : List (ℕ × ℕ × ℕ × ℕ) := [(31, 47, 35, 3), (31, 47, 39, 3), (31, 47, 40, 3), (31, 47, 41, 3), (31, 47, 43, 6), (31, 47, 47, 7), (31, 63, 0, 2), (31, 63, 1, 1), (31, 63, 3, 4), (31, 63, 7, 8), (31, 63, 15, 15), (31, 63, 32, 3), (31, 63, 33, 3), (31, 63, 35, 3), (31, 63, 39, 3), (31, 63, 47, 7), (32, 0, 0, 0), (32, 0, 1, 1), (32, 0, 32, 2), (32, 0, 33, 3), (32, 0, 48, 3), (32, 0, 49, 3), (32, 0, 56, 3), (32, 0, 57, 3), (32, 0, 60, 3), (32, 0, 61, 3), (32, 0, 62, 3), (32, 0, 63, 2), (32, 1, 60, 3), (32, 1, 61, 3), (32, 1, 62, 3), (32, 1, 63, 2), (32, 32, 32, 2), (32, 32, 33, 3), (40, 40, 40, 2), (40, 40, 41, 3), (42, 42, 42, 5), (42, 43, 40, 3), (42, 43, 41, 3), (42, 43, 42, 5), (42, 43, 43, 6), (43, 42, 42, 5), (43, 43, 40, 3), (43, 43, 41, 3), (43, 43, 42, 5), (43, 43, 43, 6), (44, 40, 40, 2), (44, 40, 41, 3), (46, 43, 40, 3), (46, 43, 41, 3), (46, 43, 42, 5), (46, 43, 43, 6), (46, 47, 32, 3), (46, 47, 33, 3), (46, 47, 35, 3), (46, 47, 39, 3), (46, 47, 40, 3), (46, 47, 41, 3), (46, 47, 43, 6), (46, 47, 47, 7), (47, 43, 40, 3), (47, 43, 41, 3), (47, 43, 42, 5), (47, 43, 43, 6), (47, 47, 32, 3), (47, 47, 33, 3), (47, 47, 35, 3), (47, 47, 39, 3), (47, 47, 40, 3), (47, 47, 41, 3), (47, 47, 43, 6), (47, 47, 47, 7), (48, 0, 32, 2), (48, 0, 33, 3), (48, 0, 48, 3), (48, 0, 49, 3), (48, 0, 56, 3), (48, 0, 57, 3), (48, 0, 60, 3), (48, 0, 61, 3), (48, 0, 62, 3), (48, 0, 63, 2), (48, 1, 60, 3), (48, 1, 61, 3), (48, 1, 62, 3), (48, 1, 63, 2), (48, 32, 32, 2), (48, 32, 33, 3), (56, 0, 48, 3), (56, 0, 49, 3), (56, 0, 56, 3), (56, 0, 57, 3), (56, 0, 60, 3), (56, 0, 61, 3), (56, 0, 62, 3), (56, 0, 63, 2), (56, 1, 60, 3), (56, 1, 61, 3), (56, 1, 62, 3), (56, 1, 63, 2), (60, 0, 56, 3), (60, 0, 57, 3), (60, 0, 60, 3), (60, 0, 61, 3), (60, 0, 62, 3), (60, 0, 63, 2), (60, 1, 60, 3), (60, 1, 61, 3), (60, 1, 62, 3), (60, 1, 63, 2), (62, 0, 60, 3), (62, 0, 61, 3), (62, 0, 62, 3), (62, 0, 63, 2), (62, 1, 60, 3), (62, 1, 61, 3), (62, 1, 62, 3), (62, 1, 63, 2), (62, 3, 56, 3), (62, 3, 57, 3)]
def V4 : List (ℕ × ℕ × ℕ × ℕ) := [(62, 3, 58, 3), (62, 3, 59, 3), (62, 3, 60, 3), (62, 3, 61, 3), (62, 3, 62, 3), (62, 3, 63, 12), (62, 7, 48, 3), (62, 7, 49, 3), (62, 7, 51, 3), (62, 7, 52, 3), (62, 7, 53, 3), (62, 7, 55, 3), (62, 7, 56, 3), (62, 7, 57, 3), (62, 7, 59, 3), (62, 7, 60, 3), (62, 7, 61, 3), (62, 7, 63, 13), (62, 15, 32, 3), (62, 15, 33, 3), (62, 15, 35, 3), (62, 15, 39, 3), (62, 15, 40, 3), (62, 15, 41, 3), (62, 15, 43, 6), (62, 15, 47, 7), (62, 15, 48, 3), (62, 15, 49, 3), (62, 15, 51, 3), (62, 15, 55, 3), (62, 15, 56, 3), (62, 15, 57, 3), (62, 15, 59, 3), (62, 15, 63, 14), (62, 31, 0, 2), (62, 31, 1, 1), (62, 31, 3, 4), (62, 31, 7, 8), (62, 31, 15, 15), (62, 31, 16, 3), (62, 31, 17, 3), (62, 31, 19, 3), (62, 31, 23, 11), (62, 31, 31, 16), (62, 31, 32, 3), (62, 31, 33, 3), (62, 31, 35, 3), (62, 31, 39, 3), (62, 31, 47, 7), (62, 31, 48, 3), (62, 31, 49, 3), (62, 31, 51, 3), (62, 31, 55, 3), (62, 31, 63, 17), (62, 47, 32, 3), (62, 47, 33, 3), (62, 47, 35, 3), (62, 47, 39, 3), (62, 47, 40, 3), (62, 47, 41, 3), (62, 47, 43, 6), (62, 47, 47, 7), (62, 63, 0, 2), (62, 63, 1, 1), (62, 63, 3, 4), (62, 63, 7, 8), (62, 63, 15, 15), (62, 63, 31, 16), (62, 63, 32, 3), (62, 63, 33, 3), (62, 63, 35, 3), (62, 63, 39, 3), (62, 63, 47, 7), (62, 63, 63, 18), (63, 0, 62, 3), (63, 0, 63, 2), (63, 1, 60, 3), (63, 1, 61, 3), (63, 1, 62, 3), (63, 1, 63, 2), (63, 3, 56, 3), (63, 3, 57, 3), (63, 3, 58, 3), (63, 3, 59, 3), (63, 3, 60, 3), (63, 3, 61, 3), (63, 3, 62, 3), (63, 3, 63, 12), (63, 7, 48, 3), (63, 7, 49, 3), (63, 7, 51, 3), (63, 7, 52, 3), (63, 7, 53, 3), (63, 7, 55, 3), (63, 7, 56, 3), (63, 7, 57, 3), (63, 7, 59, 3), (63, 7, 60, 3), (63, 7, 61, 3), (63, 7, 63, 13), (63, 15, 32, 3), (63, 15, 33, 3), (63, 15, 35, 3), (63, 15, 39, 3), (63, 15, 40, 3), (63, 15, 41, 3), (63, 15, 43, 6), (63, 15, 47, 7), (63, 15, 48, 3), (63, 15, 49, 3), (63, 15, 51, 3), (63, 15, 55, 3), (63, 15, 56, 3), (63, 15, 57, 3), (63, 15, 59, 3), (63, 15, 63, 14), (63, 31, 0, 2), (63, 31, 1, 1), (63, 31, 3, 4), (63, 31, 7, 8)]
def V5 : List (ℕ × ℕ × ℕ × ℕ) := [(63, 31, 15, 15), (63, 31, 16, 3), (63, 31, 17, 3), (63, 31, 19, 3), (63, 31, 23, 11), (63, 31, 31, 16), (63, 31, 32, 3), (63, 31, 33, 3), (63, 31, 35, 3), (63, 31, 39, 3), (63, 31, 47, 7), (63, 31, 48, 3), (63, 31, 49, 3), (63, 31, 51, 3), (63, 31, 55, 3), (63, 31, 63, 17), (63, 47, 32, 3), (63, 47, 33, 3), (63, 47, 35, 3), (63, 47, 39, 3), (63, 47, 40, 3), (63, 47, 41, 3), (63, 47, 43, 6), (63, 47, 47, 7), (63, 63, 0, 2), (63, 63, 1, 1), (63, 63, 3, 4), (63, 63, 7, 8), (63, 63, 15, 15), (63, 63, 31, 16), (63, 63, 32, 3), (63, 63, 33, 3), (63, 63, 35, 3), (63, 63, 39, 3), (63, 63, 47, 7), (63, 63, 63, 18)]
def VTC : List (ℕ × ℕ × ℕ × ℕ) := V0 ++ V1 ++ V2 ++ V3 ++ V4 ++ V5
def RR : List (List ℕ) := [[0, 1, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3], [2, 3], [], [3, 3, 3, 3, 3, 3, 3, 12], [5], [3, 3, 5, 6], [3, 3, 3, 3, 3, 3, 6, 7], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13], [3, 3, 3, 9], [3, 3, 9, 10], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 9, 11], [1, 2, 3, 3], [1, 2, 3, 3, 3, 4], [1, 2, 3, 3, 3, 3, 4, 8], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 6, 7, 14], [1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 7, 8, 11, 15, 16, 17], [1, 2, 3, 3, 3, 3, 4, 7, 8, 15], [1, 2, 3, 3, 3, 3, 4, 7, 8, 15, 16, 18]]

set_option maxRecDepth 100000 in
theorem K1 : enumVT (2 ^ 6) (C2 6) (C3 6) = VTC.map (fun t => (t.1, t.2.1, t.2.2.1)) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem K3 : VTC.all (fun t => decide (t.2.2.2 < RR.length)) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem K2_V0 : V0.all (fun t => succCls (2 ^ 6) (C2 6) (C3 6) (C4 6) VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem K2_V1 : V1.all (fun t => succCls (2 ^ 6) (C2 6) (C3 6) (C4 6) VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem K2_V2 : V2.all (fun t => succCls (2 ^ 6) (C2 6) (C3 6) (C4 6) VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem K2_V3 : V3.all (fun t => succCls (2 ^ 6) (C2 6) (C3 6) (C4 6) VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem K2_V4 : V4.all (fun t => succCls (2 ^ 6) (C2 6) (C3 6) (C4 6) VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem K2_V5 : V5.all (fun t => succCls (2 ^ 6) (C2 6) (C3 6) (C4 6) VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = true := by decide +kernel

theorem K2 : VTC.all (fun t => succCls (2 ^ 6) (C2 6) (C3 6) (C4 6) VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = true := by
  rw [show VTC.all (fun t => succCls (2 ^ 6) (C2 6) (C3 6) (C4 6) VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = (V0 ++ V1 ++ V2 ++ V3 ++ V4 ++ V5).all (fun t => succCls (2 ^ 6) (C2 6) (C3 6) (C4 6) VTC
      t.1 t.2.1 t.2.2.1 == RR.getD t.2.2.2 []) from rfl]
  simp only [List.all_append, K2_V0, K2_V1, K2_V2, K2_V3, K2_V4, K2_V5, Bool.and_self]

def CL : List ℕ := VTC.map (fun t => t.2.2.2)

def s (m : ℕ) : ℕ := (CL.map (g RR m)).sum

theorem a_succ (m : ℕ) : OMA.S_oeis_a253506.a (m + 1) = s m := by
  show Set.ncard {x : Fin (m + 3) → Fin 6 → Fin 2 | goodG 6 (m + 3) x} = _
  rw [count_eq, tot_cert (2 ^ 6) (C2 6) (C3 6) (C4 6) VTC RR K1 K2 K3 m]
  rfl

/-! ## The class vectors -/
def L0 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def L1 : List ℕ := [12, 4, 2, 0, 8, 1, 4, 8, 12, 4, 4, 12, 4, 6, 8, 16, 20, 10, 12]
def L2 : List ℕ := [20, 2, 2, 0, 4, 1, 5, 12, 6, 4, 8, 16, 6, 14, 26, 20, 92, 50, 82]
def L3 : List ℕ := [26, 2, 2, 0, 6, 1, 6, 17, 14, 4, 12, 20, 4, 8, 14, 43, 204, 46, 220]
def L4 : List ℕ := [32, 2, 2, 0, 4, 1, 7, 23, 8, 4, 16, 24, 4, 10, 24, 37, 354, 84, 508]
def L5 : List ℕ := [38, 2, 2, 0, 4, 1, 8, 30, 10, 4, 20, 28, 4, 8, 16, 54, 538, 76, 938]
def L6 : List ℕ := [44, 2, 2, 0, 4, 1, 9, 38, 8, 4, 24, 32, 4, 8, 18, 54, 744, 102, 1578]
def L7 : List ℕ := [50, 2, 2, 0, 4, 1, 10, 47, 8, 4, 28, 36, 4, 8, 16, 65, 986, 108, 2430]
def L8 : List ℕ := [56, 2, 2, 0, 4, 1, 11, 57, 8, 4, 32, 40, 4, 8, 16, 73, 1258, 128, 3544]
def L9 : List ℕ := [62, 2, 2, 0, 4, 1, 12, 68, 8, 4, 36, 44, 4, 8, 16, 84, 1572, 146, 4948]
def L10 : List ℕ := [68, 2, 2, 0, 4, 1, 13, 80, 8, 4, 40, 48, 4, 8, 16, 96, 1930, 168, 6688]
def L11 : List ℕ := [74, 2, 2, 0, 4, 1, 14, 93, 8, 4, 44, 52, 4, 8, 16, 109, 2338, 192, 8810]
def L12 : List ℕ := [80, 2, 2, 0, 4, 1, 15, 107, 8, 4, 48, 56, 4, 8, 16, 123, 2800, 218, 11366]
def L13 : List ℕ := [86, 2, 2, 0, 4, 1, 16, 122, 8, 4, 52, 60, 4, 8, 16, 138, 3320, 246, 14412]
def L14 : List ℕ := [92, 2, 2, 0, 4, 1, 17, 138, 8, 4, 56, 64, 4, 8, 16, 154, 3902, 276, 18008]

theorem gv0 : gvec RR 0 = L0 := by decide +kernel

theorem gv1 : gvec RR 1 = L1 := by
  rw [show gvec RR 1 = step RR (gvec RR 0) from rfl, gv0]
  decide +kernel

theorem gv2 : gvec RR 2 = L2 := by
  rw [show gvec RR 2 = step RR (gvec RR 1) from rfl, gv1]
  decide +kernel

theorem gv3 : gvec RR 3 = L3 := by
  rw [show gvec RR 3 = step RR (gvec RR 2) from rfl, gv2]
  decide +kernel

theorem gv4 : gvec RR 4 = L4 := by
  rw [show gvec RR 4 = step RR (gvec RR 3) from rfl, gv3]
  decide +kernel

theorem gv5 : gvec RR 5 = L5 := by
  rw [show gvec RR 5 = step RR (gvec RR 4) from rfl, gv4]
  decide +kernel

theorem gv6 : gvec RR 6 = L6 := by
  rw [show gvec RR 6 = step RR (gvec RR 5) from rfl, gv5]
  decide +kernel

theorem gv7 : gvec RR 7 = L7 := by
  rw [show gvec RR 7 = step RR (gvec RR 6) from rfl, gv6]
  decide +kernel

theorem gv8 : gvec RR 8 = L8 := by
  rw [show gvec RR 8 = step RR (gvec RR 7) from rfl, gv7]
  decide +kernel

theorem gv9 : gvec RR 9 = L9 := by
  rw [show gvec RR 9 = step RR (gvec RR 8) from rfl, gv8]
  decide +kernel

theorem gv10 : gvec RR 10 = L10 := by
  rw [show gvec RR 10 = step RR (gvec RR 9) from rfl, gv9]
  decide +kernel

theorem gv11 : gvec RR 11 = L11 := by
  rw [show gvec RR 11 = step RR (gvec RR 10) from rfl, gv10]
  decide +kernel

theorem gv12 : gvec RR 12 = L12 := by
  rw [show gvec RR 12 = step RR (gvec RR 11) from rfl, gv11]
  decide +kernel

theorem gv13 : gvec RR 13 = L13 := by
  rw [show gvec RR 13 = step RR (gvec RR 12) from rfl, gv12]
  decide +kernel

theorem gv14 : gvec RR 14 = L14 := by
  rw [show gvec RR 14 = step RR (gvec RR 13) from rfl, gv13]
  decide +kernel

theorem s0 : s 0 = 636 := by
  rw [s, show g RR 0 = fun k => L0.getD k 0 from funext fun k => by rw [g, gv0]]
  decide +kernel

theorem s1 : s 1 = 1196 := by
  rw [s, show g RR 1 = fun k => L1.getD k 0 from funext fun k => by rw [g, gv1]]
  decide +kernel

theorem s2 : s 2 = 2088 := by
  rw [s, show g RR 2 = fun k => L2.getD k 0 from funext fun k => by rw [g, gv2]]
  decide +kernel

theorem s3 : s 3 = 3400 := by
  rw [s, show g RR 3 = fun k => L3.getD k 0 from funext fun k => by rw [g, gv3]]
  decide +kernel

theorem s4 : s 4 = 5136 := by
  rw [s, show g RR 4 = fun k => L4.getD k 0 from funext fun k => by rw [g, gv4]]
  decide +kernel

theorem s5 : s 5 = 7396 := by
  rw [s, show g RR 5 = fun k => L5.getD k 0 from funext fun k => by rw [g, gv5]]
  decide +kernel

theorem s6 : s 6 = 10236 := by
  rw [s, show g RR 6 = fun k => L6.getD k 0 from funext fun k => by rw [g, gv6]]
  decide +kernel

theorem s7 : s 7 = 13748 := by
  rw [s, show g RR 7 = fun k => L7.getD k 0 from funext fun k => by rw [g, gv7]]
  decide +kernel

theorem s8 : s 8 = 18024 := by
  rw [s, show g RR 8 = fun k => L8.getD k 0 from funext fun k => by rw [g, gv8]]
  decide +kernel

theorem s9 : s 9 = 23168 := by
  rw [s, show g RR 9 = fun k => L9.getD k 0 from funext fun k => by rw [g, gv9]]
  decide +kernel

theorem s10 : s 10 = 29292 := by
  rw [s, show g RR 10 = fun k => L10.getD k 0 from funext fun k => by rw [g, gv10]]
  decide +kernel

theorem s11 : s 11 = 36516 := by
  rw [s, show g RR 11 = fun k => L11.getD k 0 from funext fun k => by rw [g, gv11]]
  decide +kernel

theorem s12 : s 12 = 44968 := by
  rw [s, show g RR 12 = fun k => L12.getD k 0 from funext fun k => by rw [g, gv12]]
  decide +kernel

theorem s13 : s 13 = 54784 := by
  rw [s, show g RR 13 = fun k => L13.getD k 0 from funext fun k => by rw [g, gv13]]
  decide +kernel

theorem rows_lt (k e : ℕ) (he : e ∈ RR.getD k []) : e < RR.length := by
  have h : RR.all (fun r => r.all (fun e => decide (e < RR.length))) = true := by decide +kernel
  by_cases hk : k < RR.length
  · rw [List.getD_eq_getElem _ _ hk] at he
    have := List.all_eq_true.1 h _ (List.getElem_mem hk)
    simpa using List.all_eq_true.1 this e he
  · rw [List.getD_eq_default _ _ (by omega)] at he
    simp at he

theorem RR_len : RR.length = 19 := rfl

theorem vec_base : (List.range 19).all (fun k => 5 * L10.getD k 0 + 10 * L12.getD k 0 + L14.getD k 0 == L9.getD k 0 + 10 * L11.getD k 0 + 5 * L13.getD k 0) = true := by decide +kernel

theorem vec_id (m : ℕ) (hm : 9 ≤ m) : ∀ k, k < RR.length →
    5 * g RR (m + 1) k + 10 * g RR (m + 3) k + g RR (m + 5) k = g RR m k + 10 * g RR (m + 2) k + 5 * g RR (m + 4) k := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro k hk
    have h := List.all_eq_true.1 vec_base k (List.mem_range.2 (by rw [RR_len] at hk; exact hk))
    simp only [beq_iff_eq] at h
    simp only [g, Nat.reduceAdd, gv9, gv10, gv11, gv12, gv13, gv14]
    exact h
  | succ m hm ih =>
    intro k _
    rw [show m + 1 + 1 = (m + 1) + 1 by ring, show m + 1 + 2 = (m + 2) + 1 by ring, show m + 1 + 3 = (m + 3) + 1 by ring, show m + 1 + 4 = (m + 4) + 1 by ring, show m + 1 + 5 = (m + 5) + 1 by ring, g_succ, g_succ, g_succ, g_succ, g_succ, g_succ]
    simp only [← List.sum_map_mul_left, ← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro e he
    exact ih e (rows_lt k e he)

theorem CL_lt : ∀ k ∈ CL, k < RR.length := by
  intro k hk
  unfold CL at hk
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hk
  simpa using List.all_eq_true.1 K3 t ht

theorem s_rec (m : ℕ) (hm : 9 ≤ m) :
    5 * s (m + 1) + 10 * s (m + 3) + s (m + 5) = s m + 10 * s (m + 2) + 5 * s (m + 4) := by
  simp only [s, ← List.sum_map_mul_left, ← List.sum_map_add]
  exact congrArg List.sum (List.map_congr_left (fun k hk => vec_id m hm k (CL_lt k hk)))

def F (m : ℕ) : ℚ := (-12 : ℚ) + (288 : ℚ) * ((m : ℚ) + 1) + (329 / 3 : ℚ) * ((m : ℚ) + 1) ^ 2 + (6 : ℚ) * ((m : ℚ) + 1) ^ 3 + (1 / 3 : ℚ) * ((m : ℚ) + 1) ^ 4

def cf : ℕ → ℚ
  | 0 => -1 | 1 => 5 | 2 => -10 | 3 => 10 | 4 => -5 | 5 => 1 | _ => 0

theorem s_rec_q (m : ℕ) (hm : 9 ≤ m) : ∑ j ∈ Finset.range 6, cf j * (s (m + j) : ℚ) = 0 := by
  have h := s_rec m hm
  have h' : ((5 * s (m + 1) + 10 * s (m + 3) + s (m + 5) : ℕ) : ℚ) = ((s m + 10 * s (m + 2) + 5 * s (m + 4) : ℕ) : ℚ) := by
    rw [h]
  push_cast at h'
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cf]
  simp only [Nat.add_zero] at h' ⊢
  linarith

theorem F_rec (m : ℕ) : ∑ j ∈ Finset.range 6, cf j * F (m + j) = 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cf, F]
  push_cast
  ring

theorem closed_s (m : ℕ) (hm : 6 ≤ m) : (s m : ℚ) = F m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hM : m < 14
    · interval_cases m
      · rw [s6]; norm_num [F]
      · rw [s7]; norm_num [F]
      · rw [s8]; norm_num [F]
      · rw [s9]; norm_num [F]
      · rw [s10]; norm_num [F]
      · rw [s11]; norm_num [F]
      · rw [s12]; norm_num [F]
      · rw [s13]; norm_num [F]
    · obtain ⟨p, rfl⟩ : ∃ p, m = p + 5 := ⟨m - 5, by omega⟩
      have e1 := s_rec_q p (by omega)
      have e2 := F_rec p
      rw [Finset.sum_range_succ] at e1 e2
      have hc : cf 5 = 1 := rfl
      rw [hc, one_mul] at e1 e2
      have : ∑ j ∈ Finset.range 5, cf j * (s (p + j) : ℚ) = ∑ j ∈ Finset.range 5, cf j * F (p + j) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        rw [ih (p + j) (by omega) (by omega)]
      linarith

theorem closed (n : ℕ) (hn : 7 ≤ n) : (OMA.S_oeis_a253506.a n : ℚ) = (1 / 3 : ℚ) * (n : ℚ) ^ 4 + (6 : ℚ) * (n : ℚ) ^ 3 + (329 / 3 : ℚ) * (n : ℚ) ^ 2 + (288 : ℚ) * (n : ℚ) + (-12 : ℚ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [a_succ, closed_s m (by omega), F]
  push_cast
  ring

theorem v1 : OMA.S_oeis_a253506.a 1 = 636 := by rw [a_succ, s0]
theorem v2 : OMA.S_oeis_a253506.a 2 = 1196 := by rw [a_succ, s1]
theorem v3 : OMA.S_oeis_a253506.a 3 = 2088 := by rw [a_succ, s2]
theorem v4 : OMA.S_oeis_a253506.a 4 = 3400 := by rw [a_succ, s3]
theorem v5 : OMA.S_oeis_a253506.a 5 = 5136 := by rw [a_succ, s4]
theorem v6 : OMA.S_oeis_a253506.a 6 = 7396 := by rw [a_succ, s5]
theorem v7 : OMA.S_oeis_a253506.a 7 = 10236 := by rw [a_succ, s6]
theorem v8 : OMA.S_oeis_a253506.a 8 = 13748 := by rw [a_succ, s7]
theorem v9 : OMA.S_oeis_a253506.a 9 = 18024 := by rw [a_succ, s8]
theorem v10 : OMA.S_oeis_a253506.a 10 = 23168 := by rw [a_succ, s9]
theorem v11 : OMA.S_oeis_a253506.a 11 = 29292 := by rw [a_succ, s10]
theorem v12 : OMA.S_oeis_a253506.a 12 = 36516 := by rw [a_succ, s11]
theorem v13 : OMA.S_oeis_a253506.a 13 = 44968 := by rw [a_succ, s12]
theorem v14 : OMA.S_oeis_a253506.a 14 = 54784 := by rw [a_succ, s13]

theorem part_rec : ∀ n : ℕ, 11 < n → (OMA.S_oeis_a253506.a n : ℤ) = 5 * (OMA.S_oeis_a253506.a (n - 1) : ℤ) - 10 * (OMA.S_oeis_a253506.a (n - 2) : ℤ) + 10 * (OMA.S_oeis_a253506.a (n - 3) : ℤ) - 5 * (OMA.S_oeis_a253506.a (n - 4) : ℤ) + (OMA.S_oeis_a253506.a (n - 5) : ℤ) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
  rw [show m + 12 - 1 = m + 11 by omega]
  rw [show m + 12 - 2 = m + 10 by omega]
  rw [show m + 12 - 3 = m + 9 by omega]
  rw [show m + 12 - 4 = m + 8 by omega]
  rw [show m + 12 - 5 = m + 7 by omega]
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [closed (m + 12) (by omega)]
  rw [closed (m + 11) (by omega)]
  rw [closed (m + 10) (by omega)]
  rw [closed (m + 9) (by omega)]
  rw [closed (m + 8) (by omega)]
  rw [closed (m + 7) (by omega)]
  push_cast
  ring

open PowerSeries in
theorem part_gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (OMA.S_oeis_a253506.a n : ℤ)) * (1 - X) ^ 5 =
    4 * X * (159 - 496 * X + 617 * X ^ 2 - 360 * X ^ 3 + 59 * X ^ 4 + 45 * X ^ 5 - 35 * X ^ 6 + 20 * X ^ 7 - 9 * X ^ 8 + 3 * X ^ 9 - X ^ 10) := by
  have hQ : ((1 - X) ^ 5 : PowerSeries ℤ) = 1 - C 5 * X ^ 1 + C 10 * X ^ 2 - C 10 * X ^ 3 + C 5 * X ^ 4 - C 1 * X ^ 5 := by
    simp only [map_ofNat, map_one]
    ring
  have hP : (4 * X * (159 - 496 * X + 617 * X ^ 2 - 360 * X ^ 3 + 59 * X ^ 4 + 45 * X ^ 5 - 35 * X ^ 6 + 20 * X ^ 7 - 9 * X ^ 8 + 3 * X ^ 9 - X ^ 10) : PowerSeries ℤ) = C 636 * X ^ 1 - C 1984 * X ^ 2 + C 2468 * X ^ 3 - C 1440 * X ^ 4 + C 236 * X ^ 5 + C 180 * X ^ 6 - C 140 * X ^ 7 + C 80 * X ^ 8 - C 36 * X ^ 9 + C 12 * X ^ 10 - C 4 * X ^ 11 := by
    simp only [map_ofNat]
    ring
  rw [hQ, hP, mul_comm]
  ext n
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub,
    coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_X_pow]
  by_cases hn : n < 13
  · interval_cases n <;> norm_num [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
    simp only [if_pos (show 1 ≤ m + 13 by omega), if_pos (show 2 ≤ m + 13 by omega), if_pos (show 3 ≤ m + 13 by omega), if_pos (show 4 ≤ m + 13 by omega), if_pos (show 5 ≤ m + 13 by omega), if_neg (show m + 13 - 1 ≠ 0 by omega), if_neg (show m + 13 - 2 ≠ 0 by omega), if_neg (show m + 13 - 3 ≠ 0 by omega), if_neg (show m + 13 - 4 ≠ 0 by omega), if_neg (show m + 13 - 5 ≠ 0 by omega), if_neg (show m + 13 ≠ 1 by omega), if_neg (show m + 13 ≠ 2 by omega), if_neg (show m + 13 ≠ 3 by omega), if_neg (show m + 13 ≠ 4 by omega), if_neg (show m + 13 ≠ 5 by omega), if_neg (show m + 13 ≠ 6 by omega), if_neg (show m + 13 ≠ 7 by omega), if_neg (show m + 13 ≠ 8 by omega), if_neg (show m + 13 ≠ 9 by omega), if_neg (show m + 13 ≠ 10 by omega), if_neg (show m + 13 ≠ 11 by omega), if_neg (show m + 13 ≠ 0 by omega)]
    rw [show m + 13 - 1 = m + 12 by omega]
    rw [show m + 13 - 2 = m + 11 by omega]
    rw [show m + 13 - 3 = m + 10 by omega]
    rw [show m + 13 - 4 = m + 9 by omega]
    rw [show m + 13 - 5 = m + 8 by omega]
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [closed (m + 13) (by omega)]
    rw [closed (m + 12) (by omega)]
    rw [closed (m + 11) (by omega)]
    rw [closed (m + 10) (by omega)]
    rw [closed (m + 9) (by omega)]
    rw [closed (m + 8) (by omega)]
    push_cast
    ring

theorem main_proof :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else OMA.S_oeis_a253506.a n) * (1 - PowerSeries.X) ^ 5 =
      4 * PowerSeries.X * (159 - 496 * PowerSeries.X + 617 * PowerSeries.X ^ 2 - 360 * PowerSeries.X ^ 3 + 59 * PowerSeries.X ^ 4 + 45 * PowerSeries.X ^ 5 - 35 * PowerSeries.X ^ 6 + 20 * PowerSeries.X ^ 7 - 9 * PowerSeries.X ^ 8 + 3 * PowerSeries.X ^ 9 - PowerSeries.X ^ 10) ∧
    (∀ n : ℕ, 11 < n → (OMA.S_oeis_a253506.a n : ℤ) = 5 * (OMA.S_oeis_a253506.a (n - 1) : ℤ) - 10 * (OMA.S_oeis_a253506.a (n - 2) : ℤ) + 10 * (OMA.S_oeis_a253506.a (n - 3) : ℤ) - 5 * (OMA.S_oeis_a253506.a (n - 4) : ℤ) + (OMA.S_oeis_a253506.a (n - 5) : ℤ)) ∧
    (∀ n : ℕ, 6 < n → (OMA.S_oeis_a253506.a n : ℚ) = (1 / 3 : ℚ) * (n : ℚ) ^ 4 + (6 : ℚ) * (n : ℚ) ^ 3 + (329 / 3 : ℚ) * (n : ℚ) ^ 2 + (288 : ℚ) * (n : ℚ) + (-12 : ℚ)) :=
  ⟨part_gf, part_rec, fun n hn => closed n (by omega)⟩

end OMA.P_oeis_a253506

theorem OMA.solution : type_of% @OMA.S_oeis_a253506.main := OMA.P_oeis_a253506.main_proof
