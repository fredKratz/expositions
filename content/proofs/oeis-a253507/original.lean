import OMAStatements.S_oeis_a253507
import Mathlib

/-!
# Proof of the formulas of OEIS A253507

Reading the array row by row, it is a word of row codes (Fin 2^7, bit j = column j) in which every
window of 2, 3 and 4 consecutive rows satisfies a local condition (`C2`, `C3`, `C4`, all decidable on
codes). The continuation counts `G m a b c` (valid words of length m + 3 that begin with a, b, c)
satisfy a three-row transfer recursion. The certificate lists the 884 valid triples of rows with
a class each (21 classes, a lumping of the transfer recursion); the kernel checks that the triples are
exactly the valid ones and that the sorted classes of the valid successors of every triple are the
successor list of its class. Then a(m + 1) is a fixed linear combination of the class vectors, which
are annihilated by (E - 1)^5 from m = 11 on; with the first 16 values computed by the kernel this
gives the polynomial for n > 8, and the recurrence and the generating function follow.
-/

namespace OMA.P_oeis_a253507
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
def V0 : List ℕ := [0, 2113536, 5242880, 7356416, 7864320, 7880704, 8126464, 8142848, 8257536, 8273920, 8323072, 8339456, 8355840, 6275072, 8323200, 8339584, 8355968, 6275200, 5251072, 7364608, 4210560, 7356288, 4210561, 7356289, 4210562, 2129794, 7356290, 7372674, 4210563, 2129795, 7356291, 7372675, 4210566, 2129798, 8454022, 7356294, 7372678, 7405446, 4210567, 2129799, 8454023, 7356295, 7372679, 7405447, 4210574, 2129806, 8454030, 10616718, 7356302, 7372686, 7405454, 7470990, 4210575, 2129807, 8454031, 10616719, 7356303, 7372687, 7405455, 7470991, 5515280, 7628816, 13969940, 5597716, 7678612, 5597844, 7678613, 5597845, 13969942, 5597718, 7678614, 5597846, 7613334, 7629718, 7662486, 7678870, 5598102, 16116630, 7678615, 5597847, 7613335, 7629719, 7662487, 7678871, 5598103, 16116631, 5515288, 7628824, 7613342, 7629726, 7662494, 7678878, 5598110, 16116638, 7352222, 7368606, 7401374, 7466910, 7597982, 7614366, 7630750, 7663518, 16117662, 18345886, 4210590, 2129822, 8454046, 10616734, 19136414, 7356318, 7372702, 7405470, 7471006, 7602078, 7613343, 7629727, 7662495, 7678879, 5598111, 16116639]
def V1 : List ℕ := [7352223, 7368607, 7401375, 7466911, 7597983, 7614367, 7630751, 7663519, 16117663, 18345887, 4210591, 2129823, 8454047, 10616735, 19136415, 7356319, 7372703, 7405471, 7471007, 7602079, 5242912, 7356448, 7864352, 7880736, 8126496, 8142880, 8257568, 8273952, 8323104, 8339488, 8355872, 6275104, 8323232, 8339616, 8356000, 6275232, 21499936, 6836256, 7868448, 7884832, 5251104, 7364640, 21632040, 6968360, 8000552, 8016936, 4887850, 8033578, 6952362, 6968746, 4887978, 23778730, 8000938, 8017322, 8033706, 8050090, 4887851, 8033579, 6952363, 6968747, 4887979, 23778731, 8000939, 8017323, 8033707, 8050091, 21632044, 6968364, 8000556, 8016940, 6952366, 6968750, 4887982, 23778734, 8000942, 8017326, 8033710, 8050094, 6821806, 6838190, 6870958, 6936494, 6952878, 6969262, 23779246, 25941934, 7870382, 7886766, 7919534, 7985070, 8001454, 8017838, 8050606, 8116142, 6952367, 6968751, 4887983, 23778735, 8000943, 8017327, 8033711, 8050095, 6821807, 6838191, 6870959, 6936495, 6952879, 6969263, 23779247, 25941935, 7870383, 7886767, 7919535, 7985071, 8001455, 8017839, 8050607, 8116143, 7864368, 7880752]
def V2 : List ℕ := [8126512, 8142896, 8257584, 8273968, 8323120, 8339504, 8355888, 6275120, 8323248, 8339632, 8356016, 6275248, 21499952, 6836272, 7868464, 7884848, 8126520, 8142904, 8257592, 8273976, 8323128, 8339512, 8355896, 6275128, 8323256, 8339640, 8356024, 6275256, 8257596, 8273980, 8323132, 8339516, 8355900, 6275132, 8323260, 8339644, 8356028, 6275260, 8323134, 8339518, 8355902, 6275134, 8323262, 8339646, 8356030, 6275262, 8257982, 8274366, 8290750, 8307134, 8323518, 8339902, 8356286, 29344190, 8127422, 8143806, 8176574, 8192958, 8209342, 8242110, 8258494, 8274878, 8307646, 8324030, 8340414, 31441854, 7866302, 7882686, 7915454, 7980990, 7997374, 8013758, 8046526, 8112062, 8128446, 8144830, 8177598, 8243134, 8259518, 8275902, 8308670, 33540030, 7344062, 7360446, 7393214, 7458750, 7589822, 7606206, 7622590, 7655358, 16109502, 18337726, 7868350, 7884734, 7917502, 7983038, 8114110, 8130494, 8146878, 8179646, 8245182, 35639230, 6821822, 6838206, 6870974, 6936510, 6952894, 6969278, 23779262, 25941950, 7870398, 7886782, 7919550, 7985086, 8001470, 8017854, 8050622, 8116158, 4202430, 2121662]
def V3 : List ℕ := [8445886, 10608574, 19128254, 36167614, 6823870, 6840254, 6873022, 6938558, 25943998, 38789054, 7348158, 7364542, 7397310, 7462846, 7593918, 18341822, 7872446, 7888830, 7921598, 7987134, 8118206, 41934782, 7352254, 7368638, 7401406, 7466942, 7598014, 7614398, 7630782, 7663550, 16117694, 18345918, 4210622, 2129854, 8454078, 10616766, 19136446, 36175806, 7356350, 7372734, 7405502, 7471038, 7602110, 18350014, 8355903, 6275135, 8323263, 8339647, 8356031, 6275263, 8257983, 8274367, 8290751, 8307135, 8323519, 8339903, 8356287, 29344191, 8127423, 8143807, 8176575, 8192959, 8209343, 8242111, 8258495, 8274879, 8307647, 8324031, 8340415, 31441855, 7866303, 7882687, 7915455, 7980991, 7997375, 8013759, 8046527, 8112063, 8128447, 8144831, 8177599, 8243135, 8259519, 8275903, 8308671, 33540031, 7344063, 7360447, 7393215, 7458751, 7589823, 7606207, 7622591, 7655359, 16109503, 18337727, 7868351, 7884735, 7917503, 7983039, 8114111, 8130495, 8146879, 8179647, 8245183, 35639231, 6821823, 6838207, 6870975, 6936511, 6952895, 6969279, 23779263, 25941951, 7870399, 7886783, 7919551, 7985087, 8001471, 8017855]
def V4 : List ℕ := [8050623, 8116159, 4202431, 2121663, 8445887, 10608575, 19128255, 36167615, 6823871, 6840255, 6873023, 6938559, 25943999, 38789055, 7348159, 7364543, 7397311, 7462847, 7593919, 18341823, 7872447, 7888831, 7921599, 7987135, 8118207, 41934783, 7352255, 7368639, 7401407, 7466943, 7598015, 7614399, 7630783, 7663551, 16117695, 18345919, 4210623, 2129855, 8454079, 10616767, 19136447, 36175807, 7356351, 7372735, 7405503, 7471039, 7602111, 18350015, 64, 2113600, 5242944, 7356480, 7864384, 7880768, 8126528, 8142912, 8257600, 8273984, 8323136, 8339520, 8355904, 6275136, 8323264, 8339648, 8356032, 6275264, 5251136, 7364672, 5515344, 7628880, 13970004, 5597780, 7678676, 5597908, 7678677, 5597909, 13970006, 5597782, 7678678, 5597910, 7613398, 7629782, 7662550, 7678934, 5598166, 16116694, 7678679, 5597911, 7613399, 7629783, 7662551, 7678935, 5598167, 16116695, 5515352, 7628888, 7613406, 7629790, 7662558, 7678942, 5598174, 16116702, 7352286, 7368670, 7401438, 7466974, 7598046, 7614430, 7630814, 7663582, 16117726, 18345950, 7613407, 7629791, 7662559, 7678943, 5598175, 16116703, 7352287, 7368671]
def V5 : List ℕ := [7401439, 7466975, 7598047, 7614431, 7630815, 7663583, 16117727, 18345951, 5242976, 7356512, 7864416, 7880800, 8126560, 8142944, 8257632, 8274016, 8323168, 8339552, 8355936, 6275168, 8323296, 8339680, 8356064, 6275296, 5251168, 7364704, 7864432, 7880816, 8126576, 8142960, 8257648, 8274032, 8323184, 8339568, 8355952, 6275184, 8323312, 8339696, 8356080, 6275312, 8126584, 8142968, 8257656, 8274040, 8323192, 8339576, 8355960, 6275192, 8323320, 8339704, 8356088, 6275320, 8257660, 8274044, 8323196, 8339580, 8355964, 6275196, 8323324, 8339708, 8356092, 6275324, 8323198, 8339582, 8355966, 6275198, 8323326, 8339710, 8356094, 6275326, 8258046, 8274430, 8290814, 8307198, 8323582, 8339966, 8356350, 29344254, 8127486, 8143870, 8176638, 8193022, 8209406, 8242174, 8258558, 8274942, 8307710, 8324094, 8340478, 31441918, 7866366, 7882750, 7915518, 7981054, 7997438, 8013822, 8046590, 8112126, 8128510, 8144894, 8177662, 8243198, 8259582, 8275966, 8308734, 33540094, 7344126, 7360510, 7393278, 7458814, 7589886, 7606270, 7622654, 7655422, 16109566, 18337790, 7868414, 7884798, 7917566, 7983102]
def V6 : List ℕ := [8114174, 8130558, 8146942, 8179710, 8245246, 35639294, 4202494, 2121726, 8445950, 10608638, 19128318, 36167678, 6823934, 6840318, 6873086, 6938622, 25944062, 38789118, 7348222, 7364606, 7397374, 7462910, 7593982, 18341886, 7872510, 7888894, 7921662, 7987198, 8118270, 41934846, 7352318, 7368702, 7401470, 7467006, 7598078, 7614462, 7630846, 7663614, 16117758, 18345982, 4210686, 2129918, 8454142, 10616830, 19136510, 36175870, 38797310, 7356414, 7372798, 7405566, 7471102, 7602174, 18350078, 44040190, 8355967, 6275199, 8323327, 8339711, 8356095, 6275327, 8258047, 8274431, 8290815, 8307199, 8323583, 8339967, 8356351, 29344255, 8127487, 8143871, 8176639, 8193023, 8209407, 8242175, 8258559, 8274943, 8307711, 8324095, 8340479, 31441919, 7866367, 7882751, 7915519, 7981055, 7997439, 8013823, 8046591, 8112127, 8128511, 8144895, 8177663, 8243199, 8259583, 8275967, 8308735, 33540095, 7344127, 7360511, 7393279, 7458815, 7589887, 7606271, 7622655, 7655423, 16109567, 18337791, 7868415, 7884799, 7917567, 7983103, 8114175, 8130559, 8146943, 8179711, 8245247, 35639295, 4202495, 2121727, 8445951, 10608639]
def V7 : List ℕ := [19128319, 36167679, 6823935, 6840319, 6873087, 6938623, 25944063, 38789119, 7348223, 7364607, 7397375, 7462911, 7593983, 18341887, 7872511, 7888895, 7921663, 7987199, 8118271, 41934847, 7352319, 7368703, 7401471, 7467007, 7598079, 7614463, 7630847, 7663615, 16117759, 18345983, 4210687, 2129919, 8454143, 10616831, 19136511, 36175871, 38797311, 7356415, 7372799, 7405567, 7471103, 7602175, 18350079, 44040191]
def unp (x : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (x &&& 127, (x >>> 7) &&& 127, (x >>> 14) &&& 127, x >>> 21)

def T0 : List (ℕ × ℕ × ℕ × ℕ) := V0.map unp
def T1 : List (ℕ × ℕ × ℕ × ℕ) := V1.map unp
def T2 : List (ℕ × ℕ × ℕ × ℕ) := V2.map unp
def T3 : List (ℕ × ℕ × ℕ × ℕ) := V3.map unp
def T4 : List (ℕ × ℕ × ℕ × ℕ) := V4.map unp
def T5 : List (ℕ × ℕ × ℕ × ℕ) := V5.map unp
def T6 : List (ℕ × ℕ × ℕ × ℕ) := V6.map unp
def T7 : List (ℕ × ℕ × ℕ × ℕ) := V7.map unp

def VTC : List (ℕ × ℕ × ℕ × ℕ) := T0 ++ T1 ++ T2 ++ T3 ++ T4 ++ T5 ++ T6 ++ T7
def RR : List (List ℕ) := [[0, 1, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3], [2, 3], [], [3, 3, 3, 3, 3, 3, 3, 13], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14], [2, 6], [2, 3, 3, 3, 3, 7], [3, 3, 3, 3, 3, 3, 3, 3, 7, 8], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15], [3, 3, 3, 10], [2, 3, 3, 3, 3, 3, 3, 11], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 11, 12], [1, 2, 3, 3], [1, 2, 3, 3, 3, 4], [1, 2, 3, 3, 3, 3, 4, 5], [1, 2, 3, 3, 3, 3, 3, 4, 5, 9], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 7, 8, 16], [1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 5, 8, 9, 12, 17, 18, 19], [1, 2, 3, 3, 3, 3, 3, 4, 5, 8, 9, 17], [1, 2, 3, 3, 3, 3, 3, 4, 5, 8, 9, 17, 18, 20]]

set_option maxRecDepth 100000 in
theorem K1 : enumVT (2 ^ 7) (C2 7) (C3 7) = VTC.map (fun t => (t.1, t.2.1, t.2.2.1)) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem K3 : VTC.all (fun t => decide (t.2.2.2 < RR.length)) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem K2_V0 : T0.all (fun t => succCls (2 ^ 7) (C2 7) (C3 7) (C4 7) VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem K2_V1 : T1.all (fun t => succCls (2 ^ 7) (C2 7) (C3 7) (C4 7) VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem K2_V2 : T2.all (fun t => succCls (2 ^ 7) (C2 7) (C3 7) (C4 7) VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem K2_V3 : T3.all (fun t => succCls (2 ^ 7) (C2 7) (C3 7) (C4 7) VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem K2_V4 : T4.all (fun t => succCls (2 ^ 7) (C2 7) (C3 7) (C4 7) VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem K2_V5 : T5.all (fun t => succCls (2 ^ 7) (C2 7) (C3 7) (C4 7) VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem K2_V6 : T6.all (fun t => succCls (2 ^ 7) (C2 7) (C3 7) (C4 7) VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem K2_V7 : T7.all (fun t => succCls (2 ^ 7) (C2 7) (C3 7) (C4 7) VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = true := by decide +kernel

theorem K2 : VTC.all (fun t => succCls (2 ^ 7) (C2 7) (C3 7) (C4 7) VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = true := by
  rw [show VTC.all (fun t => succCls (2 ^ 7) (C2 7) (C3 7) (C4 7) VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = (T0 ++ T1 ++ T2 ++ T3 ++ T4 ++ T5 ++ T6 ++ T7).all (fun t => succCls (2 ^ 7) (C2 7) (C3 7) (C4 7) VTC
      t.1 t.2.1 t.2.2.1 == RR.getD t.2.2.2 []) from rfl]
  simp only [List.all_append, K2_V0, K2_V1, K2_V2, K2_V3, K2_V4, K2_V5, K2_V6, K2_V7, Bool.and_self]

def CL : List ℕ := VTC.map (fun t => t.2.2.2)

def s (m : ℕ) : ℕ := (CL.map (g RR m)).sum

theorem a_succ (m : ℕ) : OMA.S_oeis_a253507.a (m + 1) = s m := by
  show Set.ncard {x : Fin (m + 3) → Fin 7 → Fin 2 | goodG 7 (m + 3) x} = _
  rw [count_eq, tot_cert (2 ^ 7) (C2 7) (C3 7) (C4 7) VTC RR K1 K2 K3 m]
  rfl

/-! ## The class vectors -/
def L0 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def L1 : List ℕ := [14, 4, 2, 0, 8, 12, 2, 6, 10, 16, 4, 8, 16, 4, 6, 8, 10, 20, 24, 12, 14]
def L2 : List ℕ := [22, 2, 2, 0, 4, 6, 4, 8, 16, 8, 4, 10, 24, 6, 14, 26, 42, 26, 124, 72, 110]
def L3 : List ℕ := [28, 2, 2, 0, 6, 14, 6, 10, 24, 26, 4, 12, 34, 4, 8, 14, 22, 66, 284, 64, 298]
def L4 : List ℕ := [34, 2, 2, 0, 4, 8, 8, 12, 34, 14, 4, 14, 46, 4, 10, 24, 50, 56, 522, 140, 722]
def L5 : List ℕ := [40, 2, 2, 0, 4, 10, 10, 14, 46, 24, 4, 16, 60, 4, 8, 16, 30, 96, 828, 120, 1364]
def L6 : List ℕ := [46, 2, 2, 0, 4, 8, 12, 16, 60, 16, 4, 18, 76, 4, 8, 18, 42, 90, 1192, 184, 2376]
def L7 : List ℕ := [52, 2, 2, 0, 4, 8, 14, 18, 76, 18, 4, 20, 94, 4, 8, 16, 32, 118, 1634, 182, 3750]
def L8 : List ℕ := [58, 2, 2, 0, 4, 8, 16, 20, 94, 16, 4, 22, 114, 4, 8, 16, 34, 126, 2138, 228, 5612]
def L9 : List ℕ := [64, 2, 2, 0, 4, 8, 18, 22, 114, 16, 4, 24, 136, 4, 8, 16, 32, 148, 2732, 252, 8002]
def L10 : List ℕ := [70, 2, 2, 0, 4, 8, 20, 24, 136, 16, 4, 26, 160, 4, 8, 16, 32, 168, 3414, 294, 11028]
def L11 : List ℕ := [76, 2, 2, 0, 4, 8, 22, 26, 160, 16, 4, 28, 186, 4, 8, 16, 32, 192, 4204, 336, 14778]
def L12 : List ℕ := [82, 2, 2, 0, 4, 8, 24, 28, 186, 16, 4, 30, 214, 4, 8, 16, 32, 218, 5110, 384, 19366]
def L13 : List ℕ := [88, 2, 2, 0, 4, 8, 26, 30, 214, 16, 4, 32, 244, 4, 8, 16, 32, 246, 6144, 436, 24912]
def L14 : List ℕ := [94, 2, 2, 0, 4, 8, 28, 32, 244, 16, 4, 34, 276, 4, 8, 16, 32, 276, 7316, 492, 31548]
def L15 : List ℕ := [100, 2, 2, 0, 4, 8, 30, 34, 276, 16, 4, 36, 310, 4, 8, 16, 32, 308, 8636, 552, 39416]
def L16 : List ℕ := [106, 2, 2, 0, 4, 8, 32, 36, 310, 16, 4, 38, 346, 4, 8, 16, 32, 342, 10114, 616, 48668]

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

theorem gv15 : gvec RR 15 = L15 := by
  rw [show gvec RR 15 = step RR (gvec RR 14) from rfl, gv14]
  decide +kernel

theorem gv16 : gvec RR 16 = L16 := by
  rw [show gvec RR 16 = step RR (gvec RR 15) from rfl, gv15]
  decide +kernel

theorem s0 : s 0 = 884 := by
  rw [s, show g RR 0 = fun k => L0.getD k 0 from funext fun k => by rw [g, gv0]]
  decide +kernel

theorem s1 : s 1 = 1712 := by
  rw [s, show g RR 1 = fun k => L1.getD k 0 from funext fun k => by rw [g, gv1]]
  decide +kernel

theorem s2 : s 2 = 3052 := by
  rw [s, show g RR 2 = fun k => L2.getD k 0 from funext fun k => by rw [g, gv2]]
  decide +kernel

theorem s3 : s 3 = 5136 := by
  rw [s, show g RR 3 = fun k => L3.getD k 0 from funext fun k => by rw [g, gv3]]
  decide +kernel

theorem s4 : s 4 = 7948 := by
  rw [s, show g RR 4 = fun k => L4.getD k 0 from funext fun k => by rw [g, gv4]]
  decide +kernel

theorem s5 : s 5 = 11740 := by
  rw [s, show g RR 5 = fun k => L5.getD k 0 from funext fun k => by rw [g, gv5]]
  decide +kernel

theorem s6 : s 6 = 16592 := by
  rw [s, show g RR 6 = fun k => L6.getD k 0 from funext fun k => by rw [g, gv6]]
  decide +kernel

theorem s7 : s 7 = 22720 := by
  rw [s, show g RR 7 = fun k => L7.getD k 0 from funext fun k => by rw [g, gv7]]
  decide +kernel

theorem s8 : s 8 = 30300 := by
  rw [s, show g RR 8 = fun k => L8.getD k 0 from funext fun k => by rw [g, gv8]]
  decide +kernel

theorem s9 : s 9 = 39560 := by
  rw [s, show g RR 9 = fun k => L9.getD k 0 from funext fun k => by rw [g, gv9]]
  decide +kernel

theorem s10 : s 10 = 50740 := by
  rw [s, show g RR 10 = fun k => L10.getD k 0 from funext fun k => by rw [g, gv10]]
  decide +kernel

theorem s11 : s 11 = 64104 := by
  rw [s, show g RR 11 = fun k => L11.getD k 0 from funext fun k => by rw [g, gv11]]
  decide +kernel

theorem s12 : s 12 = 79936 := by
  rw [s, show g RR 12 = fun k => L12.getD k 0 from funext fun k => by rw [g, gv12]]
  decide +kernel

theorem s13 : s 13 = 98540 := by
  rw [s, show g RR 13 = fun k => L13.getD k 0 from funext fun k => by rw [g, gv13]]
  decide +kernel

theorem s14 : s 14 = 120240 := by
  rw [s, show g RR 14 = fun k => L14.getD k 0 from funext fun k => by rw [g, gv14]]
  decide +kernel

theorem s15 : s 15 = 145380 := by
  rw [s, show g RR 15 = fun k => L15.getD k 0 from funext fun k => by rw [g, gv15]]
  decide +kernel

theorem rows_lt (k e : ℕ) (he : e ∈ RR.getD k []) : e < RR.length := by
  have h : RR.all (fun r => r.all (fun e => decide (e < RR.length))) = true := by decide +kernel
  by_cases hk : k < RR.length
  · rw [List.getD_eq_getElem _ _ hk] at he
    have := List.all_eq_true.1 h _ (List.getElem_mem hk)
    simpa using List.all_eq_true.1 this e he
  · rw [List.getD_eq_default _ _ (by omega)] at he
    simp at he

theorem RR_len : RR.length = 21 := rfl

theorem vec_base : (List.range 21).all (fun k => 5 * L12.getD k 0 + 10 * L14.getD k 0 + L16.getD k 0 == L11.getD k 0 + 10 * L13.getD k 0 + 5 * L15.getD k 0) = true := by decide +kernel

theorem vec_id (m : ℕ) (hm : 11 ≤ m) : ∀ k, k < RR.length →
    5 * g RR (m + 1) k + 10 * g RR (m + 3) k + g RR (m + 5) k = g RR m k + 10 * g RR (m + 2) k + 5 * g RR (m + 4) k := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro k hk
    have h := List.all_eq_true.1 vec_base k (List.mem_range.2 (by rw [RR_len] at hk; exact hk))
    simp only [beq_iff_eq] at h
    simp only [g, Nat.reduceAdd, gv11, gv12, gv13, gv14, gv15, gv16]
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

theorem s_rec (m : ℕ) (hm : 11 ≤ m) :
    5 * s (m + 1) + 10 * s (m + 3) + s (m + 5) = s m + 10 * s (m + 2) + 5 * s (m + 4) := by
  simp only [s, ← List.sum_map_mul_left, ← List.sum_map_add]
  exact congrArg List.sum (List.map_congr_left (fun k hk => vec_id m hm k (CL_lt k hk)))

def F (m : ℕ) : ℚ := (-300 : ℚ) + (361 : ℚ) * ((m : ℚ) + 1) + (1135 / 6 : ℚ) * ((m : ℚ) + 1) ^ 2 + (9 : ℚ) * ((m : ℚ) + 1) ^ 3 + (5 / 6 : ℚ) * ((m : ℚ) + 1) ^ 4

def cf : ℕ → ℚ
  | 0 => -1 | 1 => 5 | 2 => -10 | 3 => 10 | 4 => -5 | 5 => 1 | _ => 0

theorem s_rec_q (m : ℕ) (hm : 11 ≤ m) : ∑ j ∈ Finset.range 6, cf j * (s (m + j) : ℚ) = 0 := by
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

theorem closed_s (m : ℕ) (hm : 8 ≤ m) : (s m : ℚ) = F m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hM : m < 16
    · interval_cases m
      · rw [s8]; norm_num [F]
      · rw [s9]; norm_num [F]
      · rw [s10]; norm_num [F]
      · rw [s11]; norm_num [F]
      · rw [s12]; norm_num [F]
      · rw [s13]; norm_num [F]
      · rw [s14]; norm_num [F]
      · rw [s15]; norm_num [F]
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

theorem closed (n : ℕ) (hn : 9 ≤ n) : (OMA.S_oeis_a253507.a n : ℚ) = (5 / 6 : ℚ) * (n : ℚ) ^ 4 + (9 : ℚ) * (n : ℚ) ^ 3 + (1135 / 6 : ℚ) * (n : ℚ) ^ 2 + (361 : ℚ) * (n : ℚ) + (-300 : ℚ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [a_succ, closed_s m (by omega), F]
  push_cast
  ring

theorem v1 : OMA.S_oeis_a253507.a 1 = 884 := by rw [a_succ, s0]
theorem v2 : OMA.S_oeis_a253507.a 2 = 1712 := by rw [a_succ, s1]
theorem v3 : OMA.S_oeis_a253507.a 3 = 3052 := by rw [a_succ, s2]
theorem v4 : OMA.S_oeis_a253507.a 4 = 5136 := by rw [a_succ, s3]
theorem v5 : OMA.S_oeis_a253507.a 5 = 7948 := by rw [a_succ, s4]
theorem v6 : OMA.S_oeis_a253507.a 6 = 11740 := by rw [a_succ, s5]
theorem v7 : OMA.S_oeis_a253507.a 7 = 16592 := by rw [a_succ, s6]
theorem v8 : OMA.S_oeis_a253507.a 8 = 22720 := by rw [a_succ, s7]
theorem v9 : OMA.S_oeis_a253507.a 9 = 30300 := by rw [a_succ, s8]
theorem v10 : OMA.S_oeis_a253507.a 10 = 39560 := by rw [a_succ, s9]
theorem v11 : OMA.S_oeis_a253507.a 11 = 50740 := by rw [a_succ, s10]
theorem v12 : OMA.S_oeis_a253507.a 12 = 64104 := by rw [a_succ, s11]
theorem v13 : OMA.S_oeis_a253507.a 13 = 79936 := by rw [a_succ, s12]
theorem v14 : OMA.S_oeis_a253507.a 14 = 98540 := by rw [a_succ, s13]
theorem v15 : OMA.S_oeis_a253507.a 15 = 120240 := by rw [a_succ, s14]
theorem v16 : OMA.S_oeis_a253507.a 16 = 145380 := by rw [a_succ, s15]

theorem part_rec : ∀ n : ℕ, 13 < n → (OMA.S_oeis_a253507.a n : ℤ) = 5 * (OMA.S_oeis_a253507.a (n - 1) : ℤ) - 10 * (OMA.S_oeis_a253507.a (n - 2) : ℤ) + 10 * (OMA.S_oeis_a253507.a (n - 3) : ℤ) - 5 * (OMA.S_oeis_a253507.a (n - 4) : ℤ) + (OMA.S_oeis_a253507.a (n - 5) : ℤ) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 14 := ⟨n - 14, by omega⟩
  rw [show m + 14 - 1 = m + 13 by omega]
  rw [show m + 14 - 2 = m + 12 by omega]
  rw [show m + 14 - 3 = m + 11 by omega]
  rw [show m + 14 - 4 = m + 10 by omega]
  rw [show m + 14 - 5 = m + 9 by omega]
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [closed (m + 14) (by omega)]
  rw [closed (m + 13) (by omega)]
  rw [closed (m + 12) (by omega)]
  rw [closed (m + 11) (by omega)]
  rw [closed (m + 10) (by omega)]
  rw [closed (m + 9) (by omega)]
  push_cast
  ring

open PowerSeries in
theorem part_gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (OMA.S_oeis_a253507.a n : ℤ)) * (1 - X) ^ 5 =
    4 * X * (221 - 677 * X + 833 * X ^ 2 - 461 * X ^ 3 + 22 * X ^ 4 + 129 * X ^ 5 - 110 * X ^ 6 + 77 * X ^ 7 - 44 * X ^ 8 + 23 * X ^ 9 - 10 * X ^ 10 + 3 * X ^ 11 - X ^ 12) := by
  have hQ : ((1 - X) ^ 5 : PowerSeries ℤ) = 1 - C 5 * X ^ 1 + C 10 * X ^ 2 - C 10 * X ^ 3 + C 5 * X ^ 4 - C 1 * X ^ 5 := by
    simp only [map_ofNat, map_one]
    ring
  have hP : (4 * X * (221 - 677 * X + 833 * X ^ 2 - 461 * X ^ 3 + 22 * X ^ 4 + 129 * X ^ 5 - 110 * X ^ 6 + 77 * X ^ 7 - 44 * X ^ 8 + 23 * X ^ 9 - 10 * X ^ 10 + 3 * X ^ 11 - X ^ 12) : PowerSeries ℤ) = C 884 * X ^ 1 - C 2708 * X ^ 2 + C 3332 * X ^ 3 - C 1844 * X ^ 4 + C 88 * X ^ 5 + C 516 * X ^ 6 - C 440 * X ^ 7 + C 308 * X ^ 8 - C 176 * X ^ 9 + C 92 * X ^ 10 - C 40 * X ^ 11 + C 12 * X ^ 12 - C 4 * X ^ 13 := by
    simp only [map_ofNat]
    ring
  rw [hQ, hP, mul_comm]
  ext n
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub,
    coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_X_pow]
  by_cases hn : n < 15
  · interval_cases n <;> norm_num [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 15 := ⟨n - 15, by omega⟩
    simp only [if_pos (show 1 ≤ m + 15 by omega), if_pos (show 2 ≤ m + 15 by omega), if_pos (show 3 ≤ m + 15 by omega), if_pos (show 4 ≤ m + 15 by omega), if_pos (show 5 ≤ m + 15 by omega), if_neg (show m + 15 - 1 ≠ 0 by omega), if_neg (show m + 15 - 2 ≠ 0 by omega), if_neg (show m + 15 - 3 ≠ 0 by omega), if_neg (show m + 15 - 4 ≠ 0 by omega), if_neg (show m + 15 - 5 ≠ 0 by omega), if_neg (show m + 15 ≠ 1 by omega), if_neg (show m + 15 ≠ 2 by omega), if_neg (show m + 15 ≠ 3 by omega), if_neg (show m + 15 ≠ 4 by omega), if_neg (show m + 15 ≠ 5 by omega), if_neg (show m + 15 ≠ 6 by omega), if_neg (show m + 15 ≠ 7 by omega), if_neg (show m + 15 ≠ 8 by omega), if_neg (show m + 15 ≠ 9 by omega), if_neg (show m + 15 ≠ 10 by omega), if_neg (show m + 15 ≠ 11 by omega), if_neg (show m + 15 ≠ 12 by omega), if_neg (show m + 15 ≠ 13 by omega), if_neg (show m + 15 ≠ 0 by omega)]
    rw [show m + 15 - 1 = m + 14 by omega]
    rw [show m + 15 - 2 = m + 13 by omega]
    rw [show m + 15 - 3 = m + 12 by omega]
    rw [show m + 15 - 4 = m + 11 by omega]
    rw [show m + 15 - 5 = m + 10 by omega]
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [closed (m + 15) (by omega)]
    rw [closed (m + 14) (by omega)]
    rw [closed (m + 13) (by omega)]
    rw [closed (m + 12) (by omega)]
    rw [closed (m + 11) (by omega)]
    rw [closed (m + 10) (by omega)]
    push_cast
    ring

theorem main_proof :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else OMA.S_oeis_a253507.a n) * (1 - PowerSeries.X) ^ 5 =
      4 * PowerSeries.X * (221 - 677 * PowerSeries.X + 833 * PowerSeries.X ^ 2 - 461 * PowerSeries.X ^ 3 + 22 * PowerSeries.X ^ 4 + 129 * PowerSeries.X ^ 5 - 110 * PowerSeries.X ^ 6 + 77 * PowerSeries.X ^ 7 - 44 * PowerSeries.X ^ 8 + 23 * PowerSeries.X ^ 9 - 10 * PowerSeries.X ^ 10 + 3 * PowerSeries.X ^ 11 - PowerSeries.X ^ 12) ∧
    (∀ n : ℕ, 13 < n → (OMA.S_oeis_a253507.a n : ℤ) = 5 * (OMA.S_oeis_a253507.a (n - 1) : ℤ) - 10 * (OMA.S_oeis_a253507.a (n - 2) : ℤ) + 10 * (OMA.S_oeis_a253507.a (n - 3) : ℤ) - 5 * (OMA.S_oeis_a253507.a (n - 4) : ℤ) + (OMA.S_oeis_a253507.a (n - 5) : ℤ)) ∧
    (∀ n : ℕ, 8 < n → (OMA.S_oeis_a253507.a n : ℚ) = (5 / 6 : ℚ) * (n : ℚ) ^ 4 + (9 : ℚ) * (n : ℚ) ^ 3 + (1135 / 6 : ℚ) * (n : ℚ) ^ 2 + (361 : ℚ) * (n : ℚ) + (-300 : ℚ)) :=
  ⟨part_gf, part_rec, fun n hn => closed n (by omega)⟩

end OMA.P_oeis_a253507

theorem OMA.solution : type_of% @OMA.S_oeis_a253507.main := OMA.P_oeis_a253507.main_proof
