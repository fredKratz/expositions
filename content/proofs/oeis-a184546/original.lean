import OMAStatements.S_oeis_a184546
import Mathlib

/-!
# Proof of the formulas of OEIS A184546

Reading the array row by row, it is a word of row codes (Fin 2^9, bit j = column j) in which every
window of 2, 3 and 4 consecutive rows satisfies a local condition (`C2`, `C3`, `C4`, all decidable on
codes). The continuation counts `G m a b c` (valid words of length m + 3 that begin with a, b, c)
satisfy a three-row transfer recursion. The certificate lists the 539 valid triples of rows with
a class each (25 classes, a lumping of the transfer recursion); the kernel checks that the triples are
exactly the valid ones and that the sorted classes of the valid successors of every triple are the
successor list of its class. Then a(m + 1) is a fixed linear combination of the class vectors, which
are annihilated by (E - 1)^10 from m = 2 on; with the first 12 values computed by the kernel this
gives the polynomial for n > 0, and the recurrence and the generating function follow.
-/

namespace OMA.P_oeis_a184546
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

variable (P1 : ℕ → Bool) (VTC : List (ℕ × ℕ × ℕ × ℕ)) (RR : List (List ℕ))

/-- The valid triples of codes, in lexicographic order. -/
def enumVT : List (ℕ × ℕ × ℕ) :=
  ((List.range N).filter P1).flatMap fun a => ((List.range N).filter (fun b => A2 a b)).flatMap fun b =>
    ((List.range N).filter (fun c => A2 b c && A3 a b c)).map fun c => (a, b, c)

theorem mem_enumVT (hP : ∀ a b c, A3 a b c = true → P1 a = true) (a b c : ℕ) :
    (a, b, c) ∈ enumVT N A2 A3 P1 ↔
    a < N ∧ b < N ∧ c < N ∧ (A2 a b && A2 b c && A3 a b c) = true := by
  unfold enumVT
  simp only [List.mem_flatMap, List.mem_range, List.mem_filter, List.mem_map, Prod.mk.injEq,
    Bool.and_eq_true]
  constructor
  · rintro ⟨a', ⟨ha, _⟩, b', ⟨hb, h2⟩, c', ⟨hc, h2', h3⟩, rfl, rfl, rfl⟩
    exact ⟨ha, hb, hc, ⟨h2, h2'⟩, h3⟩
  · rintro ⟨ha, hb, hc, ⟨h2, h2'⟩, h3⟩
    exact ⟨a, ⟨ha, hP a b c h3⟩, b, ⟨hb, h2⟩, c, ⟨hc, h2', h3⟩, rfl, rfl, rfl⟩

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

theorem G_eq_g (hP : ∀ a b c, A3 a b c = true → P1 a = true)
    (hK1 : enumVT N A2 A3 P1 = VTC.map (fun t => (t.1, t.2.1, t.2.2.1)))
    (hK2 : VTC.all (fun t => succCls N A2 A3 A4 VTC t.1 t.2.1 t.2.2.1 == RR.getD t.2.2.2 []) = true)
    (hK3 : VTC.all (fun t => decide (t.2.2.2 < RR.length)) = true) (m : ℕ) :
    ∀ t ∈ VTC, G N A2 A3 A4 m t.1 t.2.1 t.2.2.1 = g RR m t.2.2.2 := by
  have hval : ∀ t ∈ VTC, t.1 < N ∧ t.2.1 < N ∧ t.2.2.1 < N ∧
      (A2 t.1 t.2.1 && A2 t.2.1 t.2.2.1 && A3 t.1 t.2.1 t.2.2.1) = true := by
    intro t ht
    have : (t.1, t.2.1, t.2.2.1) ∈ enumVT N A2 A3 P1 := by
      rw [hK1]; exact List.mem_map.2 ⟨t, ht, rfl⟩
    exact (mem_enumVT N A2 A3 P1 hP _ _ _).1 this
  have hcl : ∀ b c d : ℕ, (b, c, d) ∈ enumVT N A2 A3 P1 →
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
        · have hm : (b, c, (d : ℕ)) ∈ enumVT N A2 A3 P1 := by
            rw [mem_enumVT N A2 A3 P1 hP]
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

theorem tot_cert (hP : ∀ a b c, A3 a b c = true → P1 a = true)
    (hK1 : enumVT N A2 A3 P1 = VTC.map (fun t => (t.1, t.2.1, t.2.2.1)))
    (hK2 : VTC.all (fun t => succCls N A2 A3 A4 VTC t.1 t.2.1 t.2.2.1 == RR.getD t.2.2.2 []) = true)
    (hK3 : VTC.all (fun t => decide (t.2.2.2 < RR.length)) = true) (m : ℕ) :
    (∑ y : Fin (m + 3) → Fin N, if Valid N A2 A3 A4 y then 1 else 0) =
      ((VTC.map (fun t => t.2.2.2)).map (g RR m)).sum := by
  rw [tot_eq]
  have hG := G_eq_g N A2 A3 A4 P1 VTC RR hP hK1 hK2 hK3 m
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
      ((enumVT N A2 A3 P1).map (fun t => G N A2 A3 A4 m t.1 t.2.1 t.2.2)).sum := by
    unfold enumVT
    rw [sum_flatMap, sum_fin_list N (fun a => ∑ b : Fin N, ∑ c : Fin N, G N A2 A3 A4 m a b c),
      sum_filter_map]
    congr 1
    apply List.map_congr_left
    intro a _
    try dsimp only
    by_cases hPa : P1 a = true
    swap
    · rw [if_neg hPa]
      apply Finset.sum_eq_zero; intro b _
      apply Finset.sum_eq_zero; intro c _
      apply G_invalid
      have h3 : A3 a b c = false := by
        by_contra h; exact hPa (hP a b c (by simpa using h))
      simp [h3]
    rw [if_pos hPa]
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

theorem bt_lt (r j : ℕ) : bt r j < 2 := Nat.mod_lt _ (by norm_num)

/-- The word of row `r` in columns j, j+1, j+2, read as a binary number (lexicographic order). -/
def w3 (r j : ℕ) : ℕ := 4 * bt r j + 2 * bt r (j + 1) + bt r (j + 2)

/-- The word of column `j` in rows a, b, c, read as a binary number. -/
def cv (a b c j : ℕ) : ℕ := 4 * bt a j + 2 * bt b j + bt c j

def C2 (W : ℕ) (a b : ℕ) : Bool := (List.range (W - 2)).all fun j => Nat.ble (w3 a j) (w3 b j)

def C3 (W : ℕ) (a b c : ℕ) : Bool := (List.range (W - 2)).all fun j =>
  Nat.ble (w3 a j) (w3 b j) && Nat.ble (w3 b j) (w3 c j) && Nat.ble (cv a b c j) (cv a b c (j + 1)) &&
    Nat.ble (cv a b c (j + 1)) (cv a b c (j + 2))

def C4 (_a _b _c _d : ℕ) : Bool := true

/-- The top row of a 3 X 3 window: its columns are lexicographically nondecreasing, so the row is
nondecreasing. -/
def P1 (W : ℕ) (a : ℕ) : Bool := (List.range (W - 1)).all fun j => Nat.ble (bt a j) (bt a (j + 1))

theorem hP (W : ℕ) (hW : 3 ≤ W) : ∀ a b c, C3 W a b c = true → P1 W a = true := by
  intro a b c h
  unfold C3 at h
  unfold P1
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Nat.ble_eq] at h ⊢
  intro j hj
  by_cases hj' : j < W - 2
  · have h1 := (h j hj').1.2
    unfold cv at h1
    have := bt_lt b j; have := bt_lt c j; have := bt_lt b (j + 1); have := bt_lt c (j + 1)
    omega
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have h1 := (h j' (by omega)).2
    unfold cv at h1
    have := bt_lt b (j' + 1); have := bt_lt c (j' + 1); have := bt_lt b (j' + 2); have := bt_lt c (j' + 2)
    simp only [Nat.add_assoc, Nat.reduceAdd]
    omega

def LexLEG (x y : Fin 3 → Fin 2) : Prop :=
  x 0 < y 0 ∨ (x 0 = y 0 ∧ (x 1 < y 1 ∨ (x 1 = y 1 ∧ x 2 ≤ y 2)))

def GoodG (W : ℕ) {m : ℕ} (A : Fin m → Fin W → Fin 2) : Prop :=
  ∀ (i j : ℕ) (hi : i + 2 < m) (hj : j + 2 < W),
    let B : Fin 3 → Fin 3 → Fin 2 := fun r c =>
      A ⟨i + r, by have := r.isLt; omega⟩ ⟨j + c, by have := c.isLt; omega⟩
    LexLEG (B 0) (B 1) ∧ LexLEG (B 1) (B 2) ∧
      LexLEG (fun r => B r 0) (fun r => B r 1) ∧ LexLEG (fun r => B r 1) (fun r => B r 2)

theorem lex_iff (x y : Fin 3 → Fin 2) : LexLEG x y ↔
    4 * (x 0 : ℕ) + 2 * (x 1 : ℕ) + (x 2 : ℕ) ≤ 4 * (y 0 : ℕ) + 2 * (y 1 : ℕ) + (y 2 : ℕ) := by
  unfold LexLEG
  have := (x 0).isLt; have := (x 1).isLt; have := (x 2).isLt
  have := (y 0).isLt; have := (y 1).isLt; have := (y 2).isLt
  simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff]
  omega

def enc (W R : ℕ) (x : Fin R → Fin W → Fin 2) : Fin R → Fin (2 ^ W) := fun i => finFunctionFinEquiv (x i)

theorem cell (W R : ℕ) (x : Fin R → Fin W → Fin 2) (r c : ℕ) (hr : r < R) (hc : c < W) :
    ((x ⟨r, hr⟩ ⟨c, hc⟩ : Fin 2) : ℕ) = bt (gv (enc W R x) r) c := by
  unfold gv bt enc
  rw [dif_pos hr]
  have := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv (x ⟨r, hr⟩)) ⟨c, hc⟩
  rw [Equiv.symm_apply_apply] at this
  exact this

theorem good_iff (W R : ℕ) (hR : 3 ≤ R) (x : Fin R → Fin W → Fin 2) :
    GoodG W x ↔ Valid (2 ^ W) (C2 W) (C3 W) C4 (enc W R x) := by
  unfold GoodG Valid C2 C3
  simp only [lex_iff, cell, Fin.val_zero, Fin.val_one, Fin.val_two, add_zero, List.all_eq_true,
    List.mem_range, Bool.and_eq_true, Nat.ble_eq, w3, cv]
  constructor
  · intro h i hi
    refine ⟨fun h2 j hj => ?_, fun h3 j hj => ?_, fun _ => rfl⟩
    · by_cases hi3 : i + 2 < R
      · exact (h i j hi3 (by omega)).1
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        have := (h i' j (by omega) (by omega)).2.1
        simp only [Nat.add_assoc, Nat.reduceAdd] at this ⊢
        exact this
    · have := h i j (by omega) (by omega)
      exact ⟨⟨⟨this.1, this.2.1⟩, this.2.2.1⟩, this.2.2.2⟩
  · intro h i j hi hj
    have := ((h i (by omega)).2.1 (by omega)) j (by omega)
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

theorem count_eq (W R : ℕ) (hR : 3 ≤ R) : Set.ncard {x : Fin R → Fin W → Fin 2 | GoodG W x} =
    ∑ y : Fin R → Fin (2 ^ W), if Valid (2 ^ W) (C2 W) (C3 W) C4 y then 1 else 0 := by
  have hs : {x : Fin R → Fin W → Fin 2 | GoodG W x} =
      ↑(Finset.univ.filter (fun x : Fin R → Fin W → Fin 2 => GoodG W x)) := by
    ext x; simp
  rw [hs, Set.ncard_coe_finset, Finset.card_filter]
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) finFunctionFinEquiv) _ _ (fun x => ?_)
  have : (Equiv.arrowCongr (Equiv.refl (Fin R)) finFunctionFinEquiv) x = enc W R x := rfl
  rw [this]
  simp only [good_iff W R hR]

/-! ## The certificate -/
def V0 : List (ℕ × ℕ × ℕ × ℕ) := [(0, 0, 0, 0), (0, 0, 256, 1), (0, 0, 384, 2), (0, 0, 448, 3), (0, 0, 480, 4), (0, 0, 496, 5), (0, 0, 504, 6), (0, 0, 508, 7), (0, 0, 510, 8), (0, 0, 511, 9), (0, 256, 128, 10), (0, 256, 192, 11), (0, 256, 224, 12), (0, 256, 240, 13), (0, 256, 248, 14), (0, 256, 252, 15), (0, 256, 254, 16), (0, 256, 255, 17), (0, 256, 256, 1), (0, 256, 384, 18), (0, 256, 448, 3), (0, 256, 480, 4), (0, 256, 496, 5), (0, 256, 504, 6), (0, 256, 508, 7), (0, 256, 510, 8), (0, 256, 511, 9), (0, 384, 64, 19), (0, 384, 96, 20), (0, 384, 112, 21), (0, 384, 120, 12), (0, 384, 124, 22), (0, 384, 126, 15), (0, 384, 127, 23), (0, 384, 320, 19), (0, 384, 352, 20), (0, 384, 368, 21), (0, 384, 376, 12), (0, 384, 380, 22), (0, 384, 382, 15), (0, 384, 383, 23), (0, 384, 384, 2), (0, 384, 448, 3), (0, 384, 480, 4), (0, 384, 496, 5), (0, 384, 504, 6), (0, 384, 508, 7), (0, 384, 510, 8), (0, 384, 511, 9), (0, 448, 448, 3), (0, 448, 480, 4), (0, 448, 496, 5), (0, 448, 504, 6), (0, 448, 508, 7), (0, 448, 510, 8), (0, 448, 511, 9), (0, 480, 480, 4), (0, 480, 496, 5), (0, 480, 504, 6), (0, 480, 508, 7), (0, 480, 510, 8), (0, 480, 511, 9), (0, 496, 496, 5), (0, 496, 504, 6), (0, 496, 508, 7), (0, 496, 510, 8), (0, 496, 511, 9), (0, 504, 504, 6), (0, 504, 508, 7), (0, 504, 510, 8), (0, 504, 511, 9), (0, 508, 508, 7), (0, 508, 510, 8), (0, 508, 511, 9), (0, 510, 510, 8), (0, 510, 511, 9), (0, 511, 511, 9), (256, 128, 64, 24), (256, 128, 96, 24), (256, 128, 112, 24), (256, 128, 120, 24), (256, 128, 124, 24), (256, 128, 126, 24), (256, 128, 127, 24), (256, 128, 128, 24), (256, 128, 192, 24), (256, 128, 224, 24), (256, 128, 240, 24), (256, 128, 248, 24), (256, 128, 252, 24), (256, 128, 254, 24), (256, 128, 255, 24), (256, 128, 320, 24), (256, 128, 352, 24), (256, 128, 368, 24), (256, 128, 376, 24), (256, 128, 380, 24), (256, 128, 382, 24), (256, 128, 383, 24), (256, 128, 384, 24), (256, 128, 448, 24), (256, 128, 480, 24), (256, 128, 496, 24), (256, 128, 504, 24), (256, 128, 508, 24), (256, 128, 510, 24), (256, 128, 511, 24), (256, 192, 192, 24), (256, 192, 224, 24), (256, 192, 240, 24), (256, 192, 248, 24), (256, 192, 252, 24), (256, 192, 254, 24), (256, 192, 255, 24), (256, 192, 448, 24), (256, 192, 480, 24), (256, 192, 496, 24), (256, 192, 504, 24), (256, 192, 508, 24), (256, 192, 510, 24)]
def V1 : List (ℕ × ℕ × ℕ × ℕ) := [(256, 192, 511, 24), (256, 224, 224, 24), (256, 224, 240, 24), (256, 224, 248, 24), (256, 224, 252, 24), (256, 224, 254, 24), (256, 224, 255, 24), (256, 224, 480, 24), (256, 224, 496, 24), (256, 224, 504, 24), (256, 224, 508, 24), (256, 224, 510, 24), (256, 224, 511, 24), (256, 240, 240, 24), (256, 240, 248, 24), (256, 240, 252, 24), (256, 240, 254, 24), (256, 240, 255, 24), (256, 240, 496, 24), (256, 240, 504, 24), (256, 240, 508, 24), (256, 240, 510, 24), (256, 240, 511, 24), (256, 248, 248, 24), (256, 248, 252, 24), (256, 248, 254, 24), (256, 248, 255, 24), (256, 248, 504, 24), (256, 248, 508, 24), (256, 248, 510, 24), (256, 248, 511, 24), (256, 252, 252, 24), (256, 252, 254, 24), (256, 252, 255, 24), (256, 252, 508, 24), (256, 252, 510, 24), (256, 252, 511, 24), (256, 254, 254, 24), (256, 254, 255, 24), (256, 254, 510, 24), (256, 254, 511, 24), (256, 255, 255, 24), (256, 255, 511, 24), (256, 256, 128, 10), (256, 256, 192, 11), (256, 256, 224, 12), (256, 256, 240, 13), (256, 256, 248, 14), (256, 256, 252, 15), (256, 256, 254, 16), (256, 256, 255, 17), (256, 256, 256, 1), (256, 256, 384, 18), (256, 256, 448, 3), (256, 256, 480, 4), (256, 256, 496, 5), (256, 256, 504, 6), (256, 256, 508, 7), (256, 256, 510, 8), (256, 256, 511, 9), (256, 384, 64, 19), (256, 384, 96, 20), (256, 384, 112, 21), (256, 384, 120, 12), (256, 384, 124, 22), (256, 384, 126, 15), (256, 384, 127, 23), (256, 384, 192, 24), (256, 384, 224, 24), (256, 384, 240, 24), (256, 384, 248, 24), (256, 384, 252, 24), (256, 384, 254, 24), (256, 384, 255, 24), (256, 384, 320, 19), (256, 384, 352, 20), (256, 384, 368, 21), (256, 384, 376, 12), (256, 384, 380, 22), (256, 384, 382, 15), (256, 384, 383, 23), (256, 384, 384, 2), (256, 384, 448, 3), (256, 384, 480, 4), (256, 384, 496, 5), (256, 384, 504, 6), (256, 384, 508, 7), (256, 384, 510, 8), (256, 384, 511, 9), (256, 448, 448, 3), (256, 448, 480, 4), (256, 448, 496, 5), (256, 448, 504, 6), (256, 448, 508, 7), (256, 448, 510, 8), (256, 448, 511, 9), (256, 480, 480, 4), (256, 480, 496, 5), (256, 480, 504, 6), (256, 480, 508, 7), (256, 480, 510, 8), (256, 480, 511, 9), (256, 496, 496, 5), (256, 496, 504, 6), (256, 496, 508, 7), (256, 496, 510, 8), (256, 496, 511, 9), (256, 504, 504, 6), (256, 504, 508, 7), (256, 504, 510, 8), (256, 504, 511, 9), (256, 508, 508, 7), (256, 508, 510, 8), (256, 508, 511, 9), (256, 510, 510, 8), (256, 510, 511, 9), (256, 511, 511, 9), (384, 64, 64, 24), (384, 64, 96, 24), (384, 64, 112, 24)]
def V2 : List (ℕ × ℕ × ℕ × ℕ) := [(384, 64, 120, 24), (384, 64, 124, 24), (384, 64, 126, 24), (384, 64, 127, 24), (384, 64, 320, 24), (384, 64, 352, 24), (384, 64, 368, 24), (384, 64, 376, 24), (384, 64, 380, 24), (384, 64, 382, 24), (384, 64, 383, 24), (384, 64, 448, 24), (384, 64, 480, 24), (384, 64, 496, 24), (384, 64, 504, 24), (384, 64, 508, 24), (384, 64, 510, 24), (384, 64, 511, 24), (384, 96, 96, 24), (384, 96, 112, 24), (384, 96, 120, 24), (384, 96, 124, 24), (384, 96, 126, 24), (384, 96, 127, 24), (384, 96, 352, 24), (384, 96, 368, 24), (384, 96, 376, 24), (384, 96, 380, 24), (384, 96, 382, 24), (384, 96, 383, 24), (384, 96, 480, 24), (384, 96, 496, 24), (384, 96, 504, 24), (384, 96, 508, 24), (384, 96, 510, 24), (384, 96, 511, 24), (384, 112, 112, 24), (384, 112, 120, 24), (384, 112, 124, 24), (384, 112, 126, 24), (384, 112, 127, 24), (384, 112, 368, 24), (384, 112, 376, 24), (384, 112, 380, 24), (384, 112, 382, 24), (384, 112, 383, 24), (384, 112, 496, 24), (384, 112, 504, 24), (384, 112, 508, 24), (384, 112, 510, 24), (384, 112, 511, 24), (384, 120, 120, 24), (384, 120, 124, 24), (384, 120, 126, 24), (384, 120, 127, 24), (384, 120, 376, 24), (384, 120, 380, 24), (384, 120, 382, 24), (384, 120, 383, 24), (384, 120, 504, 24), (384, 120, 508, 24), (384, 120, 510, 24), (384, 120, 511, 24), (384, 124, 124, 24), (384, 124, 126, 24), (384, 124, 127, 24), (384, 124, 380, 24), (384, 124, 382, 24), (384, 124, 383, 24), (384, 124, 508, 24), (384, 124, 510, 24), (384, 124, 511, 24), (384, 126, 126, 24), (384, 126, 127, 24), (384, 126, 382, 24), (384, 126, 383, 24), (384, 126, 510, 24), (384, 126, 511, 24), (384, 127, 127, 24), (384, 127, 383, 24), (384, 127, 511, 24), (384, 320, 192, 24), (384, 320, 224, 24), (384, 320, 240, 24), (384, 320, 248, 24), (384, 320, 252, 24), (384, 320, 254, 24), (384, 320, 255, 24), (384, 320, 320, 24), (384, 320, 352, 24), (384, 320, 368, 24), (384, 320, 376, 24), (384, 320, 380, 24), (384, 320, 382, 24), (384, 320, 383, 24), (384, 320, 448, 24), (384, 320, 480, 24), (384, 320, 496, 24), (384, 320, 504, 24), (384, 320, 508, 24), (384, 320, 510, 24), (384, 320, 511, 24), (384, 352, 224, 24), (384, 352, 240, 24), (384, 352, 248, 24), (384, 352, 252, 24), (384, 352, 254, 24), (384, 352, 255, 24), (384, 352, 352, 24), (384, 352, 368, 24), (384, 352, 376, 24), (384, 352, 380, 24), (384, 352, 382, 24), (384, 352, 383, 24), (384, 352, 480, 24), (384, 352, 496, 24), (384, 352, 504, 24), (384, 352, 508, 24), (384, 352, 510, 24), (384, 352, 511, 24)]
def V3 : List (ℕ × ℕ × ℕ × ℕ) := [(384, 368, 240, 24), (384, 368, 248, 24), (384, 368, 252, 24), (384, 368, 254, 24), (384, 368, 255, 24), (384, 368, 368, 24), (384, 368, 376, 24), (384, 368, 380, 24), (384, 368, 382, 24), (384, 368, 383, 24), (384, 368, 496, 24), (384, 368, 504, 24), (384, 368, 508, 24), (384, 368, 510, 24), (384, 368, 511, 24), (384, 376, 248, 24), (384, 376, 252, 24), (384, 376, 254, 24), (384, 376, 255, 24), (384, 376, 376, 24), (384, 376, 380, 24), (384, 376, 382, 24), (384, 376, 383, 24), (384, 376, 504, 24), (384, 376, 508, 24), (384, 376, 510, 24), (384, 376, 511, 24), (384, 380, 252, 24), (384, 380, 254, 24), (384, 380, 255, 24), (384, 380, 380, 24), (384, 380, 382, 24), (384, 380, 383, 24), (384, 380, 508, 24), (384, 380, 510, 24), (384, 380, 511, 24), (384, 382, 254, 24), (384, 382, 255, 24), (384, 382, 382, 24), (384, 382, 383, 24), (384, 382, 510, 24), (384, 382, 511, 24), (384, 383, 255, 24), (384, 383, 383, 24), (384, 383, 511, 24), (384, 384, 64, 19), (384, 384, 96, 20), (384, 384, 112, 21), (384, 384, 120, 12), (384, 384, 124, 22), (384, 384, 126, 15), (384, 384, 127, 23), (384, 384, 320, 19), (384, 384, 352, 20), (384, 384, 368, 21), (384, 384, 376, 12), (384, 384, 380, 22), (384, 384, 382, 15), (384, 384, 383, 23), (384, 384, 384, 2), (384, 384, 448, 3), (384, 384, 480, 4), (384, 384, 496, 5), (384, 384, 504, 6), (384, 384, 508, 7), (384, 384, 510, 8), (384, 384, 511, 9), (384, 448, 448, 3), (384, 448, 480, 4), (384, 448, 496, 5), (384, 448, 504, 6), (384, 448, 508, 7), (384, 448, 510, 8), (384, 448, 511, 9), (384, 480, 480, 4), (384, 480, 496, 5), (384, 480, 504, 6), (384, 480, 508, 7), (384, 480, 510, 8), (384, 480, 511, 9), (384, 496, 496, 5), (384, 496, 504, 6), (384, 496, 508, 7), (384, 496, 510, 8), (384, 496, 511, 9), (384, 504, 504, 6), (384, 504, 508, 7), (384, 504, 510, 8), (384, 504, 511, 9), (384, 508, 508, 7), (384, 508, 510, 8), (384, 508, 511, 9), (384, 510, 510, 8), (384, 510, 511, 9), (384, 511, 511, 9), (448, 448, 448, 3), (448, 448, 480, 4), (448, 448, 496, 5), (448, 448, 504, 6), (448, 448, 508, 7), (448, 448, 510, 8), (448, 448, 511, 9), (448, 480, 480, 4), (448, 480, 496, 5), (448, 480, 504, 6), (448, 480, 508, 7), (448, 480, 510, 8), (448, 480, 511, 9), (448, 496, 496, 5), (448, 496, 504, 6), (448, 496, 508, 7), (448, 496, 510, 8), (448, 496, 511, 9), (448, 504, 504, 6), (448, 504, 508, 7), (448, 504, 510, 8), (448, 504, 511, 9), (448, 508, 508, 7), (448, 508, 510, 8), (448, 508, 511, 9)]
def V4 : List (ℕ × ℕ × ℕ × ℕ) := [(448, 510, 510, 8), (448, 510, 511, 9), (448, 511, 511, 9), (480, 480, 480, 4), (480, 480, 496, 5), (480, 480, 504, 6), (480, 480, 508, 7), (480, 480, 510, 8), (480, 480, 511, 9), (480, 496, 496, 5), (480, 496, 504, 6), (480, 496, 508, 7), (480, 496, 510, 8), (480, 496, 511, 9), (480, 504, 504, 6), (480, 504, 508, 7), (480, 504, 510, 8), (480, 504, 511, 9), (480, 508, 508, 7), (480, 508, 510, 8), (480, 508, 511, 9), (480, 510, 510, 8), (480, 510, 511, 9), (480, 511, 511, 9), (496, 496, 496, 5), (496, 496, 504, 6), (496, 496, 508, 7), (496, 496, 510, 8), (496, 496, 511, 9), (496, 504, 504, 6), (496, 504, 508, 7), (496, 504, 510, 8), (496, 504, 511, 9), (496, 508, 508, 7), (496, 508, 510, 8), (496, 508, 511, 9), (496, 510, 510, 8), (496, 510, 511, 9), (496, 511, 511, 9), (504, 504, 504, 6), (504, 504, 508, 7), (504, 504, 510, 8), (504, 504, 511, 9), (504, 508, 508, 7), (504, 508, 510, 8), (504, 508, 511, 9), (504, 510, 510, 8), (504, 510, 511, 9), (504, 511, 511, 9), (508, 508, 508, 7), (508, 508, 510, 8), (508, 508, 511, 9), (508, 510, 510, 8), (508, 510, 511, 9), (508, 511, 511, 9), (510, 510, 510, 8), (510, 510, 511, 9), (510, 511, 511, 9), (511, 511, 511, 9)]
def VTC : List (ℕ × ℕ × ℕ × ℕ) := V0 ++ V1 ++ V2 ++ V3 ++ V4
def RR : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [2, 3, 4, 5, 6, 7, 8, 9, 12, 12, 15, 15, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23], [3, 4, 5, 6, 7, 8, 9], [4, 5, 6, 7, 8, 9], [5, 6, 7, 8, 9], [6, 7, 8, 9], [7, 8, 9], [8, 9], [9], [24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24], [24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24], [24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24], [24, 24, 24, 24, 24, 24, 24, 24, 24, 24], [24, 24, 24, 24, 24, 24, 24, 24], [24, 24, 24, 24, 24, 24], [24, 24, 24, 24], [24, 24], [2, 3, 4, 5, 6, 7, 8, 9, 12, 12, 15, 15, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 24, 24, 24, 24, 24], [24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24], [24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24], [24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24], [24, 24, 24, 24, 24, 24, 24, 24, 24], [24, 24, 24], []]

set_option maxRecDepth 100000 in
theorem K1 : enumVT (2 ^ 9) (C2 9) (C3 9) (P1 9) = VTC.map (fun t => (t.1, t.2.1, t.2.2.1)) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem K3 : VTC.all (fun t => decide (t.2.2.2 < RR.length)) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem K2_V0 : V0.all (fun t => succCls (2 ^ 9) (C2 9) (C3 9) C4 VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem K2_V1 : V1.all (fun t => succCls (2 ^ 9) (C2 9) (C3 9) C4 VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem K2_V2 : V2.all (fun t => succCls (2 ^ 9) (C2 9) (C3 9) C4 VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem K2_V3 : V3.all (fun t => succCls (2 ^ 9) (C2 9) (C3 9) C4 VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem K2_V4 : V4.all (fun t => succCls (2 ^ 9) (C2 9) (C3 9) C4 VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = true := by decide +kernel

theorem K2 : VTC.all (fun t => succCls (2 ^ 9) (C2 9) (C3 9) C4 VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = true := by
  rw [show VTC.all (fun t => succCls (2 ^ 9) (C2 9) (C3 9) C4 VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = (V0 ++ V1 ++ V2 ++ V3 ++ V4).all (fun t => succCls (2 ^ 9) (C2 9) (C3 9) C4 VTC
      t.1 t.2.1 t.2.2.1 == RR.getD t.2.2.2 []) from rfl]
  simp only [List.all_append, K2_V0, K2_V1, K2_V2, K2_V3, K2_V4, Bool.and_self]

def CL : List ℕ := VTC.map (fun t => t.2.2.2)

def s (m : ℕ) : ℕ := (CL.map (g RR m)).sum

theorem a_succ (m : ℕ) : OMA.S_oeis_a184546.a (m + 1) = s m := by
  show Set.ncard {x : Fin (m + 3) → Fin 9 → Fin 2 | GoodG 9 x} = _
  rw [count_eq 9 (m + 3) (by omega),
    tot_cert (2 ^ 9) (C2 9) (C3 9) C4 (P1 9) VTC RR (hP 9 (by norm_num)) K1 K2 K3 m]
  rfl

/-! ## The class vectors -/
def L0 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def L1 : List ℕ := [10, 17, 22, 7, 6, 5, 4, 3, 2, 1, 30, 14, 12, 10, 8, 6, 4, 2, 29, 21, 18, 15, 9, 3, 0]
def L2 : List ℕ := [77, 160, 218, 28, 21, 15, 10, 6, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 218, 0, 0, 0, 0, 0, 0]
def L3 : List ℕ := [539, 462, 302, 84, 56, 35, 20, 10, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 302, 0, 0, 0, 0, 0, 0]
def L4 : List ℕ := [1513, 974, 512, 210, 126, 70, 35, 15, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0, 512, 0, 0, 0, 0, 0, 0]
def L5 : List ℕ := [3461, 1948, 974, 462, 252, 126, 56, 21, 6, 1, 0, 0, 0, 0, 0, 0, 0, 0, 974, 0, 0, 0, 0, 0, 0]
def L6 : List ℕ := [7307, 3846, 1898, 924, 462, 210, 84, 28, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1898, 0, 0, 0, 0, 0, 0]
def L7 : List ℕ := [14767, 7460, 3614, 1716, 792, 330, 120, 36, 8, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3614, 0, 0, 0, 0, 0, 0]
def L8 : List ℕ := [28844, 14077, 6617, 3003, 1287, 495, 165, 45, 9, 1, 0, 0, 0, 0, 0, 0, 0, 0, 6617, 0, 0, 0, 0, 0, 0]
def L9 : List ℕ := [54543, 25699, 11622, 5005, 2002, 715, 220, 55, 10, 1, 0, 0, 0, 0, 0, 0, 0, 0, 11622, 0, 0, 0, 0, 0, 0]
def L10 : List ℕ := [99872, 45329, 19630, 8008, 3003, 1001, 286, 66, 11, 1, 0, 0, 0, 0, 0, 0, 0, 0, 19630, 0, 0, 0, 0, 0, 0]
def L11 : List ℕ := [177207, 77335, 32006, 12376, 4368, 1365, 364, 78, 12, 1, 0, 0, 0, 0, 0, 0, 0, 0, 32006, 0, 0, 0, 0, 0, 0]
def L12 : List ℕ := [305112, 127905, 50570, 18564, 6188, 1820, 455, 91, 13, 1, 0, 0, 0, 0, 0, 0, 0, 0, 50570, 0, 0, 0, 0, 0, 0]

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

theorem s0 : s 0 = 539 := by
  rw [s, show g RR 0 = fun k => L0.getD k 0 from funext fun k => by rw [g, gv0]]
  decide +kernel

theorem s1 : s 1 = 1513 := by
  rw [s, show g RR 1 = fun k => L1.getD k 0 from funext fun k => by rw [g, gv1]]
  decide +kernel

theorem s2 : s 2 = 3461 := by
  rw [s, show g RR 2 = fun k => L2.getD k 0 from funext fun k => by rw [g, gv2]]
  decide +kernel

theorem s3 : s 3 = 7307 := by
  rw [s, show g RR 3 = fun k => L3.getD k 0 from funext fun k => by rw [g, gv3]]
  decide +kernel

theorem s4 : s 4 = 14767 := by
  rw [s, show g RR 4 = fun k => L4.getD k 0 from funext fun k => by rw [g, gv4]]
  decide +kernel

theorem s5 : s 5 = 28844 := by
  rw [s, show g RR 5 = fun k => L5.getD k 0 from funext fun k => by rw [g, gv5]]
  decide +kernel

theorem s6 : s 6 = 54543 := by
  rw [s, show g RR 6 = fun k => L6.getD k 0 from funext fun k => by rw [g, gv6]]
  decide +kernel

theorem s7 : s 7 = 99872 := by
  rw [s, show g RR 7 = fun k => L7.getD k 0 from funext fun k => by rw [g, gv7]]
  decide +kernel

theorem s8 : s 8 = 177207 := by
  rw [s, show g RR 8 = fun k => L8.getD k 0 from funext fun k => by rw [g, gv8]]
  decide +kernel

theorem s9 : s 9 = 305112 := by
  rw [s, show g RR 9 = fun k => L9.getD k 0 from funext fun k => by rw [g, gv9]]
  decide +kernel

theorem s10 : s 10 = 510719 := by
  rw [s, show g RR 10 = fun k => L10.getD k 0 from funext fun k => by rw [g, gv10]]
  decide +kernel

theorem s11 : s 11 = 832788 := by
  rw [s, show g RR 11 = fun k => L11.getD k 0 from funext fun k => by rw [g, gv11]]
  decide +kernel

theorem rows_lt (k e : ℕ) (he : e ∈ RR.getD k []) : e < RR.length := by
  have h : RR.all (fun r => r.all (fun e => decide (e < RR.length))) = true := by decide +kernel
  by_cases hk : k < RR.length
  · rw [List.getD_eq_getElem _ _ hk] at he
    have := List.all_eq_true.1 h _ (List.getElem_mem hk)
    simpa using List.all_eq_true.1 this e he
  · rw [List.getD_eq_default _ _ (by omega)] at he
    simp at he

theorem RR_len : RR.length = 25 := rfl

theorem vec_base : (List.range 25).all (fun k => L2.getD k 0 + 45 * L4.getD k 0 + 210 * L6.getD k 0 + 210 * L8.getD k 0 + 45 * L10.getD k 0 + L12.getD k 0 == 10 * L3.getD k 0 + 120 * L5.getD k 0 + 252 * L7.getD k 0 + 120 * L9.getD k 0 + 10 * L11.getD k 0) = true := by decide +kernel

theorem vec_id (m : ℕ) (hm : 2 ≤ m) : ∀ k, k < RR.length →
    g RR m k + 45 * g RR (m + 2) k + 210 * g RR (m + 4) k + 210 * g RR (m + 6) k + 45 * g RR (m + 8) k + g RR (m + 10) k = 10 * g RR (m + 1) k + 120 * g RR (m + 3) k + 252 * g RR (m + 5) k + 120 * g RR (m + 7) k + 10 * g RR (m + 9) k := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro k hk
    have h := List.all_eq_true.1 vec_base k (List.mem_range.2 (by rw [RR_len] at hk; exact hk))
    simp only [beq_iff_eq] at h
    simp only [g, Nat.reduceAdd, gv2, gv3, gv4, gv5, gv6, gv7, gv8, gv9, gv10, gv11, gv12]
    exact h
  | succ m hm ih =>
    intro k _
    rw [show m + 1 + 1 = (m + 1) + 1 by ring, show m + 1 + 2 = (m + 2) + 1 by ring, show m + 1 + 3 = (m + 3) + 1 by ring, show m + 1 + 4 = (m + 4) + 1 by ring, show m + 1 + 5 = (m + 5) + 1 by ring, show m + 1 + 6 = (m + 6) + 1 by ring, show m + 1 + 7 = (m + 7) + 1 by ring, show m + 1 + 8 = (m + 8) + 1 by ring, show m + 1 + 9 = (m + 9) + 1 by ring, show m + 1 + 10 = (m + 10) + 1 by ring, g_succ, g_succ, g_succ, g_succ, g_succ, g_succ, g_succ, g_succ, g_succ, g_succ, g_succ]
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

theorem s_rec (m : ℕ) (hm : 2 ≤ m) :
    s m + 45 * s (m + 2) + 210 * s (m + 4) + 210 * s (m + 6) + 45 * s (m + 8) + s (m + 10) = 10 * s (m + 1) + 120 * s (m + 3) + 252 * s (m + 5) + 120 * s (m + 7) + 10 * s (m + 9) := by
  simp only [s, ← List.sum_map_mul_left, ← List.sum_map_add]
  exact congrArg List.sum (List.map_congr_left (fun k hk => vec_id m hm k (CL_lt k hk)))

def F (m : ℕ) : ℚ := (77 : ℚ) + (145955 / 504 : ℚ) * ((m : ℚ) + 1) + (210319 / 1440 : ℚ) * ((m : ℚ) + 1) ^ 2 + (468401 / 22680 : ℚ) * ((m : ℚ) + 1) ^ 3 + (28049 / 5760 : ℚ) * ((m : ℚ) + 1) ^ 4 + (12949 / 17280 : ℚ) * ((m : ℚ) + 1) ^ 5 + (217 / 2880 : ℚ) * ((m : ℚ) + 1) ^ 6 + (289 / 60480 : ℚ) * ((m : ℚ) + 1) ^ 7 + (1 / 5760 : ℚ) * ((m : ℚ) + 1) ^ 8 + (1 / 362880 : ℚ) * ((m : ℚ) + 1) ^ 9

def cf : ℕ → ℚ
  | 0 => 1 | 1 => -10 | 2 => 45 | 3 => -120 | 4 => 210 | 5 => -252 | 6 => 210 | 7 => -120 | 8 => 45 | 9 => -10 | 10 => 1 | _ => 0

theorem s_rec_q (m : ℕ) (hm : 2 ≤ m) : ∑ j ∈ Finset.range 11, cf j * (s (m + j) : ℚ) = 0 := by
  have h := s_rec m hm
  have h' : ((s m + 45 * s (m + 2) + 210 * s (m + 4) + 210 * s (m + 6) + 45 * s (m + 8) + s (m + 10) : ℕ) : ℚ) = ((10 * s (m + 1) + 120 * s (m + 3) + 252 * s (m + 5) + 120 * s (m + 7) + 10 * s (m + 9) : ℕ) : ℚ) := by
    rw [h]
  push_cast at h'
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cf]
  simp only [Nat.add_zero] at h' ⊢
  linarith

theorem F_rec (m : ℕ) : ∑ j ∈ Finset.range 11, cf j * F (m + j) = 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cf, F]
  push_cast
  ring

theorem closed_s (m : ℕ) (hm : 0 ≤ m) : (s m : ℚ) = F m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hM : m < 12
    · interval_cases m
      · rw [s0]; norm_num [F]
      · rw [s1]; norm_num [F]
      · rw [s2]; norm_num [F]
      · rw [s3]; norm_num [F]
      · rw [s4]; norm_num [F]
      · rw [s5]; norm_num [F]
      · rw [s6]; norm_num [F]
      · rw [s7]; norm_num [F]
      · rw [s8]; norm_num [F]
      · rw [s9]; norm_num [F]
      · rw [s10]; norm_num [F]
      · rw [s11]; norm_num [F]
    · obtain ⟨p, rfl⟩ : ∃ p, m = p + 10 := ⟨m - 10, by omega⟩
      have e1 := s_rec_q p (by omega)
      have e2 := F_rec p
      rw [Finset.sum_range_succ] at e1 e2
      have hc : cf 10 = 1 := rfl
      rw [hc, one_mul] at e1 e2
      have : ∑ j ∈ Finset.range 10, cf j * (s (p + j) : ℚ) = ∑ j ∈ Finset.range 10, cf j * F (p + j) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        rw [ih (p + j) (by omega) (by omega)]
      linarith

theorem closed (n : ℕ) (hn : 1 ≤ n) : (OMA.S_oeis_a184546.a n : ℚ) = (1 / 362880 : ℚ) * (n : ℚ) ^ 9 + (1 / 5760 : ℚ) * (n : ℚ) ^ 8 + (289 / 60480 : ℚ) * (n : ℚ) ^ 7 + (217 / 2880 : ℚ) * (n : ℚ) ^ 6 + (12949 / 17280 : ℚ) * (n : ℚ) ^ 5 + (28049 / 5760 : ℚ) * (n : ℚ) ^ 4 + (468401 / 22680 : ℚ) * (n : ℚ) ^ 3 + (210319 / 1440 : ℚ) * (n : ℚ) ^ 2 + (145955 / 504 : ℚ) * (n : ℚ) + (77 : ℚ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [a_succ, closed_s m (by omega), F]
  push_cast
  ring

theorem v1 : OMA.S_oeis_a184546.a 1 = 539 := by rw [a_succ, s0]
theorem v2 : OMA.S_oeis_a184546.a 2 = 1513 := by rw [a_succ, s1]
theorem v3 : OMA.S_oeis_a184546.a 3 = 3461 := by rw [a_succ, s2]
theorem v4 : OMA.S_oeis_a184546.a 4 = 7307 := by rw [a_succ, s3]
theorem v5 : OMA.S_oeis_a184546.a 5 = 14767 := by rw [a_succ, s4]
theorem v6 : OMA.S_oeis_a184546.a 6 = 28844 := by rw [a_succ, s5]
theorem v7 : OMA.S_oeis_a184546.a 7 = 54543 := by rw [a_succ, s6]
theorem v8 : OMA.S_oeis_a184546.a 8 = 99872 := by rw [a_succ, s7]
theorem v9 : OMA.S_oeis_a184546.a 9 = 177207 := by rw [a_succ, s8]
theorem v10 : OMA.S_oeis_a184546.a 10 = 305112 := by rw [a_succ, s9]
theorem v11 : OMA.S_oeis_a184546.a 11 = 510719 := by rw [a_succ, s10]
theorem v12 : OMA.S_oeis_a184546.a 12 = 832788 := by rw [a_succ, s11]

theorem part_rec : ∀ n : ℕ, 10 < n → (OMA.S_oeis_a184546.a n : ℤ) = 10 * (OMA.S_oeis_a184546.a (n - 1) : ℤ) - 45 * (OMA.S_oeis_a184546.a (n - 2) : ℤ) + 120 * (OMA.S_oeis_a184546.a (n - 3) : ℤ) - 210 * (OMA.S_oeis_a184546.a (n - 4) : ℤ) + 252 * (OMA.S_oeis_a184546.a (n - 5) : ℤ) - 210 * (OMA.S_oeis_a184546.a (n - 6) : ℤ) + 120 * (OMA.S_oeis_a184546.a (n - 7) : ℤ) - 45 * (OMA.S_oeis_a184546.a (n - 8) : ℤ) + 10 * (OMA.S_oeis_a184546.a (n - 9) : ℤ) - (OMA.S_oeis_a184546.a (n - 10) : ℤ) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
  rw [show m + 11 - 1 = m + 10 by omega]
  rw [show m + 11 - 2 = m + 9 by omega]
  rw [show m + 11 - 3 = m + 8 by omega]
  rw [show m + 11 - 4 = m + 7 by omega]
  rw [show m + 11 - 5 = m + 6 by omega]
  rw [show m + 11 - 6 = m + 5 by omega]
  rw [show m + 11 - 7 = m + 4 by omega]
  rw [show m + 11 - 8 = m + 3 by omega]
  rw [show m + 11 - 9 = m + 2 by omega]
  rw [show m + 11 - 10 = m + 1 by omega]
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [closed (m + 11) (by omega)]
  rw [closed (m + 10) (by omega)]
  rw [closed (m + 9) (by omega)]
  rw [closed (m + 8) (by omega)]
  rw [closed (m + 7) (by omega)]
  rw [closed (m + 6) (by omega)]
  rw [closed (m + 5) (by omega)]
  rw [closed (m + 4) (by omega)]
  rw [closed (m + 3) (by omega)]
  rw [closed (m + 2) (by omega)]
  rw [closed (m + 1) (by omega)]
  push_cast
  ring

open PowerSeries in
theorem part_gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (OMA.S_oeis_a184546.a n : ℤ)) * (1 - X) ^ 10 =
    X * (539 - 3877 * X + 12586 * X ^ 2 - 23898 * X ^ 3 + 29072 * X ^ 4 - 23429 * X ^ 5 + 12502 * X ^ 6 - 4270 * X ^ 7 + 853 * X ^ 8 - 77 * X ^ 9) := by
  have hQ : ((1 - X) ^ 10 : PowerSeries ℤ) = 1 - C 10 * X ^ 1 + C 45 * X ^ 2 - C 120 * X ^ 3 + C 210 * X ^ 4 - C 252 * X ^ 5 + C 210 * X ^ 6 - C 120 * X ^ 7 + C 45 * X ^ 8 - C 10 * X ^ 9 + C 1 * X ^ 10 := by
    simp only [map_ofNat, map_one]
    ring
  have hP : (X * (539 - 3877 * X + 12586 * X ^ 2 - 23898 * X ^ 3 + 29072 * X ^ 4 - 23429 * X ^ 5 + 12502 * X ^ 6 - 4270 * X ^ 7 + 853 * X ^ 8 - 77 * X ^ 9) : PowerSeries ℤ) = C 539 * X ^ 1 - C 3877 * X ^ 2 + C 12586 * X ^ 3 - C 23898 * X ^ 4 + C 29072 * X ^ 5 - C 23429 * X ^ 6 + C 12502 * X ^ 7 - C 4270 * X ^ 8 + C 853 * X ^ 9 - C 77 * X ^ 10 := by
    simp only [map_ofNat]
    ring
  rw [hQ, hP, mul_comm]
  ext n
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub,
    coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_X_pow]
  by_cases hn : n < 12
  · interval_cases n <;> norm_num [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
    simp only [if_pos (show 1 ≤ m + 12 by omega), if_pos (show 2 ≤ m + 12 by omega), if_pos (show 3 ≤ m + 12 by omega), if_pos (show 4 ≤ m + 12 by omega), if_pos (show 5 ≤ m + 12 by omega), if_pos (show 6 ≤ m + 12 by omega), if_pos (show 7 ≤ m + 12 by omega), if_pos (show 8 ≤ m + 12 by omega), if_pos (show 9 ≤ m + 12 by omega), if_pos (show 10 ≤ m + 12 by omega), if_neg (show m + 12 - 1 ≠ 0 by omega), if_neg (show m + 12 - 2 ≠ 0 by omega), if_neg (show m + 12 - 3 ≠ 0 by omega), if_neg (show m + 12 - 4 ≠ 0 by omega), if_neg (show m + 12 - 5 ≠ 0 by omega), if_neg (show m + 12 - 6 ≠ 0 by omega), if_neg (show m + 12 - 7 ≠ 0 by omega), if_neg (show m + 12 - 8 ≠ 0 by omega), if_neg (show m + 12 - 9 ≠ 0 by omega), if_neg (show m + 12 - 10 ≠ 0 by omega), if_neg (show m + 12 ≠ 1 by omega), if_neg (show m + 12 ≠ 2 by omega), if_neg (show m + 12 ≠ 3 by omega), if_neg (show m + 12 ≠ 4 by omega), if_neg (show m + 12 ≠ 5 by omega), if_neg (show m + 12 ≠ 6 by omega), if_neg (show m + 12 ≠ 7 by omega), if_neg (show m + 12 ≠ 8 by omega), if_neg (show m + 12 ≠ 9 by omega), if_neg (show m + 12 ≠ 10 by omega), if_neg (show m + 12 ≠ 0 by omega)]
    rw [show m + 12 - 1 = m + 11 by omega]
    rw [show m + 12 - 2 = m + 10 by omega]
    rw [show m + 12 - 3 = m + 9 by omega]
    rw [show m + 12 - 4 = m + 8 by omega]
    rw [show m + 12 - 5 = m + 7 by omega]
    rw [show m + 12 - 6 = m + 6 by omega]
    rw [show m + 12 - 7 = m + 5 by omega]
    rw [show m + 12 - 8 = m + 4 by omega]
    rw [show m + 12 - 9 = m + 3 by omega]
    rw [show m + 12 - 10 = m + 2 by omega]
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [closed (m + 12) (by omega)]
    rw [closed (m + 11) (by omega)]
    rw [closed (m + 10) (by omega)]
    rw [closed (m + 9) (by omega)]
    rw [closed (m + 8) (by omega)]
    rw [closed (m + 7) (by omega)]
    rw [closed (m + 6) (by omega)]
    rw [closed (m + 5) (by omega)]
    rw [closed (m + 4) (by omega)]
    rw [closed (m + 3) (by omega)]
    rw [closed (m + 2) (by omega)]
    push_cast
    ring

theorem main_proof :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else OMA.S_oeis_a184546.a n) * (1 - PowerSeries.X) ^ 10 =
      PowerSeries.X * (539 - 3877 * PowerSeries.X + 12586 * PowerSeries.X ^ 2 - 23898 * PowerSeries.X ^ 3 + 29072 * PowerSeries.X ^ 4 - 23429 * PowerSeries.X ^ 5 + 12502 * PowerSeries.X ^ 6 - 4270 * PowerSeries.X ^ 7 + 853 * PowerSeries.X ^ 8 - 77 * PowerSeries.X ^ 9) ∧
    (∀ n : ℕ, 10 < n → (OMA.S_oeis_a184546.a n : ℤ) = 10 * (OMA.S_oeis_a184546.a (n - 1) : ℤ) - 45 * (OMA.S_oeis_a184546.a (n - 2) : ℤ) + 120 * (OMA.S_oeis_a184546.a (n - 3) : ℤ) - 210 * (OMA.S_oeis_a184546.a (n - 4) : ℤ) + 252 * (OMA.S_oeis_a184546.a (n - 5) : ℤ) - 210 * (OMA.S_oeis_a184546.a (n - 6) : ℤ) + 120 * (OMA.S_oeis_a184546.a (n - 7) : ℤ) - 45 * (OMA.S_oeis_a184546.a (n - 8) : ℤ) + 10 * (OMA.S_oeis_a184546.a (n - 9) : ℤ) - (OMA.S_oeis_a184546.a (n - 10) : ℤ)) ∧
    (∀ n : ℕ, 0 < n → (OMA.S_oeis_a184546.a n : ℚ) = (1 / 362880 : ℚ) * (n : ℚ) ^ 9 + (1 / 5760 : ℚ) * (n : ℚ) ^ 8 + (289 / 60480 : ℚ) * (n : ℚ) ^ 7 + (217 / 2880 : ℚ) * (n : ℚ) ^ 6 + (12949 / 17280 : ℚ) * (n : ℚ) ^ 5 + (28049 / 5760 : ℚ) * (n : ℚ) ^ 4 + (468401 / 22680 : ℚ) * (n : ℚ) ^ 3 + (210319 / 1440 : ℚ) * (n : ℚ) ^ 2 + (145955 / 504 : ℚ) * (n : ℚ) + (77 : ℚ)) :=
  ⟨part_gf, part_rec, fun n hn => closed n (by omega)⟩

end OMA.P_oeis_a184546

theorem OMA.solution : type_of% @OMA.S_oeis_a184546.main := OMA.P_oeis_a184546.main_proof
