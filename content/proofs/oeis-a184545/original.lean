import OMAStatements.S_oeis_a184545
import Mathlib

/-!
# Proof of the formulas of OEIS A184545

Reading the array row by row, it is a word of row codes (Fin 2^8, bit j = column j) in which every
window of 2, 3 and 4 consecutive rows satisfies a local condition (`C2`, `C3`, `C4`, all decidable on
codes). The continuation counts `G m a b c` (valid words of length m + 3 that begin with a, b, c)
satisfy a three-row transfer recursion. The certificate lists the 415 valid triples of rows with
a class each (22 classes, a lumping of the transfer recursion); the kernel checks that the triples are
exactly the valid ones and that the sorted classes of the valid successors of every triple are the
successor list of its class. Then a(m + 1) is a fixed linear combination of the class vectors, which
are annihilated by (E - 1)^9 from m = 2 on; with the first 11 values computed by the kernel this
gives the polynomial for n > 0, and the recurrence and the generating function follow.
-/

namespace OMA.P_oeis_a184545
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
/-- Decode a packed certificate entry `a + 2^8 b + 2^16 c + 2^24 k` into `(a, b, c, k)`. -/
def dec (n : ℕ) : ℕ × ℕ × ℕ × ℕ := (n &&& 255, (n >>> 8) &&& 255, (n >>> 16) &&& 255, n >>> 24)
def V0 : List (ℕ × ℕ × ℕ × ℕ) := [0, 25165824, 46137344, 65011712, 82837504, 100139008, 117178368, 134086656, 150929408, 155222016, 174096384, 191922176, 209223680, 226263040, 243171328, 260014080, 25198592, 281051136, 65044480, 82870272, 100171776, 117211136, 134119424, 150962176, 287358976, 305184768, 171491328, 322748416, 222216192, 339722240, 295747584, 313573376, 179879936, 331137024, 230604800, 348110848, 46186496, 65060864, 82886656, 100188160, 117227520, 134135808, 150978560, 65069056, 82894848, 100196352, 117235712, 134144000, 150986752, 82898944, 100200448, 117239808, 134148096, 150990848, 100202496, 117241856, 134150144, 150992896, 117242880, 134151168, 150993920, 134151680, 150994432, 150994688, 354435200, 355483776, 356008064, 356270208, 356401280, 356466816, 356532352, 358629504, 359678080, 360202368, 360464512, 360595584, 360661120, 362823808, 363872384, 364396672, 364658816, 364789888, 364855424, 364920960, 367018112, 368066688, 368590976, 368853120, 368984192, 369049728, 358637696, 359686272, 360210560, 360472704, 360603776, 360669312, 367026304, 368074880, 368599168, 368861312, 368992384, 369057920, 359690368, 360214656, 360476800, 360607872, 360673408, 368078976, 368603264, 368865408, 368996480, 369062016, 360216704, 360478848, 360609920, 360675456, 368605312, 368867456, 368998528, 369064064].map dec
def V1 : List (ℕ × ℕ × ℕ × ℕ) := [360479872, 360610944, 360676480, 368868480, 368999552, 369065088, 360611456, 360676992, 369000064, 369065600, 360677248, 369065856, 155222144, 174096512, 191922304, 209223808, 226263168, 243171456, 260014208, 25198720, 281051264, 65044608, 82870400, 100171904, 117211264, 134119552, 150962304, 287359104, 305184896, 171491456, 322748544, 222216320, 339722368, 358662272, 359710848, 360235136, 360497280, 360628352, 360693888, 295747712, 313573504, 179880064, 331137152, 230604928, 348110976, 46186624, 65060992, 82886784, 100188288, 117227648, 134135936, 150978688, 65069184, 82894976, 100196480, 117235840, 134144128, 150986880, 82899072, 100200576, 117239936, 134148224, 150990976, 100202624, 117241984, 134150272, 150993024, 117243008, 134151296, 150994048, 134151808, 150994560, 150994816, 354427072, 355475648, 355999936, 356262080, 356393152, 356458688, 362815680, 363864256, 364388544, 364650688, 364781760, 364847296, 367009984, 368058560, 368582848, 368844992, 368976064, 369041600, 355479744, 356004032, 356266176, 356397248, 356462784, 363868352, 364392640, 364654784, 364785856, 364851392, 368062656, 368586944, 368849088, 368980160, 369045696, 356006080, 356268224, 356399296, 356464832, 364394688, 364656832, 364787904, 364853440, 368588992, 368851136, 368982208, 369047744, 356269248, 356400320].map dec
def V2 : List (ℕ × ℕ × ℕ × ℕ) := [356465856, 364657856, 364788928, 364854464, 368852160, 368983232, 369048768, 356400832, 356466368, 364789440, 364854976, 368983744, 369049280, 356466624, 364855232, 369049536, 358654144, 359702720, 360227008, 360489152, 360620224, 360685760, 362848448, 363897024, 364421312, 364683456, 364814528, 364880064, 367042752, 368091328, 368615616, 368877760, 369008832, 369074368, 359706816, 360231104, 360493248, 360624320, 360689856, 363901120, 364425408, 364687552, 364818624, 364884160, 368095424, 368619712, 368881856, 369012928, 369078464, 360233152, 360495296, 360626368, 360691904, 364427456, 364689600, 364820672, 364886208, 368621760, 368883904, 369014976, 369080512, 360496320, 360627392, 360692928, 364690624, 364821696, 364887232, 368884928, 369016000, 369081536, 360627904, 360693440, 364822208, 364887744, 369016512, 369082048, 360693696, 364888000, 369082304, 287359168, 305184960, 171491520, 322748608, 222216384, 339722432, 295747776, 313573568, 179880128, 331137216, 230604992, 348111040, 46186688, 65061056, 82886848, 100188352, 117227712, 134136000, 150978752, 65069248, 82895040, 100196544, 117235904, 134144192, 150986944, 82899136, 100200640, 117240000, 134148288, 150991040, 100202688, 117242048, 134150336, 150993088, 117243072, 134151360, 150994112, 134151872, 150994624, 150994880, 65069280].map dec
def V3 : List (ℕ × ℕ × ℕ × ℕ) := [82895072, 100196576, 117235936, 134144224, 150986976, 82899168, 100200672, 117240032, 134148320, 150991072, 100202720, 117242080, 134150368, 150993120, 117243104, 134151392, 150994144, 134151904, 150994656, 150994912, 82899184, 100200688, 117240048, 134148336, 150991088, 100202736, 117242096, 134150384, 150993136, 117243120, 134151408, 150994160, 134151920, 150994672, 150994928, 100202744, 117242104, 134150392, 150993144, 117243128, 134151416, 150994168, 134151928, 150994680, 150994936, 117243132, 134151420, 150994172, 134151932, 150994684, 150994940, 134151934, 150994686, 150994942, 150994943].map dec
def VTC : List (ℕ × ℕ × ℕ × ℕ) := V0 ++ V1 ++ V2 ++ V3
def RR : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7, 8], [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [2, 3, 4, 5, 6, 7, 8, 10, 10, 13, 13, 17, 17, 18, 18, 19, 19, 20, 20], [3, 4, 5, 6, 7, 8], [4, 5, 6, 7, 8], [5, 6, 7, 8], [6, 7, 8], [7, 8], [8], [21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [21, 21, 21, 21, 21, 21, 21, 21], [21, 21, 21, 21, 21, 21], [21, 21, 21, 21], [21, 21], [2, 3, 4, 5, 6, 7, 8, 10, 10, 13, 13, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 21, 21, 21, 21], [21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [21, 21, 21, 21, 21, 21, 21, 21, 21], [21, 21, 21], []]

set_option maxRecDepth 100000 in
theorem K1 : enumVT (2 ^ 8) (C2 8) (C3 8) (P1 8) = VTC.map (fun t => (t.1, t.2.1, t.2.2.1)) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem K3 : VTC.all (fun t => decide (t.2.2.2 < RR.length)) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem K2_V0 : V0.all (fun t => succCls (2 ^ 8) (C2 8) (C3 8) C4 VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem K2_V1 : V1.all (fun t => succCls (2 ^ 8) (C2 8) (C3 8) C4 VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem K2_V2 : V2.all (fun t => succCls (2 ^ 8) (C2 8) (C3 8) C4 VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem K2_V3 : V3.all (fun t => succCls (2 ^ 8) (C2 8) (C3 8) C4 VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = true := by decide +kernel

theorem K2 : VTC.all (fun t => succCls (2 ^ 8) (C2 8) (C3 8) C4 VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = true := by
  rw [show VTC.all (fun t => succCls (2 ^ 8) (C2 8) (C3 8) C4 VTC t.1 t.2.1 t.2.2.1 ==
    RR.getD t.2.2.2 []) = (V0 ++ V1 ++ V2 ++ V3).all (fun t => succCls (2 ^ 8) (C2 8) (C3 8) C4 VTC
      t.1 t.2.1 t.2.2.1 == RR.getD t.2.2.2 []) from rfl]
  simp only [List.all_append, K2_V0, K2_V1, K2_V2, K2_V3, Bool.and_self]

def CL : List ℕ := VTC.map (fun t => t.2.2.2)

def s (m : ℕ) : ℕ := (CL.map (g RR m)).sum

theorem a_succ (m : ℕ) : OMA.S_oeis_a184545.a (m + 1) = s m := by
  show Set.ncard {x : Fin (m + 3) → Fin 8 → Fin 2 | GoodG 8 x} = _
  rw [count_eq 8 (m + 3) (by omega),
    tot_cert (2 ^ 8) (C2 8) (C3 8) C4 (P1 8) VTC RR (hP 8 (by norm_num)) K1 K2 K3 m]
  rfl

/-! ## The class vectors -/
def L0 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def L1 : List ℕ := [9, 15, 19, 6, 5, 4, 3, 2, 1, 26, 12, 10, 8, 6, 4, 2, 25, 18, 15, 9, 3, 0]
def L2 : List ℕ := [64, 129, 166, 21, 15, 10, 6, 3, 1, 0, 0, 0, 0, 0, 0, 0, 166, 0, 0, 0, 0, 0]
def L3 : List ℕ := [415, 351, 222, 56, 35, 20, 10, 4, 1, 0, 0, 0, 0, 0, 0, 0, 222, 0, 0, 0, 0, 0]
def L4 : List ℕ := [1114, 699, 348, 126, 70, 35, 15, 5, 1, 0, 0, 0, 0, 0, 0, 0, 348, 0, 0, 0, 0, 0]
def L5 : List ℕ := [2413, 1299, 600, 252, 126, 56, 21, 6, 1, 0, 0, 0, 0, 0, 0, 0, 600, 0, 0, 0, 0, 0]
def L6 : List ℕ := [4774, 2361, 1062, 462, 210, 84, 28, 7, 1, 0, 0, 0, 0, 0, 0, 0, 1062, 0, 0, 0, 0, 0]
def L7 : List ℕ := [8989, 4215, 1854, 792, 330, 120, 36, 8, 1, 0, 0, 0, 0, 0, 0, 0, 1854, 0, 0, 0, 0, 0]
def L8 : List ℕ := [16345, 7356, 3141, 1287, 495, 165, 45, 9, 1, 0, 0, 0, 0, 0, 0, 0, 3141, 0, 0, 0, 0, 0]
def L9 : List ℕ := [28844, 12499, 5143, 2002, 715, 220, 55, 10, 1, 0, 0, 0, 0, 0, 0, 0, 5143, 0, 0, 0, 0, 0]
def L10 : List ℕ := [49489, 20645, 8146, 3003, 1001, 286, 66, 11, 1, 0, 0, 0, 0, 0, 0, 0, 8146, 0, 0, 0, 0, 0]
def L11 : List ℕ := [82648, 33159, 12514, 4368, 1365, 364, 78, 12, 1, 0, 0, 0, 0, 0, 0, 0, 12514, 0, 0, 0, 0, 0]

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

theorem s0 : s 0 = 415 := by
  rw [s, show g RR 0 = fun k => L0.getD k 0 from funext fun k => by rw [g, gv0]]
  decide +kernel

theorem s1 : s 1 = 1114 := by
  rw [s, show g RR 1 = fun k => L1.getD k 0 from funext fun k => by rw [g, gv1]]
  decide +kernel

theorem s2 : s 2 = 2413 := by
  rw [s, show g RR 2 = fun k => L2.getD k 0 from funext fun k => by rw [g, gv2]]
  decide +kernel

theorem s3 : s 3 = 4774 := by
  rw [s, show g RR 3 = fun k => L3.getD k 0 from funext fun k => by rw [g, gv3]]
  decide +kernel

theorem s4 : s 4 = 8989 := by
  rw [s, show g RR 4 = fun k => L4.getD k 0 from funext fun k => by rw [g, gv4]]
  decide +kernel

theorem s5 : s 5 = 16345 := by
  rw [s, show g RR 5 = fun k => L5.getD k 0 from funext fun k => by rw [g, gv5]]
  decide +kernel

theorem s6 : s 6 = 28844 := by
  rw [s, show g RR 6 = fun k => L6.getD k 0 from funext fun k => by rw [g, gv6]]
  decide +kernel

theorem s7 : s 7 = 49489 := by
  rw [s, show g RR 7 = fun k => L7.getD k 0 from funext fun k => by rw [g, gv7]]
  decide +kernel

theorem s8 : s 8 = 82648 := by
  rw [s, show g RR 8 = fun k => L8.getD k 0 from funext fun k => by rw [g, gv8]]
  decide +kernel

theorem s9 : s 9 = 134509 := by
  rw [s, show g RR 9 = fun k => L9.getD k 0 from funext fun k => by rw [g, gv9]]
  decide +kernel

theorem s10 : s 10 = 213640 := by
  rw [s, show g RR 10 = fun k => L10.getD k 0 from funext fun k => by rw [g, gv10]]
  decide +kernel

theorem rows_lt (k e : ℕ) (he : e ∈ RR.getD k []) : e < RR.length := by
  have h : RR.all (fun r => r.all (fun e => decide (e < RR.length))) = true := by decide +kernel
  by_cases hk : k < RR.length
  · rw [List.getD_eq_getElem _ _ hk] at he
    have := List.all_eq_true.1 h _ (List.getElem_mem hk)
    simpa using List.all_eq_true.1 this e he
  · rw [List.getD_eq_default _ _ (by omega)] at he
    simp at he

theorem RR_len : RR.length = 22 := rfl

theorem vec_base : (List.range 22).all (fun k => 9 * L3.getD k 0 + 84 * L5.getD k 0 + 126 * L7.getD k 0 + 36 * L9.getD k 0 + L11.getD k 0 == L2.getD k 0 + 36 * L4.getD k 0 + 126 * L6.getD k 0 + 84 * L8.getD k 0 + 9 * L10.getD k 0) = true := by decide +kernel

theorem vec_id (m : ℕ) (hm : 2 ≤ m) : ∀ k, k < RR.length →
    9 * g RR (m + 1) k + 84 * g RR (m + 3) k + 126 * g RR (m + 5) k + 36 * g RR (m + 7) k + g RR (m + 9) k = g RR m k + 36 * g RR (m + 2) k + 126 * g RR (m + 4) k + 84 * g RR (m + 6) k + 9 * g RR (m + 8) k := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro k hk
    have h := List.all_eq_true.1 vec_base k (List.mem_range.2 (by rw [RR_len] at hk; exact hk))
    simp only [beq_iff_eq] at h
    simp only [g, Nat.reduceAdd, gv2, gv3, gv4, gv5, gv6, gv7, gv8, gv9, gv10, gv11]
    exact h
  | succ m hm ih =>
    intro k _
    rw [show m + 1 + 1 = (m + 1) + 1 by ring, show m + 1 + 2 = (m + 2) + 1 by ring, show m + 1 + 3 = (m + 3) + 1 by ring, show m + 1 + 4 = (m + 4) + 1 by ring, show m + 1 + 5 = (m + 5) + 1 by ring, show m + 1 + 6 = (m + 6) + 1 by ring, show m + 1 + 7 = (m + 7) + 1 by ring, show m + 1 + 8 = (m + 8) + 1 by ring, show m + 1 + 9 = (m + 9) + 1 by ring, g_succ, g_succ, g_succ, g_succ, g_succ, g_succ, g_succ, g_succ, g_succ, g_succ]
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
    9 * s (m + 1) + 84 * s (m + 3) + 126 * s (m + 5) + 36 * s (m + 7) + s (m + 9) = s m + 36 * s (m + 2) + 126 * s (m + 4) + 84 * s (m + 6) + 9 * s (m + 8) := by
  simp only [s, ← List.sum_map_mul_left, ← List.sum_map_add]
  exact congrArg List.sum (List.map_congr_left (fun k hk => vec_id m hm k (CL_lt k hk)))

def F (m : ℕ) : ℚ := (64 : ℚ) + (12673 / 56 : ℚ) * ((m : ℚ) + 1) + (121183 / 1120 : ℚ) * ((m : ℚ) + 1) ^ 2 + (19201 / 1440 : ℚ) * ((m : ℚ) + 1) ^ 3 + (15967 / 5760 : ℚ) * ((m : ℚ) + 1) ^ 4 + (13 / 36 : ℚ) * ((m : ℚ) + 1) ^ 5 + (83 / 2880 : ℚ) * ((m : ℚ) + 1) ^ 6 + (13 / 10080 : ℚ) * ((m : ℚ) + 1) ^ 7 + (1 / 40320 : ℚ) * ((m : ℚ) + 1) ^ 8

def cf : ℕ → ℚ
  | 0 => -1 | 1 => 9 | 2 => -36 | 3 => 84 | 4 => -126 | 5 => 126 | 6 => -84 | 7 => 36 | 8 => -9 | 9 => 1 | _ => 0

theorem s_rec_q (m : ℕ) (hm : 2 ≤ m) : ∑ j ∈ Finset.range 10, cf j * (s (m + j) : ℚ) = 0 := by
  have h := s_rec m hm
  have h' : ((9 * s (m + 1) + 84 * s (m + 3) + 126 * s (m + 5) + 36 * s (m + 7) + s (m + 9) : ℕ) : ℚ) = ((s m + 36 * s (m + 2) + 126 * s (m + 4) + 84 * s (m + 6) + 9 * s (m + 8) : ℕ) : ℚ) := by
    rw [h]
  push_cast at h'
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cf]
  simp only [Nat.add_zero] at h' ⊢
  linarith

theorem F_rec (m : ℕ) : ∑ j ∈ Finset.range 10, cf j * F (m + j) = 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cf, F]
  push_cast
  ring

theorem closed_s (m : ℕ) (hm : 0 ≤ m) : (s m : ℚ) = F m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hM : m < 11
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
    · obtain ⟨p, rfl⟩ : ∃ p, m = p + 9 := ⟨m - 9, by omega⟩
      have e1 := s_rec_q p (by omega)
      have e2 := F_rec p
      rw [Finset.sum_range_succ] at e1 e2
      have hc : cf 9 = 1 := rfl
      rw [hc, one_mul] at e1 e2
      have : ∑ j ∈ Finset.range 9, cf j * (s (p + j) : ℚ) = ∑ j ∈ Finset.range 9, cf j * F (p + j) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        rw [ih (p + j) (by omega) (by omega)]
      linarith

theorem closed (n : ℕ) (hn : 1 ≤ n) : (OMA.S_oeis_a184545.a n : ℚ) = (1 / 40320 : ℚ) * (n : ℚ) ^ 8 + (13 / 10080 : ℚ) * (n : ℚ) ^ 7 + (83 / 2880 : ℚ) * (n : ℚ) ^ 6 + (13 / 36 : ℚ) * (n : ℚ) ^ 5 + (15967 / 5760 : ℚ) * (n : ℚ) ^ 4 + (19201 / 1440 : ℚ) * (n : ℚ) ^ 3 + (121183 / 1120 : ℚ) * (n : ℚ) ^ 2 + (12673 / 56 : ℚ) * (n : ℚ) + (64 : ℚ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [a_succ, closed_s m (by omega), F]
  push_cast
  ring

theorem v1 : OMA.S_oeis_a184545.a 1 = 415 := by rw [a_succ, s0]
theorem v2 : OMA.S_oeis_a184545.a 2 = 1114 := by rw [a_succ, s1]
theorem v3 : OMA.S_oeis_a184545.a 3 = 2413 := by rw [a_succ, s2]
theorem v4 : OMA.S_oeis_a184545.a 4 = 4774 := by rw [a_succ, s3]
theorem v5 : OMA.S_oeis_a184545.a 5 = 8989 := by rw [a_succ, s4]
theorem v6 : OMA.S_oeis_a184545.a 6 = 16345 := by rw [a_succ, s5]
theorem v7 : OMA.S_oeis_a184545.a 7 = 28844 := by rw [a_succ, s6]
theorem v8 : OMA.S_oeis_a184545.a 8 = 49489 := by rw [a_succ, s7]
theorem v9 : OMA.S_oeis_a184545.a 9 = 82648 := by rw [a_succ, s8]
theorem v10 : OMA.S_oeis_a184545.a 10 = 134509 := by rw [a_succ, s9]
theorem v11 : OMA.S_oeis_a184545.a 11 = 213640 := by rw [a_succ, s10]

theorem part_rec : ∀ n : ℕ, 9 < n → (OMA.S_oeis_a184545.a n : ℤ) = 9 * (OMA.S_oeis_a184545.a (n - 1) : ℤ) - 36 * (OMA.S_oeis_a184545.a (n - 2) : ℤ) + 84 * (OMA.S_oeis_a184545.a (n - 3) : ℤ) - 126 * (OMA.S_oeis_a184545.a (n - 4) : ℤ) + 126 * (OMA.S_oeis_a184545.a (n - 5) : ℤ) - 84 * (OMA.S_oeis_a184545.a (n - 6) : ℤ) + 36 * (OMA.S_oeis_a184545.a (n - 7) : ℤ) - 9 * (OMA.S_oeis_a184545.a (n - 8) : ℤ) + (OMA.S_oeis_a184545.a (n - 9) : ℤ) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
  rw [show m + 10 - 1 = m + 9 by omega]
  rw [show m + 10 - 2 = m + 8 by omega]
  rw [show m + 10 - 3 = m + 7 by omega]
  rw [show m + 10 - 4 = m + 6 by omega]
  rw [show m + 10 - 5 = m + 5 by omega]
  rw [show m + 10 - 6 = m + 4 by omega]
  rw [show m + 10 - 7 = m + 3 by omega]
  rw [show m + 10 - 8 = m + 2 by omega]
  rw [show m + 10 - 9 = m + 1 by omega]
  apply Int.cast_injective (α := ℚ)
  push_cast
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
theorem part_gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (OMA.S_oeis_a184545.a n : ℤ)) * (1 - X) ^ 9 =
    X * (415 - 2621 * X + 7327 * X ^ 2 - 11699 * X ^ 3 + 11605 * X ^ 4 - 7310 * X ^ 5 + 2861 * X ^ 6 - 641 * X ^ 7 + 64 * X ^ 8) := by
  have hQ : ((1 - X) ^ 9 : PowerSeries ℤ) = 1 - C 9 * X ^ 1 + C 36 * X ^ 2 - C 84 * X ^ 3 + C 126 * X ^ 4 - C 126 * X ^ 5 + C 84 * X ^ 6 - C 36 * X ^ 7 + C 9 * X ^ 8 - C 1 * X ^ 9 := by
    simp only [map_ofNat, map_one]
    ring
  have hP : (X * (415 - 2621 * X + 7327 * X ^ 2 - 11699 * X ^ 3 + 11605 * X ^ 4 - 7310 * X ^ 5 + 2861 * X ^ 6 - 641 * X ^ 7 + 64 * X ^ 8) : PowerSeries ℤ) = C 415 * X ^ 1 - C 2621 * X ^ 2 + C 7327 * X ^ 3 - C 11699 * X ^ 4 + C 11605 * X ^ 5 - C 7310 * X ^ 6 + C 2861 * X ^ 7 - C 641 * X ^ 8 + C 64 * X ^ 9 := by
    simp only [map_ofNat]
    ring
  rw [hQ, hP, mul_comm]
  ext n
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub,
    coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_X_pow]
  by_cases hn : n < 11
  · interval_cases n <;> norm_num [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
    simp only [if_pos (show 1 ≤ m + 11 by omega), if_pos (show 2 ≤ m + 11 by omega), if_pos (show 3 ≤ m + 11 by omega), if_pos (show 4 ≤ m + 11 by omega), if_pos (show 5 ≤ m + 11 by omega), if_pos (show 6 ≤ m + 11 by omega), if_pos (show 7 ≤ m + 11 by omega), if_pos (show 8 ≤ m + 11 by omega), if_pos (show 9 ≤ m + 11 by omega), if_neg (show m + 11 - 1 ≠ 0 by omega), if_neg (show m + 11 - 2 ≠ 0 by omega), if_neg (show m + 11 - 3 ≠ 0 by omega), if_neg (show m + 11 - 4 ≠ 0 by omega), if_neg (show m + 11 - 5 ≠ 0 by omega), if_neg (show m + 11 - 6 ≠ 0 by omega), if_neg (show m + 11 - 7 ≠ 0 by omega), if_neg (show m + 11 - 8 ≠ 0 by omega), if_neg (show m + 11 - 9 ≠ 0 by omega), if_neg (show m + 11 ≠ 1 by omega), if_neg (show m + 11 ≠ 2 by omega), if_neg (show m + 11 ≠ 3 by omega), if_neg (show m + 11 ≠ 4 by omega), if_neg (show m + 11 ≠ 5 by omega), if_neg (show m + 11 ≠ 6 by omega), if_neg (show m + 11 ≠ 7 by omega), if_neg (show m + 11 ≠ 8 by omega), if_neg (show m + 11 ≠ 9 by omega), if_neg (show m + 11 ≠ 0 by omega)]
    rw [show m + 11 - 1 = m + 10 by omega]
    rw [show m + 11 - 2 = m + 9 by omega]
    rw [show m + 11 - 3 = m + 8 by omega]
    rw [show m + 11 - 4 = m + 7 by omega]
    rw [show m + 11 - 5 = m + 6 by omega]
    rw [show m + 11 - 6 = m + 5 by omega]
    rw [show m + 11 - 7 = m + 4 by omega]
    rw [show m + 11 - 8 = m + 3 by omega]
    rw [show m + 11 - 9 = m + 2 by omega]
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
    push_cast
    ring

theorem main_proof :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else OMA.S_oeis_a184545.a n) * (1 - PowerSeries.X) ^ 9 =
      PowerSeries.X * (415 - 2621 * PowerSeries.X + 7327 * PowerSeries.X ^ 2 - 11699 * PowerSeries.X ^ 3 + 11605 * PowerSeries.X ^ 4 - 7310 * PowerSeries.X ^ 5 + 2861 * PowerSeries.X ^ 6 - 641 * PowerSeries.X ^ 7 + 64 * PowerSeries.X ^ 8) ∧
    (∀ n : ℕ, 9 < n → (OMA.S_oeis_a184545.a n : ℤ) = 9 * (OMA.S_oeis_a184545.a (n - 1) : ℤ) - 36 * (OMA.S_oeis_a184545.a (n - 2) : ℤ) + 84 * (OMA.S_oeis_a184545.a (n - 3) : ℤ) - 126 * (OMA.S_oeis_a184545.a (n - 4) : ℤ) + 126 * (OMA.S_oeis_a184545.a (n - 5) : ℤ) - 84 * (OMA.S_oeis_a184545.a (n - 6) : ℤ) + 36 * (OMA.S_oeis_a184545.a (n - 7) : ℤ) - 9 * (OMA.S_oeis_a184545.a (n - 8) : ℤ) + (OMA.S_oeis_a184545.a (n - 9) : ℤ)) ∧
    (∀ n : ℕ, 0 < n → (OMA.S_oeis_a184545.a n : ℚ) = (1 / 40320 : ℚ) * (n : ℚ) ^ 8 + (13 / 10080 : ℚ) * (n : ℚ) ^ 7 + (83 / 2880 : ℚ) * (n : ℚ) ^ 6 + (13 / 36 : ℚ) * (n : ℚ) ^ 5 + (15967 / 5760 : ℚ) * (n : ℚ) ^ 4 + (19201 / 1440 : ℚ) * (n : ℚ) ^ 3 + (121183 / 1120 : ℚ) * (n : ℚ) ^ 2 + (12673 / 56 : ℚ) * (n : ℚ) + (64 : ℚ)) :=
  ⟨part_gf, part_rec, fun n hn => closed n (by omega)⟩

end OMA.P_oeis_a184545

theorem OMA.solution : type_of% @OMA.S_oeis_a184545.main := OMA.P_oeis_a184545.main_proof
