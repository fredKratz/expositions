/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @romechenko (upstream commit 43b38862a68e55846628ea0429c410c15c60f681).
Proof from @aliuyar1234 (PR #183034, commit ae91c49fde74fde7fca73108d8f2ce2a0713146c).
Source: https://github.com/aliuyar1234/open-math-agents/blob/ae91c49fde74fde7fca73108d8f2ce2a0713146c/proofs/arxiv-2503.11734.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_arxiv_2503_11734
-- Problem: On the records and zeros of a deterministic random walk (Bruin-Fokkink Conjecture 7)
-- Upstream: statements/arxiv-2503.11734.lean (declaration OMA.S_arxiv_2503_11734.main)

-- ==================== Interface ====================
section
open scoped BigOperators

abbrev List.Nonempty {α : Type*} (xs : List α) : Prop := xs ≠ []

namespace OMA.P_arxiv_2503_11734

noncomputable def walk (ξ : ℝ) (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc 1 n, if Even (⌊2 * (j : ℝ) * ξ⌋ : ℤ) then 1 else -1

def isRecord (ξ : ℝ) (n : ℕ) : Prop :=
  ∀ m < n, walk ξ m ≠ walk ξ n

def represents (ξ : ℝ) (digits : List ℕ) (n : ℕ) : Prop :=
  let frac := GenContFract.of ξ
  digits.getLast? ≠ some 0 ∧
    (∑ i : Fin digits.length, (digits.get i : ℝ) * frac.dens i.val) = (n : ℝ) ∧
    ∀ i : Fin digits.length,
      let digit := (digits.get i : ℝ)
      let bound := (frac.partDens.get? i.val).getD 0
      if i.val = 0 then digit < bound
      else digit ≤ bound ∧
        (digit = bound → digits[i.val - 1]? = some 0)

structure ColoredMachine (A Q : ℕ) where
  start : Fin Q
  step : Fin Q → Fin A → Fin Q
  color : Fin Q → ℤ
  color_mem : ∀ s, color s = -1 ∨ color s = 0 ∨ color s = 1

def runMSD {A Q : ℕ} (D : ColoredMachine A Q) (s : Fin Q) (u : List (Fin A)) : Fin Q :=
  u.foldl D.step s

def validMSD {A Q : ℕ} (D : ColoredMachine A Q) (s : Fin Q) (u : List (Fin A)) : Prop :=
  D.color (runMSD D s u) ≠ 0

def blockWord {A Q : ℕ} (D : ColoredMachine A Q) : ℕ → Fin Q → List ℤ
  | 0, s => if D.color s = 0 then [] else [D.color s]
  | k + 1, s => (List.finRange A).flatMap (fun d => blockWord D k (D.step s d))

def negWord (l : List ℤ) : List ℤ :=
  l.map (fun x => -x)

def maxPref : List ℤ → ℤ
  | [] => 0
  | [x] => x
  | x :: y :: xs => max x (x + maxPref (y :: xs))

def prefSumBefore {A Q : ℕ} (D : ColoredMachine A Q) (s : Fin Q) : List (Fin A) → ℤ
  | [] => 0
  | d :: u =>
    (∑ c ∈ Finset.univ.filter (fun c : Fin A => c < d),
      (blockWord D u.length (D.step s c)).sum) +
    prefSumBefore D (D.step s d) u

def inclusiveSum {A Q : ℕ} (D : ColoredMachine A Q) (s : Fin Q) (u : List (Fin A)) : ℤ :=
  prefSumBefore D s u + D.color (runMSD D s u)

def msdLt {A : ℕ} : List (Fin A) → List (Fin A) → Prop
  | a :: u, b :: v => a < b ∨ (a = b ∧ msdLt u v)
  | _, _ => False

def isStrictSigmaRecord {A Q : ℕ} (D : ColoredMachine A Q) (σ : ℤ)
    (s : Fin Q) (u : List (Fin A)) : Prop :=
  validMSD D s u ∧
    ∀ u' : List (Fin A), u'.length = u.length → validMSD D s u' → msdLt u' u →
      σ * inclusiveSum D s u' < σ * inclusiveSum D s u

end OMA.P_arxiv_2503_11734
end

-- ==================== PartA_RecordDFA ====================
section
namespace OMA.P_arxiv_2503_11734

private theorem walk_step (ξ : ℝ) (i : ℕ) :
    walk ξ (i+1) = walk ξ i + 1 ∨ walk ξ (i+1) = walk ξ i - 1 := by
  unfold walk
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ i+1)]
  split <;> omega

theorem isRecord_iff_strict_upper_or_lower (ξ : ℝ) (n : ℕ) :
    isRecord ξ n ↔
      (∀ m < n, walk ξ m < walk ξ n) ∨ (∀ m < n, walk ξ n < walk ξ m) := by
  constructor
  · intro h
    cases n with
    | zero => simp
    | succ n =>
      have side (m : ℕ) (hm : m ≤ n) :
          (walk ξ m < walk ξ (n+1) ↔ walk ξ 0 < walk ξ (n+1)) := by
        induction m with
        | zero => rfl
        | succ m ih =>
          have h₁ := h m (by omega)
          have h₂ := h (m+1) (by omega)
          have hs := walk_step ξ m
          have hi := ih (by omega)
          omega
      by_cases hz : walk ξ 0 < walk ξ (n+1)
      · exact Or.inl fun m hm => (side m (by omega)).2 hz
      · right
        intro m hm
        have := side m (by omega)
        have := h m hm
        omega
  · rintro (h | h) m hm
    · exact (h m hm).ne
    · exact (h m hm).ne'

-- The threshold is measured from the beginning of the remaining list.
private def below : List ℤ → ℤ → Prop
  | [], _ => True
  | x :: xs, t => x < t ∧ below xs (t-x)

private theorem below_peak (l : List ℤ) (t : ℤ) :
    below l t ↔ l = [] ∨ maxPref l < t := by
  induction l generalizing t with
  | nil => simp [below]
  | cons x xs ih =>
    cases xs with
    | nil => simp [below, maxPref]
    | cons y ys =>
      rw [below, ih]
      simp only [List.cons_ne_nil, false_or, maxPref, max_lt_iff]
      omega

private theorem below_append (l r : List ℤ) (t : ℤ) :
    below (l ++ r) t ↔ below l t ∧ below r (t-l.sum) := by
  induction l generalizing t with
  | nil => simp [below]
  | cons x xs ih =>
    simp only [List.cons_append, below, ih, List.sum_cons]
    rw [and_assoc]
    ring_nf

private def before {n : ℕ} (f : Fin n → ℤ) (d : Fin n) :=
  ∑ c ∈ Finset.univ.filter (fun c : Fin n => c < d), f c

private theorem before_succ {n : ℕ} (f : Fin (n+1) → ℤ) (d : Fin n) :
    before f d.succ = f 0 + before (fun i => f i.succ) d := by
  simp [before, Finset.sum_filter, Fin.sum_univ_succ]

private theorem below_flat {n : ℕ} (f : Fin n → List ℤ) (t : ℤ) :
    below ((List.finRange n).flatMap f) t ↔
      ∀ d, below (f d) (t - before (fun i => (f i).sum) d) := by
  induction n generalizing t with
  | zero => simp [List.finRange_zero, below]
  | succ n ih =>
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, below_append, ih]
    rw [Fin.forall_fin_succ]
    simp only [before_succ, sub_add_eq_sub_sub]
    simp [before]

private theorem sum_flat_PartA {n : ℕ} (f : Fin n → List ℤ) :
    ((List.finRange n).flatMap f).sum = ∑ d, (f d).sum := by
  induction n with
  | zero => simp [List.finRange_zero]
  | succ n ih =>
    simp only [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.sum_append,
      ih, Fin.sum_univ_succ]

private def signed (a : ℤ) (l : List ℤ) := l.map (a * ·)

private theorem signed_sum (a : ℤ) (l : List ℤ) : (signed a l).sum = a*l.sum := by
  induction l with
  | nil => simp [signed]
  | cons x xs ih => simpa [signed, mul_add] using congrArg (a*x + ·) ih

variable {A Q : ℕ} (D : ColoredMachine A Q)

private def peak (a : ℤ) (k : ℕ) (s : Fin Q) := maxPref (signed a (blockWord D k s))

private def live (k : ℕ) (s : Fin Q) := (blockWord D k s).Nonempty

private def off (a : ℤ) (k : ℕ) (s : Fin Q) (d : Fin A) :=
  a * before (fun c => (blockWord D k (D.step s c)).sum) d

private theorem below_children (a : ℤ) (k : ℕ) (s : Fin Q) (t : ℤ) :
    (live D (k+1) s → peak D a (k+1) s < t) ↔
    ∀ d, live D k (D.step s d) → off D a k s d + peak D a k (D.step s d) < t := by
  have rep (l : List ℤ) (z : ℤ) :
      below (signed a l) z ↔ (l.Nonempty → maxPref (signed a l) < z) := by
    rw [below_peak]
    simp [signed, List.Nonempty, or_iff_not_imp_left]
  change ((blockWord D (k+1) s).Nonempty → _) ↔ _
  unfold peak
  rw [← rep, blockWord, signed, List.map_flatMap, below_flat]
  apply forall_congr'
  intro d
  change below (signed a _) _ ↔ _
  rw [rep]
  apply imp_congr_right
  intro _
  have hm (l : List ℤ) : (l.map (a * ·)).sum = a*l.sum := signed_sum a l
  simp only [hm, off, before, Finset.mul_sum]
  omega

private theorem live_succ (k : ℕ) (s : Fin Q) :
    live D (k+1) s ↔ ∃ d, live D k (D.step s d) := by
  classical
  simp [live, List.Nonempty, blockWord, List.flatMap_eq_nil_iff]

private theorem endpoint_cons (a : ℤ) (s : Fin Q) (d : Fin A) (u : List (Fin A)) :
    a * inclusiveSum D s (d::u) =
      off D a u.length s d + a * inclusiveSum D (D.step s d) u := by
  simp [inclusiveSum, prefSumBefore, runMSD, off, before, mul_add, add_assoc]

private theorem valid_cons (s : Fin Q) (d : Fin A) (u : List (Fin A)) :
    validMSD D s (d::u) ↔ validMSD D (D.step s d) u := Iff.rfl

private theorem peak_spec (a : ℤ) (k : ℕ) (s : Fin Q) (t : ℤ) :
    (live D k s → peak D a k s < t) ↔
      ∀ u : List (Fin A), u.length = k → validMSD D s u → a * inclusiveSum D s u < t := by
  induction k generalizing s t with
  | zero =>
    simp [live, List.Nonempty, blockWord, peak, signed, validMSD, inclusiveSum,
      prefSumBefore, runMSD]
    split <;> simp_all [maxPref]
  | succ k ih =>
    rw [below_children]
    constructor
    · intro h u hu hv
      cases u with
      | nil => simp at hu
      | cons d u =>
        simp only [List.length_cons, Nat.succ.injEq] at hu
        rw [endpoint_cons, hu]
        have hc := (ih (D.step s d) (t-off D a k s d)).1
          (fun hl => by have := h d hl; omega) u hu hv
        omega
    · intro h d hl
      have hc := (ih (D.step s d) (t-off D a k s d)).2 (by
        intro u hu hv
        have he := h (d::u) (by simp [hu]) hv
        rw [endpoint_cons, hu] at he
        omega) hl
      omega


private theorem valid_live (s : Fin Q) (u : List (Fin A)) (h : validMSD D s u) :
    live D u.length s := by
  induction u generalizing s with
  | nil =>
    change D.color s ≠ 0 at h
    simp [live, blockWord, List.Nonempty, h]
  | cons d u ih => exact (live_succ D _ _).2 ⟨d, ih _ h⟩

private theorem endpoint_le (a : ℤ) (s : Fin Q) (u : List (Fin A))
    (h : validMSD D s u) : a * inclusiveSum D s u ≤ peak D a u.length s := by
  have := (peak_spec D a u.length s (peak D a u.length s + 1)).1
    (fun _ => by omega) u rfl h
  omega

private def gap (a : ℤ) (s : Fin Q) (u : List (Fin A)) :=
  peak D a u.length s - a * inclusiveSum D s u

private def childPeak (a : ℤ) (k : ℕ) (s : Fin Q) (d : Fin A) :=
  off D a k s d + peak D a k (D.step s d)

private theorem child_le (a : ℤ) (k : ℕ) (s : Fin Q) (d : Fin A)
    (h : live D k (D.step s d)) : childPeak D a k s d ≤ peak D a (k+1) s := by
  have := (below_children D a k s (peak D a (k+1) s + 1)).1 (fun _ => by omega) d h
  unfold childPeak
  omega

private theorem gap_cons (a : ℤ) (s : Fin Q) (d : Fin A) (u : List (Fin A)) :
    gap D a s (d::u) = gap D a (D.step s d) u +
      (peak D a (u.length+1) s - childPeak D a u.length s d) := by
  unfold gap childPeak
  rw [endpoint_cons, List.length_cons]
  ring

private theorem rec_cons (a : ℤ) (s : Fin Q) (d : Fin A) (u : List (Fin A)) :
    isStrictSigmaRecord D a s (d::u) ↔
      isStrictSigmaRecord D a (D.step s d) u ∧
      ∀ c < d, live D u.length (D.step s c) →
        gap D a (D.step s d) u < childPeak D a u.length s d - childPeak D a u.length s c := by
  have eqn : a * inclusiveSum D s (d::u) =
      childPeak D a u.length s d - gap D a (D.step s d) u := by
    rw [endpoint_cons]
    unfold childPeak gap
    ring
  constructor
  · intro h
    constructor
    · refine ⟨h.1, fun v hv hval hlt => ?_⟩
      have he := h.2 (d::v) (by simp [hv]) hval (Or.inr ⟨rfl, hlt⟩)
      rw [endpoint_cons, endpoint_cons, hv] at he
      omega
    · intro c hc hl
      have he := (peak_spec D a u.length (D.step s c)
        (a * inclusiveSum D s (d::u) - off D a u.length s c)).2 (by
          intro v hv hval
          have ht := h.2 (c::v) (by simp [hv]) hval (Or.inl hc)
          rw [endpoint_cons D a s c, hv] at ht
          omega) hl
      rw [eqn] at he
      unfold childPeak at *
      omega
  · rintro ⟨h, hb⟩
    refine ⟨h.1, fun v hv hval hlt => ?_⟩
    cases v with
    | nil => simp at hv
    | cons c v =>
      simp only [List.length_cons, Nat.succ.injEq] at hv
      rcases hlt with hc | ⟨rfl, hl⟩
      · have ht := valid_live D (D.step s c) v hval
        have he := endpoint_le D a (D.step s c) v hval
        rw [hv] at he ht
        have hh := hb c hc ht
        rw [eqn, endpoint_cons, hv]
        unfold childPeak at hh
        unfold childPeak
        omega
      · have := h.2 v hv hval hl
        rw [endpoint_cons, endpoint_cons, hv]
        omega

private theorem off_bound (a : ℤ) (ha : |a| = 1) (C : ℕ)
    (hC : ∀ k s, |(blockWord D k s).sum| ≤ (C : ℤ))
    (k : ℕ) (s : Fin Q) (d : Fin A) : |off D a k s d| ≤ (A*C : ℕ) := by
  unfold off before
  rw [abs_mul, ha, one_mul, Nat.cast_mul]
  let S := Finset.univ.filter (fun c : Fin A => c < d)
  calc
    _ ≤ ∑ c ∈ S, |(blockWord D k (D.step s c)).sum| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c ∈ S, (C : ℤ) := Finset.sum_le_sum fun c _ => hC k (D.step s c)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      gcongr
      exact_mod_cast (show S.card ≤ A by simpa using Finset.card_le_univ S)

private noncomputable def normPeak (a : ℤ) (k : ℕ) (s : Fin Q) :=
  by classical exact if live D k s then peak D a k s - peak D a k D.start else 0

-- Normalizing at the live root discards a common translation of all peaks.
private structure Aligned (a : ℤ) (k l : ℕ) (z : ℤ) : Prop where
  totals : ∀ s, (blockWord D k s).sum = (blockWord D l s).sum
  alive : ∀ s, live D k s ↔ live D l s
  peaks : ∀ s, live D k s → peak D a k s = peak D a l s + z

private theorem Aligned.children {a z : ℤ} {k l : ℕ} (h : Aligned D a k l z)
    (s : Fin Q) (d : Fin A) (hl : live D k (D.step s d)) :
    childPeak D a k s d = childPeak D a l s d + z := by
  simp only [childPeak, off, h.totals, h.peaks _ hl, add_assoc]

private theorem Aligned.succ {a z : ℤ} {k l : ℕ} (h : Aligned D a k l z) :
    Aligned D a (k+1) (l+1) z := by
  have hal (s : Fin Q) : live D (k+1) s ↔ live D (l+1) s := by
    simp only [live_succ, h.alive]
  refine ⟨?_, hal, ?_⟩
  · intro s
    simp only [blockWord, sum_flat_PartA, h.totals]
  · intro s hl
    have hr := (hal s).1 hl
    have compare (t : ℤ) : peak D a (k+1) s < t + z ↔ peak D a (l+1) s < t := by
      have hk := below_children D a k s (t+z)
      have hh := below_children D a l s t
      simp only [hl, hr, true_implies] at hk hh
      rw [hk, hh]
      apply forall_congr'
      intro d
      change (live D k _ → childPeak D a k s d < _) ↔ (live D l _ → childPeak D a l s d < _)
      constructor
      · intro h₁ h₂
        have hv := (h.alive _).2 h₂
        have := h₁ hv
        have := h.children D s d hv
        omega
      · intro h₁ hv
        have := h₁ ((h.alive _).1 hv)
        have := h.children D s d hv
        omega
    have h₁ := compare (peak D a (l+1) s + 1)
    have h₂ := compare (peak D a (k+1) s - z + 1)
    omega

-- Comparing two children costs at most two sibling offsets and one peak spread.
private def margin {A : ℕ} (C B : ℕ) := (2 * (A * C : ℕ) + B : ℤ)

private theorem child_margin (a : ℤ) (ha : |a| = 1) (C B : ℕ)
    (hC : ∀ k s, |(blockWord D k s).sum| ≤ (C : ℤ))
    (hB : ∀ k s t, live D k s → live D k t → |peak D a k s - peak D a k t| ≤ (B : ℤ))
    (k : ℕ) (s : Fin Q) (d c : Fin A) (hd : live D k (D.step s d))
    (hc : live D k (D.step s c)) :
    childPeak D a k s d - childPeak D a k s c ≤ margin (A := A) C B := by
  have h₁ := abs_le.mp (off_bound D a ha C hC k s d)
  have h₂ := abs_le.mp (off_bound D a ha C hC k s c)
  have h₃ := abs_le.mp (hB k _ _ hd hc)
  unfold margin childPeak
  omega

private def Agree (a K : ℤ) (u v : List (Fin A)) : Prop :=
  ∀ s, (isStrictSigmaRecord D a s u ↔ isStrictSigmaRecord D a s v) ∧
    (isStrictSigmaRecord D a s u → min K (gap D a s u) = min K (gap D a s v))

private theorem agree_cons (a K z : ℤ) (u v : List (Fin A)) (d : Fin A)
    (h : Aligned D a u.length v.length z) (hg : Agree D a K u v)
    (hK : ∀ s c, live D u.length (D.step s d) → live D u.length (D.step s c) →
      childPeak D a u.length s d - childPeak D a u.length s c ≤ K) :
    Agree D a K (d::u) (d::v) := by
  intro s
  have cond (hu : isStrictSigmaRecord D a (D.step s d) u) (c : Fin A)
      (hc : live D u.length (D.step s c)) :
      (gap D a (D.step s d) u < childPeak D a u.length s d - childPeak D a u.length s c) ↔
      (gap D a (D.step s d) v < childPeak D a v.length s d - childPeak D a v.length s c) := by
    have hd := valid_live D _ u hu.1
    have := h.children D s d hd
    have := h.children D s c hc
    have := (hg _).2 hu
    have := hK s c hd hc
    omega
  constructor
  · rw [rec_cons, rec_cons]
    constructor
    · rintro ⟨hu, hb⟩
      refine ⟨(hg _).1.mp hu, fun c hc hl => ?_⟩
      have hv := (h.alive _).2 hl
      exact (cond hu c hv).1 (hb c hc hv)
    · rintro ⟨hv, hb⟩
      have hu := (hg _).1.mpr hv
      exact ⟨hu, fun c hc hl => (cond hu c hl).2 (hb c hc ((h.alive _).1 hl))⟩
  · intro hr
    have hu := ((rec_cons D a s d u).1 hr).1
    have hd := valid_live D _ u hu.1
    have hp := valid_live D s (d::u) hr.1
    have ht := (h.succ D).peaks s hp
    have he := h.children D s d hd
    have hn := child_le D a u.length s d hd
    have hg' := (hg _).2 hu
    rw [gap_cons, gap_cons]
    omega

private theorem regular_from_code {α S : Type} [Fintype S] (code : List α → S)
    (test : S → Prop) (stable : ∀ u v, code u = code v → ∀ d, code (d::u) = code (d::v)) :
    Language.IsRegular (T := α) {w | test (code w.reverse)} := by
  classical
  -- Stability makes the successor independent of the chosen representative word.
  let step (s : S) (d : α) := if h : ∃ u, code u = s then code (d::h.choose) else s
  have move (d : α) (u : List α) : step (code u) d = code (d::u) := by
    have h : ∃ v, code v = code u := ⟨u, rfl⟩
    simp only [step, dif_pos h]
    exact stable _ _ h.choose_spec d
  let M : DFA α S := ⟨step, code [], {s | test s}⟩
  have invariant (w : List α) : M.eval w = code w.reverse := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w d ih =>
      rw [DFA.eval_append_singleton, ih, List.reverse_append]
      exact move d w.reverse
  refine ⟨S, inferInstance, M, ?_⟩
  ext w
  rw [DFA.mem_accepts, invariant]
  rfl

noncomputable section

private structure Cell (C B : ℕ) (K : ℤ) where
  total : ↥(Finset.Icc (-(C : ℤ)) (C : ℤ))
  alive : Bool
  relative : ↥(Finset.Icc (-(B : ℤ)) (B : ℤ))
  record : Bool
  distance : ↥(Finset.Icc 0 K)
  deriving Fintype

private noncomputable def storedGap (a K : ℤ) (s : Fin Q) (u : List (Fin A)) : ℤ := by
  classical exact if isStrictSigmaRecord D a s u then min K (gap D a s u) else 0

private def recLang (a : ℤ) : Language (Fin A) :=
  {w | isStrictSigmaRecord D a D.start w.reverse}

private theorem regular_sign (a : ℤ) (ha : |a| = 1) (C B : ℕ)
    (hroot : ∀ k, live D k D.start)
    (hC : ∀ k s, |(blockWord D k s).sum| ≤ (C : ℤ))
    (hB : ∀ k s t, live D k s → live D k t → |peak D a k s - peak D a k t| ≤ (B : ℤ)) :
    (recLang D a).IsRegular := by
  classical
  let K := margin (A := A) C B
  have hK : 0 ≤ K := by dsimp [K, margin]; positivity
  let code (u : List (Fin A)) (s : Fin Q) : Cell C B K := {
    total := ⟨_, Finset.mem_Icc.mpr (abs_le.mp (hC u.length s))⟩
    alive := decide (live D u.length s)
    relative := ⟨normPeak D a u.length s, by
      apply Finset.mem_Icc.mpr
      by_cases hl : live D u.length s
      · simpa only [normPeak, if_pos hl] using abs_le.mp (hB _ _ _ hl (hroot _))
      · simp [normPeak, hl]⟩
    record := decide (isStrictSigmaRecord D a s u)
    distance := ⟨storedGap D a K s u, by
      apply Finset.mem_Icc.mpr
      by_cases h : isStrictSigmaRecord D a s u
      · have := endpoint_le D a s u h.1
        simp only [storedGap, if_pos h, gap]
        omega
      · simp [storedGap, h, hK]⟩ }
  let test (x : Fin Q → Cell C B K) := (x D.start).record = true
  have stable (u v : List (Fin A)) (he : code u = code v) (d : Fin A) :
      code (d::u) = code (d::v) := by
    have same (s : Fin Q) := congrFun he s
    have al (s : Fin Q) : live D u.length s ↔ live D v.length s := by
      simpa [code] using congrArg Cell.alive (same s)
    let z := peak D a u.length D.start - peak D a v.length D.start
    have ht : Aligned D a u.length v.length z := by
      constructor
      · intro s
        exact congrArg (fun x => x.total.val) (same s)
      · exact al
      · intro s hl
        have hv := (al s).1 hl
        have rel : normPeak D a u.length s = normPeak D a v.length s :=
          congrArg (fun x => x.relative.val) (same s)
        simp only [normPeak, if_pos hl, if_pos hv] at rel
        dsimp [z]
        omega
    have hr : Agree D a K u v := by
      intro s
      have rs : isStrictSigmaRecord D a s u ↔ isStrictSigmaRecord D a s v := by
        simpa [code] using congrArg Cell.record (same s)
      refine ⟨rs, fun h => ?_⟩
      have eqg : storedGap D a K s u = storedGap D a K s v :=
        congrArg (fun x => x.distance.val) (same s)
      simpa only [storedGap, if_pos h, if_pos (rs.1 h)] using eqg
    have stepT := ht.succ D
    have stepR := agree_cons D a K z u v d ht hr (fun s c => child_margin D a ha C B hC hB _ s d c)
    funext s
    have la := stepT.alive s
    have ra := (stepR s).1
    have nr : normPeak D a (u.length+1) s = normPeak D a (v.length+1) s := by
      by_cases hl : live D (u.length+1) s
      · have := stepT.peaks s hl
        have := stepT.peaks D.start (hroot _)
        simp only [normPeak, if_pos hl, if_pos (la.1 hl)]
        omega
      · simp only [normPeak, if_neg hl, if_neg (fun h => hl (la.2 h))]
    have gs : storedGap D a K s (d::u) = storedGap D a K s (d::v) := by
      by_cases h : isStrictSigmaRecord D a s (d::u)
      · simpa only [storedGap, if_pos h, if_pos (ra.1 h)] using (stepR s).2 h
      · simp only [storedGap, if_neg h, if_neg (fun hh => h (ra.2 hh))]
    simp only [code, List.length_cons, stepT.totals, la, nr, ra, gs]
  have h := regular_from_code code test stable
  simpa only [test, code, decide_eq_true_eq, recLang] using h

theorem record_dfa_of_bounded_colored_machine
    {A Q : ℕ} (hA : 0 < A) (D : ColoredMachine A Q)
    (hroot : ∀ k : ℕ, (blockWord D k D.start).Nonempty)
    (htot : ∃ C₁ : ℕ, ∀ (k : ℕ) (s : Fin Q), |(blockWord D k s).sum| ≤ (C₁ : ℤ))
    (hspread : ∃ C₂ : ℕ, ∀ (k : ℕ) (s t : Fin Q),
      (blockWord D k s).Nonempty → (blockWord D k t).Nonempty →
      |maxPref (blockWord D k s) - maxPref (blockWord D k t)| ≤ (C₂ : ℤ) ∧
      |maxPref (negWord (blockWord D k s)) - maxPref (negWord (blockWord D k t))| ≤ (C₂ : ℤ)) :
    ∃ (states : ℕ) (M : DFA (Fin A) (Fin states)),
      ∀ w : List (Fin A), validMSD D D.start w.reverse →
        (w ∈ M.accepts ↔
          isStrictSigmaRecord D 1 D.start w.reverse ∨
          isStrictSigmaRecord D (-1) D.start w.reverse) := by
  classical
  obtain ⟨A, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hA.ne'
  obtain ⟨C, hC⟩ := htot
  obtain ⟨B, hB⟩ := hspread
  have hpos := regular_sign D 1 (by norm_num) C B hroot hC (by
    intro k s t hs ht
    simpa [peak, signed] using (hB k s t hs ht).1)
  have hneg := regular_sign D (-1) (by norm_num) C B hroot hC (by
    intro k s t hs ht
    simpa [peak, signed, negWord] using (hB k s t hs ht).2)
  obtain ⟨S, inst, M, h⟩ := hpos.add hneg
  refine ⟨Fintype.card S, M.reindex (Fintype.equivFin S), fun w _ => ?_⟩
  rw [DFA.accepts_reindex, h]
  rfl

end

end OMA.P_arxiv_2503_11734
end

-- ==================== PartB1_ContinuedFractions ====================
section
namespace OMA.P_arxiv_2503_11734

namespace QuadraticCF

open GenContFract

theorem fract_irr {x : ℝ} (hx : Irrational x) : Irrational (Int.fract x) :=
  hx.sub_intCast _

theorem fract_pos {x : ℝ} (hx : Irrational x) : 0 < Int.fract x :=
  lt_of_le_of_ne (Int.fract_nonneg _) (fract_irr hx).ne_zero.symm

theorem floor_parity_fract (x : ℝ) (j : ℕ) :
    Even ⌊2 * (j : ℝ) * x⌋ ↔ Even ⌊2 * (j : ℝ) * Int.fract x⌋ := by
  have he : 2 * (j : ℝ) * x = 2 * (j : ℝ) * Int.fract x + ((2 * (j : ℤ) * ⌊x⌋ : ℤ) : ℝ) := by
    push_cast
    unfold Int.fract
    ring
  rw [he, Int.floor_add_intCast, Int.even_add]
  simp

theorem walk_fract (x : ℝ) : walk x = walk (Int.fract x) := by
  funext n
  unfold walk
  apply Finset.sum_congr rfl
  intro j _
  simp only [floor_parity_fract x j]

noncomputable def gauss (x : ℝ) := (Int.fract x)⁻¹

noncomputable def tail (x : ℝ) : ℕ → ℝ
  | 0 => gauss x
  | n+1 => gauss (tail x n)

theorem tail_shift (x : ℝ) (n : ℕ) : tail x (n+1) = tail (gauss x) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg gauss ih

theorem tail_irr {x : ℝ} (hx : Irrational x) (n : ℕ) : Irrational (tail x n) := by
  induction n with
  | zero => exact (fract_irr hx).inv
  | succ n ih => exact (fract_irr ih).inv

theorem gauss_gt_one {x : ℝ} (hx : Irrational x) : 1 < gauss x := by
  simpa [gauss, one_div] using (one_lt_div (fract_pos hx)).mpr (Int.fract_lt_one x)

theorem tail_gt_one {x : ℝ} (hx : Irrational x) (n : ℕ) : 1 < tail x n := by
  cases n with
  | zero => exact gauss_gt_one hx
  | succ n => exact gauss_gt_one (tail_irr hx n)

noncomputable def digit (x : ℝ) (n : ℕ) : ℕ := ⌊tail x n⌋₊

theorem digit_pos {x : ℝ} (hx : Irrational x) (n : ℕ) : 0 < digit x n := by
  exact Nat.floor_pos.mpr (tail_gt_one hx n).le

theorem digit_eq_floor {x : ℝ} (hx : Irrational x) (n : ℕ) :
    (digit x n : ℤ) = ⌊tail x n⌋ :=
  Int.natCast_floor_eq_floor (by linarith [tail_gt_one hx n])

theorem coeff_spec {x : ℝ} (hx : Irrational x) (n : ℕ) :
    (GenContFract.of x).s.get? n = some ⟨1, (digit x n : ℝ)⟩ := by
  induction n generalizing x with
  | zero =>
    have h := of_s_head (fract_pos hx).ne'
    change (GenContFract.of x).s.get? 0 = some ⟨1, (⌊tail x 0⌋ : ℝ)⟩ at h
    simpa only [← digit_eq_floor hx, Int.cast_natCast] using h
  | succ n ih =>
    rw [of_s_succ, ih (fract_irr hx).inv]
    simp only [digit, tail_shift, gauss]

theorem partDen_spec {x : ℝ} (hx : Irrational x) (n : ℕ) :
    (GenContFract.of x).partDens.get? n = some (digit x n : ℝ) :=
  partDen_eq_s_b (coeff_spec hx n)

noncomputable def denom (x : ℝ) : ℕ → ℕ
  | 0 => 1
  | 1 => digit x 0
  | n+2 => digit x (n+1) * denom x (n+1) + denom x n

noncomputable def numer (x : ℝ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 => digit x (n+1) * numer x (n+1) + numer x n

theorem denom_spec {x : ℝ} (hx : Irrational x) (n : ℕ) :
    (GenContFract.of x).dens n = (denom x n : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [denom]
  | one => exact first_den_eq (coeff_spec hx 0)
  | more n h₀ h₁ =>
    rw [dens_recurrence (coeff_spec hx (n+1)) h₀ h₁]
    simp [denom]

theorem tail_fract (x : ℝ) (n : ℕ) : tail (Int.fract x) n = tail x n := by
  induction n with
  | zero => simp [tail, gauss, Int.fract_fract]
  | succ n ih => exact congrArg gauss ih

theorem denom_fract (x : ℝ) (n : ℕ) : denom (Int.fract x) n = denom x n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [denom, digit, tail_fract]
  | more n h₀ h₁ => simp [denom, digit, tail_fract, h₀, h₁]

theorem partDens_fract {x : ℝ} (hx : Irrational x) :
    (GenContFract.of x).partDens = (GenContFract.of (Int.fract x)).partDens := by
  apply Stream'.Seq.ext
  intro i
  simp only [partDen_spec hx, partDen_spec (fract_irr hx), digit, tail_fract]

theorem dens_fract {x : ℝ} (hx : Irrational x) :
    (GenContFract.of x).dens = (GenContFract.of (Int.fract x)).dens := by
  funext i
  simp only [denom_spec hx, denom_spec (fract_irr hx), denom_fract]

theorem numer_spec {x : ℝ} (hx : Irrational x) (n : ℕ) :
    (GenContFract.of (Int.fract x)).nums n = (numer x n : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [numer, of_h_eq_floor]
  | one => simp [first_num_eq (coeff_spec (fract_irr hx) 0), of_h_eq_floor, numer]
  | more n h₀ h₁ =>
    rw [nums_recurrence (coeff_spec (fract_irr hx) (n+1)) h₀ h₁]
    simp [numer, digit, tail_fract]

theorem represents_fract {x : ℝ} (hx : Irrational x) (w : List ℕ) (n : ℕ) :
    represents x w n ↔ represents (Int.fract x) w n := by
  simp only [represents, denom_spec hx, denom_spec (fract_irr hx), denom_fract,
    partDen_spec hx, partDen_spec (fract_irr hx), digit, tail_fract]

theorem denom_mono {x : ℝ} (hx : Irrational x) (n : ℕ) :
    denom x n ≤ denom x (n+1) := by
  cases n with
  | zero => exact digit_pos hx 0
  | succ n =>
    change _ ≤ digit x (n+1) * denom x (n+1) + _
    have := Nat.le_mul_of_pos_left (denom x (n+1)) (digit_pos hx (n+1))
    omega

theorem denom_pos {x : ℝ} (hx : Irrational x) (n : ℕ) : 0 < denom x n := by
  exact (monotone_nat_of_le_succ (denom_mono hx) (Nat.zero_le n) : denom x 0 ≤ _)

theorem denom_growth {x : ℝ} (hx : Irrational x) (n : ℕ) :
    2 * denom x n ≤ denom x (n+2) := by
  change _ ≤ digit x (n+1) * denom x (n+1) + _
  have := Nat.le_mul_of_pos_left (denom x (n+1)) (digit_pos hx (n+1))
  have := denom_mono hx n
  omega

end QuadraticCF

end OMA.P_arxiv_2503_11734
end

-- ==================== PartB_Helper_Grid ====================
section
namespace OMA.P_arxiv_2503_11734.QuadraticCF

open Finset

noncomputable def stepSign (x : ℝ) (m : ℕ) : ℤ :=
  if Even ⌊2 * (m : ℝ) * Int.fract x⌋ then 1 else -1

theorem stepSign_zero (x : ℝ) : stepSign x 0 = 1 := by simp [stepSign]

theorem sum_stepSign_eq_one_add_walk (x : ℝ) (n : ℕ) :
    ∑ r ∈ range (n+1), stepSign x r = 1 + walk x n := by
  have he : range (n+1) = insert 0 (Icc 1 n) := by ext r; simp; omega
  rw [he, sum_insert (by simp), stepSign_zero, walk]
  congr 1
  apply sum_congr rfl
  intro r _
  simp only [stepSign, floor_parity_fract x r]

theorem convergent_det (x : ℝ) (n : ℕ) :
    (numer x (n+1) : ℤ) * denom x n - (numer x n : ℤ) * denom x (n+1) = (-1 : ℤ)^n := by
  induction n with
  | zero => simp [numer, denom]
  | succ n ih =>
    rw [show numer x (n+2) = _ from numer.eq_3 ..,
        show denom x (n+2) = _ from denom.eq_3 .., pow_succ, ← ih]
    push_cast
    ring

theorem convergent_coprime (x : ℝ) (n : ℕ) : Nat.Coprime (numer x n) (denom x n) := by
  apply IsCoprime.natCoprime
  let s := (-1 : ℤ)^n
  refine ⟨-s * denom x (n+1), s * numer x (n+1), ?_⟩
  have h : s * s = 1 := by simp [s, ← mul_pow]
  linear_combination s * convergent_det x n + h

noncomputable def Grid.err (x : ℝ) (n : ℕ) : ℝ :=
  (denom x n : ℝ) * Int.fract x - (numer x n : ℝ)

theorem err_recurrence (x : ℝ) (n : ℕ) :
    Grid.err x (n+2) = digit x (n+1) * Grid.err x (n+1) + Grid.err x n := by
  simp only [Grid.err, numer.eq_3, denom.eq_3, Nat.cast_add, Nat.cast_mul]
  ring

private theorem grid_tail_inv {x : ℝ} (hx : Irrational x) (n : ℕ) :
    (tail x n - digit x n) * tail x (n+1) = 1 := by
  change _ * (Int.fract (tail x n))⁻¹ = 1
  rw [← Int.cast_natCast (digit x n) (R := ℝ), digit_eq_floor hx]
  exact mul_inv_cancel₀ (fract_pos (tail_irr hx n)).ne'

theorem err_tail_ratio {x : ℝ} (hx : Irrational x) (n : ℕ) :
    Grid.err x n = -tail x (n+1) * Grid.err x (n+1) := by
  induction n with
  | zero =>
    have h := grid_tail_inv hx 0
    have hg : tail x 0 * Int.fract x = 1 := inv_mul_cancel₀ (fract_pos hx).ne'
    simp only [Grid.err, denom, numer, Nat.cast_one, Nat.cast_zero, one_mul, sub_zero]
    linear_combination -(Int.fract x) * h + tail x 1 * hg
  | succ n ih =>
    rw [err_recurrence]
    linear_combination tail x (n+2) * ih - Grid.err x (n+1) * grid_tail_inv hx (n+1)

theorem err_sign {x : ℝ} (hx : Irrational x) (n : ℕ) :
    0 < (-1 : ℝ)^n * Grid.err x n := by
  induction n with
  | zero => simpa [Grid.err, denom, numer] using fract_pos hx
  | succ n ih =>
    rw [pow_succ]
    rw [err_tail_ratio hx n] at ih
    have hp : 0 < tail x (n+1) := by linarith [tail_gt_one hx (n+1)]
    by_contra! h
    nlinarith only [ih, mul_nonpos_of_nonneg_of_nonpos hp.le h]

private theorem grid_abs_tail {x : ℝ} (hx : Irrational x) (n : ℕ) :
    |Grid.err x n| = tail x (n+1) * |Grid.err x (n+1)| := by
  simpa only [abs_mul, abs_neg, abs_of_pos (show 0 < tail x (n+1) by linarith [tail_gt_one hx (n+1)])]
    using congrArg abs (err_tail_ratio hx n)

theorem err_abs_lt {x : ℝ} (hx : Irrational x) (n : ℕ) :
    |Grid.err x n| < 1 / (denom x (n+1) : ℝ) := by
  have hd : Grid.err x n * denom x (n+1) - Grid.err x (n+1) * denom x n = (-1 : ℝ)^n := by
    have ht := congrArg (Int.cast (R := ℝ)) (convergent_det x n)
    push_cast at ht
    unfold Grid.err
    linarith only [ht]
  rw [err_tail_ratio hx n] at hd
  have hd' : -Grid.err x (n+1) * (tail x (n+1) * denom x (n+1) + denom x n) = (-1 : ℝ)^n := by
    linarith only [hd]
  have hq : (0 : ℝ) < denom x n := by exact_mod_cast denom_pos hx n
  have hq' : (0 : ℝ) < denom x (n+1) := by exact_mod_cast denom_pos hx (n+1)
  have ht := tail_gt_one hx (n+1)
  have ha := congrArg abs hd'
  rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < tail x (n+1) * denom x (n+1) + denom x n),
      abs_pow] at ha
  norm_num at ha
  have hn : Grid.err x (n+1) ≠ 0 := by
    intro hz
    simpa [hz] using err_sign hx (n+1)
  rw [lt_div_iff₀ hq', grid_abs_tail hx]
  nlinarith only [ha, mul_pos (abs_pos.mpr hn) hq]

theorem err_telescope_step {x : ℝ} (hx : Irrational x) (n : ℕ) :
    (digit x (n+1) : ℝ) * |Grid.err x (n+1)| = |Grid.err x n| - |Grid.err x (n+2)| := by
  rw [grid_abs_tail hx n, grid_abs_tail hx (n+1)]
  linear_combination -|Grid.err x (n+2)| * grid_tail_inv hx (n+1)

theorem err_telescope_zero {x : ℝ} (hx : Irrational x) :
    (digit x 0 : ℝ) * |Grid.err x 0| = 1 - |Grid.err x 1| := by
  have h := grid_abs_tail hx 0
  have hg : tail x 0 * |Grid.err x 0| = 1 := by
    simpa [Grid.err, denom, numer, tail, gauss, abs_of_pos (fract_pos hx)] using
      inv_mul_cancel₀ (fract_pos hx).ne'
  linear_combination hg - |Grid.err x 1| * grid_tail_inv hx 0 - (tail x 0 - digit x 0) * h


private noncomputable def prevAbs (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => |Grid.err x n|

private theorem grid_potential_step {x : ℝ} (hx : Irrational x) (n : ℕ) :
    (digit x n : ℝ) * |Grid.err x n| =
      (prevAbs x n + |Grid.err x n|) - (prevAbs x (n+1) + |Grid.err x (n+1)|) := by
  cases n with
  | zero => simp only [prevAbs]; linarith [err_telescope_zero hx]
  | succ n => simp only [prevAbs]; linarith [err_telescope_step hx n]

theorem ostrowski_phase_bound {x : ℝ} (hx : Irrational x) (k m : ℕ) (c : ℕ → ℕ)
    (hc : ∀ i, c i ≤ digit x i) :
    |∑ i ∈ Ico k m, (c i : ℝ) * Grid.err x i| < 2 / (denom x k : ℝ) := by
  have hq : (0 : ℝ) < denom x k := by exact_mod_cast denom_pos hx k
  by_cases hkm : k ≤ m
  · have hs : ∑ i ∈ Ico k m, (digit x i : ℝ) * |Grid.err x i| =
        (prevAbs x k + |Grid.err x k|) - (prevAbs x m + |Grid.err x m|) := by
      induction m, hkm using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [sum_Ico_succ_top hm, ih, grid_potential_step hx m]
        ring
    have hp : 0 ≤ prevAbs x m := by cases m <;> simp [prevAbs]
    have hm : (denom x k : ℝ) ≤ denom x (k+1) := by exact_mod_cast denom_mono hx k
    have he := (err_abs_lt hx k).trans_le (one_div_le_one_div_of_le hq hm)
    have hprev : prevAbs x k ≤ 1 / (denom x k : ℝ) := by
      cases k with
      | zero => simp [prevAbs, denom]
      | succ k => exact (err_abs_lt hx k).le
    calc
      _ ≤ ∑ i ∈ Ico k m, |(c i : ℝ) * Grid.err x i| := abs_sum_le_sum_abs ..
      _ ≤ ∑ i ∈ Ico k m, (digit x i : ℝ) * |Grid.err x i| := by
        apply sum_le_sum
        intro i _
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc i) (abs_nonneg _)
      _ < _ := by rw [hs, show (2:ℝ) = 1+1 by norm_num, add_div]; linarith [abs_nonneg (Grid.err x m)]
  · rw [Ico_eq_empty_of_le (by omega : m ≤ k)]
    simp [show 0 < (2:ℝ) / denom x k by positivity]

noncomputable def blockList (x : ℝ) (h L : ℕ) : List ℤ :=
  (List.range L).map (fun r => stepSign x (h+r))

def gridSign (p q r : ℕ) : ℤ := if 2 * (r*p % q) < q then 1 else -1

def Grid.ValidStart (x : ℝ) (k h : ℕ) : Prop :=
  ∃ (m : ℕ) (c : ℕ → ℕ), (∀ i, c i ≤ digit x i) ∧ h = ∑ i ∈ Ico k m, c i * denom x i

theorem Grid.validStart_zero (x : ℝ) (k : ℕ) : Grid.ValidStart x k 0 :=
  ⟨k, fun _ => 0, by simp, by simp⟩

private theorem grid_phase_lift {x : ℝ} (hx : Irrational x) {k h : ℕ}
    (hh : Grid.ValidStart x k h) :
    ∃ z : ℕ, |(h : ℝ) * Int.fract x - z| < 2 / (denom x k : ℝ) := by
  obtain ⟨m,c,hc,rfl⟩ := hh
  refine ⟨∑ i ∈ Ico k m, c i * numer x i, ?_⟩
  convert ostrowski_phase_bound hx k m c hc using 2
  push_cast
  simp only [sum_mul, Grid.err, mul_sub, sum_sub_distrib, mul_assoc]

private theorem residue_inj {p q : ℕ} (hc : Nat.Coprime p q) :
    Set.InjOn (fun r : ℕ => r*p % q) (↑(range q) : Set ℕ) := by
  intro a ha b hb hab
  exact (Nat.ModEq.cancel_right_of_coprime hc.symm hab).eq_of_lt_of_lt (mem_range.mp ha) (mem_range.mp hb)

private def danger (q : ℕ) : Finset ℕ :=
  range 3 ∪ Ico (q/2 - 3) (q/2 + 4) ∪ Ico (q-3) q

private theorem danger_card (q : ℕ) : (danger q).card ≤ 13 := by
  unfold danger
  apply (card_union_le ..).trans
  have h := card_union_le (range 3) (Ico (q/2-3) (q/2+4))
  simp only [Nat.card_Ico, card_range] at *
  omega


private theorem stable_grid_sign {q u : ℕ} (hq : 0 < q) (hu : u < q)
    (hs : u ∉ danger q) {t : ℝ} (hd : |(q : ℝ)*t-u| < 3) (z : ℤ) :
    (if Even ⌊2*(t+z)⌋ then (1:ℤ) else -1) = if 2*u < q then 1 else -1 := by
  simp only [danger, mem_union, mem_range, mem_Ico] at hs
  have he : 2*(t+z) = 2*t + ((2*z : ℤ) : ℝ) := by push_cast; ring
  simp only [he, Int.floor_add_intCast, Int.even_add, even_two_mul, iff_true]
  obtain ⟨hl,hh⟩ := abs_lt.mp hd
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  by_cases hb : 2*u < q
  · have hl' : (3:ℝ) ≤ u := by exact_mod_cast (show 3 ≤ u by omega)
    have hh' : 2*(u:ℝ)+6 ≤ q := by exact_mod_cast (show 2*u+6 ≤ q by omega)
    have hf : ⌊2*t⌋ = 0 := by
      apply Int.floor_eq_iff.mpr
      constructor
      · apply (mul_le_mul_iff_left₀ hp).mp
        push_cast
        nlinarith only [hl, hl']
      · apply (mul_lt_mul_iff_left₀ hp).mp
        push_cast
        nlinarith only [hh, hh']
    simp [hf,hb]
  · have hl' : (q:ℝ)+6 ≤ 2*u := by exact_mod_cast (show q+6 ≤ 2*u by omega)
    have hh' : (u:ℝ)+3 ≤ q := by exact_mod_cast (show u+3 ≤ q by omega)
    have hf : ⌊2*t⌋ = 1 := by
      apply Int.floor_eq_iff.mpr
      constructor
      · apply (mul_le_mul_iff_left₀ hp).mp
        push_cast
        nlinarith only [hl, hl']
      · apply (mul_lt_mul_iff_left₀ hp).mp
        push_cast
        nlinarith only [hh, hh']
    simp [hf,hb]

theorem grid_mismatch_bound {x : ℝ} (hx : Irrational x) {k h : ℕ} (hh : Grid.ValidStart x k h) :
    ((range (denom x k)).filter (fun r => stepSign x (h+r) ≠ gridSign (numer x k) (denom x k) r)).card ≤ 13 := by
  let q := denom x k
  let p := numer x k
  have hq : 0 < q := denom_pos hx k
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  obtain ⟨z,hz⟩ := grid_phase_lift hx hh
  apply le_trans (b := (danger q).card) _ (danger_card q)
  apply card_le_card_of_injOn (fun r => r*p % q)
  · intro r hr
    obtain ⟨hr, hne⟩ := mem_filter.mp hr
    have hrq : r < q := mem_range.mp hr
    by_contra hs
    let u := r*p % q
    let d := r*p / q
    let t := ((h:ℝ)+r)*Int.fract x - (z+d : ℕ)
    have hde : (u:ℝ) + (q:ℝ)*d = (r:ℝ)*p := by exact_mod_cast Nat.mod_add_div (r*p) q
    have hid : (q:ℝ)*t-u = q*((h:ℝ)*Int.fract x-z) + r*Grid.err x k := by
      dsimp only [t, Grid.err]
      push_cast
      change _ = _ + r*((q:ℝ)*Int.fract x-p)
      linarith only [hde]
    have hsm : |(h:ℝ)*Int.fract x-z| * q < 2 := (lt_div_iff₀ hqr).mp hz
    have he := (err_abs_lt hx k).trans_le (one_div_le_one_div_of_le hqr
      (by exact_mod_cast denom_mono hx k))
    have hr' : (r:ℝ) ≤ q := by exact_mod_cast hrq.le
    have hrb := (mul_le_mul_of_nonneg_left hr' (abs_nonneg (Grid.err x k))).trans_lt
      ((lt_div_iff₀ hqr).mp he)
    have ht : |(q:ℝ)*t-u| < 3 := by
      rw [hid]
      apply (abs_add_le ..).trans_lt
      simp only [abs_mul, abs_of_pos hqr, abs_of_nonneg (show (0:ℝ) ≤ r from Nat.cast_nonneg r)]
      linarith only [hsm,hrb]
    have hh' := stable_grid_sign hq (Nat.mod_lt _ hq) hs ht ((z+d:ℕ):ℤ)
    apply hne
    have hcancel : t + (((z+d:ℕ):ℤ):ℝ) = ((h:ℝ)+r)*Int.fract x := by
      unfold t
      push_cast
      ring
    rw [hcancel] at hh'
    simpa only [stepSign, gridSign, Nat.cast_add, mul_assoc] using hh'
  · exact (residue_inj (convergent_coprime x k)).mono (by intro r hr; exact (mem_filter.mp hr).1)

theorem gridSign_sum {p q : ℕ} (hc : Nat.Coprime p q) (hq : 0 < q) :
    ∑ r ∈ range q, gridSign p q r = (q % 2 : ℕ) := by
  let f := fun u : ℕ => if 2*u < q then (1:ℤ) else -1
  have himg : (range q).image (fun r => r*p % q) = range q := by
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨r,_,rfl⟩ := mem_image.mp hu
      exact mem_range.mpr (Nat.mod_lt _ hq)
    · rw [card_image_of_injOn (residue_inj hc)]
  change ∑ r ∈ range q, f (r*p % q) = _
  rw [← sum_image (f := f) (residue_inj hc), himg]
  have h₁ : (range q).filter (fun r => 2*r < q) = range ((q+1)/2) := by ext r; simp; omega
  have h₂ : (range q).filter (fun r => ¬2*r < q) = Ico ((q+1)/2) q := by ext r; simp; omega
  simp only [f, sum_ite, h₁,h₂,sum_const, card_range, Nat.card_Ico, nsmul_eq_mul]
  omega


theorem maxPref_append {l₁ l₂ : List ℤ} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    maxPref (l₁ ++ l₂) = max (maxPref l₁) (l₁.sum + maxPref l₂) := by
  induction l₁ with
  | nil => contradiction
  | cons a xs ih =>
    cases xs with
    | nil =>
      cases l₂ with
      | nil => contradiction
      | cons b ys => simp [maxPref]
    | cons b ys =>
      have he := ih (by simp)
      simp only [List.cons_append, List.sum_cons, maxPref] at he ⊢
      omega

theorem maxPref_le_append (l₂ : List ℤ) {l₁ : List ℤ} (h₁ : l₁ ≠ []) :
    maxPref l₁ ≤ maxPref (l₁ ++ l₂) := by
  by_cases hh : l₂ = []
  · simp [hh]
  · rw [maxPref_append h₁ hh]; exact le_max_left ..

private theorem grid_word_dist {α : Type*} (f g : α → ℤ) (l : List α) :
    |maxPref (l.map f) - maxPref (l.map g)| ≤ (l.map (fun i => |f i-g i|)).sum ∧
    |(l.map f).sum - (l.map g).sum| ≤ (l.map (fun i => |f i-g i|)).sum := by
  induction l with
  | nil => simp [maxPref]
  | cons a xs ih =>
    cases xs with
    | nil => simp [maxPref]
    | cons b ys =>
      obtain ⟨hm,hs⟩ := ih
      have ha := abs_le.mp (le_refl |f a-g a|)
      obtain ⟨hm₁,hm₂⟩ := abs_le.mp hm
      obtain ⟨hs₁,hs₂⟩ := abs_le.mp hs
      simp only [List.map_cons, List.sum_cons] at *
      simp only [maxPref]
      constructor <;> apply abs_le.mpr <;> constructor <;> omega

private theorem grid_list_dist {x : ℝ} (hx : Irrational x) {k h : ℕ} (hh : Grid.ValidStart x k h) :
    ((List.range (denom x k)).map (fun r => |stepSign x (h+r)-gridSign (numer x k) (denom x k) r|)).sum ≤ 26 := by
  let q := denom x k
  let a := fun r => stepSign x (h+r)
  let b := gridSign (numer x k) q
  change ((List.range q).map (fun r => |a r-b r|)).sum ≤ _
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  calc
    _ ≤ ∑ r ∈ range q, (if a r ≠ b r then (2:ℤ) else 0) := by
      apply sum_le_sum
      intro r _
      by_cases he : a r = b r
      · simp [he]
      · simp only [he, ne_eq, not_false_eq_true, if_true]
        dsimp [a,b,stepSign,gridSign]
        split <;> split <;> norm_num
    _ ≤ _ := by
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul]
      have ht := grid_mismatch_bound hx hh
      change ((range q).filter (fun r => a r ≠ b r)).card ≤ 13 at ht
      omega

theorem blockList_sum_bound_sharp {x : ℝ} (hx : Irrational x) {k h : ℕ} (hh : Grid.ValidStart x k h) :
    |(blockList x h (denom x k)).sum| ≤ 27 := by
  let q := denom x k
  let b := gridSign (numer x k) q
  have ht := (grid_word_dist (fun r => stepSign x (h+r)) b (List.range q)).2.trans (grid_list_dist hx hh)
  have he : ((List.range q).map b).sum = (q % 2 : ℕ) := by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    exact gridSign_sum (convergent_coprime x k) (denom_pos hx k)
  change |(blockList x h q).sum - _| ≤ 26 at ht
  rw [he] at ht
  change |(blockList x h q).sum| ≤ _
  rw [abs_le] at *
  omega

theorem blockList_sum_bound {x : ℝ} (hx : Irrational x) {k h : ℕ} (hh : Grid.ValidStart x k h) :
    |(blockList x h (denom x k)).sum| ≤ 61 :=
  (blockList_sum_bound_sharp hx hh).trans (by decide)

private theorem grid_block_max_dist {x : ℝ} (hx : Irrational x) {k h : ℕ} (hh : Grid.ValidStart x k h) :
    let l := (List.range (denom x k)).map (gridSign (numer x k) (denom x k))
    |maxPref (blockList x h (denom x k)) - maxPref l| ≤ 26 ∧
    |maxPref (negWord (blockList x h (denom x k))) - maxPref (negWord l)| ≤ 26 := by
  let q := denom x k
  let a := fun r => stepSign x (h+r)
  let b := gridSign (numer x k) q
  constructor
  · exact (grid_word_dist a b (List.range q)).1.trans (grid_list_dist hx hh)
  · have he := (grid_word_dist (fun r => -a r) (fun r => -b r) (List.range q)).1
    simp only [neg_sub_neg, abs_sub_comm (b _) (a _)] at he
    simpa only [blockList,negWord,List.map_map,Function.comp_def] using he.trans (grid_list_dist hx hh)

theorem blockList_maxPref_close {x : ℝ} (hx : Irrational x) {k h : ℕ} (hh : Grid.ValidStart x k h) :
    |maxPref (blockList x h (denom x k)) - maxPref (blockList x 0 (denom x k))| ≤ 120 ∧
    |maxPref (negWord (blockList x h (denom x k))) -
      maxPref (negWord (blockList x 0 (denom x k)))| ≤ 120 := by
  obtain ⟨h₁,h₂⟩ := grid_block_max_dist hx hh
  obtain ⟨z₁,z₂⟩ := grid_block_max_dist hx (Grid.validStart_zero x k)
  rw [abs_le] at h₁ h₂ z₁ z₂
  constructor <;> rw [abs_le] <;> omega

theorem Grid.validStart_mono {x : ℝ} {a b h : ℕ} (hab : a ≤ b) (hh : Grid.ValidStart x b h) :
    Grid.ValidStart x a h := by
  obtain ⟨m,c,hc,rfl⟩ := hh
  refine ⟨m,fun i => if b ≤ i then c i else 0, fun i => ?_, ?_⟩
  · dsimp only
    split <;> simp [hc]
  · simp only [ite_mul, zero_mul, ← sum_filter]
    congr 1
    ext i
    simp
    omega

end OMA.P_arxiv_2503_11734.QuadraticCF
end

-- ==================== PartB10_Spread ====================
section
namespace OMA.P_arxiv_2503_11734.QuadraticCF.Spread

def segment (f : ℕ → ℤ) (h n : ℕ) : List ℤ :=
  (List.range n).map (fun i => f (h+i))

theorem neg_segment (f : ℕ → ℤ) (h n : ℕ) :
    negWord (segment f h n) = segment (fun i => -f i) h n := by
  simp [segment, negWord, List.map_map, Function.comp_def]

theorem sum_neg_segment (f : ℕ → ℤ) (h n : ℕ) :
    (segment (fun i => -f i) h n).sum = -(segment f h n).sum := by
  rw [← neg_segment]
  generalize segment f h n = l
  induction l with
  | nil => simp [negWord]
  | cons a l ih =>
    change -a + (negWord l).sum = -(a + l.sum)
    rw [ih]
    omega

theorem segment_append (f : ℕ → ℤ) (h n m : ℕ) :
    segment f h (n+m) = segment f h n ++ segment f (h+n) m := by
  simp [segment, List.range_add, List.map_map, Function.comp_def, Nat.add_assoc]

theorem segment_ne_nil (f : ℕ → ℤ) (h : ℕ) {n : ℕ} (hn : 0 < n) :
    segment f h n ≠ [] := by simp [segment, hn.ne']

private theorem peak_segment_mono (f : ℕ → ℤ) (h : ℕ) {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m) :
    maxPref (segment f h n) ≤ maxPref (segment f h m) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [segment_append]
  exact maxPref_le_append _ (segment_ne_nil _ _ hn)

theorem aligned_single {x : ℝ} {k d : ℕ} (hd : d ≤ digit x k) :
    Grid.ValidStart x k (d * denom x k) := by
  refine ⟨k+1, fun i => if i = k then d else 0, fun i => ?_, ?_⟩
  · by_cases hi : i = k <;> simp_all
  · simp

private theorem next_length {x : ℝ} (hx : Irrational x) (k : ℕ) :
    denom x (k+1) ≤ (digit x k + 1) * denom x k := by
  cases k with
  | zero => simp [denom]
  | succ k =>
    rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add_left (denom_mono hx k) _

private theorem many_peak {f : ℕ → ℤ} {q a : ℕ} (hq : 0 < q) {C E : ℕ}
    (ht : ∀ t ≤ a, (segment f (t*q) q).sum ≤ (C : ℤ))
    (hm : ∀ t ≤ a, maxPref (segment f (t*q) q) ≤ maxPref (segment f 0 q) + (E : ℤ)) :
    maxPref (segment f 0 ((a+1)*q)) ≤ maxPref (segment f 0 q) + E + (a : ℤ)*C := by
  have aux (t : ℕ) (ht' : t ≤ a) :
      (segment f 0 ((t+1)*q)).sum ≤ ((t : ℤ)+1)*C ∧
        maxPref (segment f 0 ((t+1)*q)) ≤ maxPref (segment f 0 q) + E + (t : ℤ)*C := by
    induction t with
    | zero =>
      simpa using And.intro (ht 0 (Nat.zero_le _)) (hm 0 (Nat.zero_le _))
    | succ t ih =>
      obtain ⟨hs,hp⟩ := ih (by omega)
      have hlen : 0 < (t+1)*q := Nat.mul_pos (by omega) hq
      rw [Nat.succ_mul (t+1), segment_append, Nat.zero_add, List.sum_append,
        maxPref_append (segment_ne_nil _ _ hlen) (segment_ne_nil _ _ hq)]
      constructor
      · push_cast
        linarith only [hs, ht (t+1) ht']
      · rw [max_le_iff]
        push_cast
        constructor
        · nlinarith only [hp, Nat.cast_nonneg (α := ℤ) C]
        · linarith only [hs, hm (t+1) ht']
  exact (aux a le_rfl).2

private theorem adjacent {x : ℝ} (hx : Irrational x) {f : ℕ → ℤ} {M C E : ℕ}
    (hd : ∀ i, digit x i ≤ M)
    (ht : ∀ k h, Grid.ValidStart x k h → |(segment f h (denom x k)).sum| ≤ (C : ℤ))
    (hm : ∀ k h, Grid.ValidStart x k h →
      |maxPref (segment f h (denom x k)) - maxPref (segment f 0 (denom x k))| ≤ (E : ℤ))
    (k : ℕ) :
    |maxPref (segment f 0 (denom x (k+1))) - maxPref (segment f 0 (denom x k))| ≤
      (E : ℤ) + (M : ℤ)*C := by
  have hlow := peak_segment_mono f 0 (denom_pos hx k) (denom_mono hx k)
  rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
  have hhigh := peak_segment_mono f 0 (denom_pos hx (k+1)) (next_length hx k)
  have hblock := many_peak (q := denom x k) (a := digit x k) (C := C) (E := E)
    (denom_pos hx k) (fun d hd' => (le_abs_self _).trans (ht k _ (aligned_single hd')))
    (fun d hd' => by have h := abs_le.mp (hm k _ (aligned_single hd')); omega)
  have hle : (digit x k : ℤ) * C ≤ (M : ℤ)*C := by gcongr; exact_mod_cast hd k
  linarith

theorem compare_aligned {x : ℝ} (hx : Irrational x) {f : ℕ → ℤ} {M C E : ℕ}
    (hd : ∀ i, digit x i ≤ M)
    (ht : ∀ k h, Grid.ValidStart x k h → |(segment f h (denom x k)).sum| ≤ (C : ℤ))
    (hm : ∀ k h, Grid.ValidStart x k h →
      |maxPref (segment f h (denom x k)) - maxPref (segment f 0 (denom x k))| ≤ (E : ℤ))
    {k j j' h h' : ℕ} (hj : j = k ∨ j+1 = k) (hj' : j' = k ∨ j'+1 = k)
    (hh : Grid.ValidStart x k h) (hh' : Grid.ValidStart x k h') :
    |maxPref (segment f h (denom x j)) - maxPref (segment f h' (denom x j'))| ≤
      ((3*E + M*C : ℕ) : ℤ) := by
  have h₁ := abs_le.mp (hm j h (Grid.validStart_mono (by omega) hh))
  have h₂ := abs_le.mp (hm j' h' (Grid.validStart_mono (by omega) hh'))
  have h₃ : |maxPref (segment f 0 (denom x j)) - maxPref (segment f 0 (denom x j'))|
      ≤ (E : ℤ) + (M : ℤ)*C := by
    by_cases he : j = j'
    · simp [he]
      positivity
    rcases (show j+1 = j' ∨ j'+1 = j by omega) with rfl | rfl
    · rw [abs_sub_comm]
      exact adjacent hx hd ht hm j
    · exact adjacent hx hd ht hm j'
  have := abs_le.mp h₃
  push_cast
  apply abs_le.mpr
  omega

end OMA.P_arxiv_2503_11734.QuadraticCF.Spread
end

-- ==================== PartB2_QuadraticEquation ====================
section
namespace OMA.P_arxiv_2503_11734.QuadraticCF

open Polynomial

theorem integer_equation {x : ℝ} (hd : (minpoly ℚ x).natDegree = 2) :
    ∃ a b c : ℤ, 0 < a ∧ (a : ℝ) * x ^ 2 + b * x + c = 0 := by
  let p := minpoly ℚ x
  change p.natDegree = 2 at hd
  have hp : p ≠ 0 := by
    intro hz
    simp [hz] at hd
  have hc : p.coeff 2 = 1 := by
    rw [← hd]
    exact (minpoly.monic (minpoly.ne_zero_iff.mp hp)).coeff_natDegree
  have he := minpoly.aeval ℚ x
  change p.eval₂ (algebraMap ℚ ℝ) x = 0 at he
  rw [eval₂_eq_sum_range' _ (n := 3) (by omega : p.natDegree < 3)] at he
  simp [Finset.sum_range_succ, hc] at he
  let b := p.coeff 1
  let c := p.coeff 0
  change (c : ℝ) + (b : ℝ) * x + x ^ 2 = 0 at he
  refine ⟨(b.den : ℤ) * c.den, b.num * c.den, c.num * b.den, by positivity, ?_⟩
  have hb : (0 : ℝ) < b.den := by exact_mod_cast b.den_pos
  have hc' : (0 : ℝ) < c.den := by exact_mod_cast c.den_pos
  rw [Rat.cast_def c, Rat.cast_def b] at he
  field_simp at he
  push_cast
  linarith only [he]

theorem fract_integer_equation {x : ℝ} (hd : (minpoly ℚ x).natDegree = 2) :
    ∃ a b c : ℤ, 0 < a ∧
      (a : ℝ) * (Int.fract x) ^ 2 + b * Int.fract x + c = 0 := by
  obtain ⟨a,b,c,ha,he⟩ := integer_equation hd
  refine ⟨a, 2*a*⌊x⌋+b, a*⌊x⌋^2+b*⌊x⌋+c, ha, ?_⟩
  unfold Int.fract
  push_cast
  linarith only [he]

theorem distinct_conjugate {x : ℝ} (hx : Irrational x) {a b c : ℤ} (ha : 0 < a)
    (he : (a : ℝ)*x^2 + b*x + c = 0) :
    ∃ y : ℝ, y ≠ x ∧ (a : ℝ)*y^2 + b*y + c = 0 ∧
      (b : ℝ)^2 - 4*a*c = (a*(x-y))^2 := by
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  refine ⟨-(b : ℝ)/a-x, ?_, ?_, ?_⟩
  · intro eq
    apply (irrational_iff_ne_rational x).mp hx (-b) (2*a) (by omega)
    push_cast
    apply (eq_div_iff (by positivity : (2 : ℝ)*a ≠ 0)).2
    field_simp at eq
    linarith
  · field_simp
    linear_combination (a : ℝ) * he
  · field_simp
    ring_nf at *
    nlinarith only [congrArg (fun r : ℝ => -4 * a * r) he]

end OMA.P_arxiv_2503_11734.QuadraticCF
end

-- ==================== PartB3_Errors ====================
section
namespace OMA.P_arxiv_2503_11734.QuadraticCF

noncomputable def P (x : ℝ) : ℕ → ℤ
  | 0 => 1
  | n+1 => numer x n

noncomputable def Q (x : ℝ) : ℕ → ℤ
  | 0 => 0
  | n+1 => denom x n

theorem P_rec (x : ℝ) (n : ℕ) :
    P x (n+2) = digit x n * P x (n+1) + P x n := by
  cases n <;> simp [P, numer]

theorem Q_rec (x : ℝ) (n : ℕ) :
    Q x (n+2) = digit x n * Q x (n+1) + Q x n := by
  cases n <;> simp [Q, denom]

theorem Q_nonneg (x : ℝ) (n : ℕ) : 0 ≤ Q x n := by
  cases n <;> simp [Q]

noncomputable def err (x : ℝ) (n : ℕ) : ℝ := Q x n * Int.fract x - P x n

theorem err_rec (x : ℝ) (n : ℕ) : err x (n+2) = digit x n * err x (n+1) + err x n := by
  simp only [err, Q_rec, P_rec, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  ring

theorem tail_recip {x : ℝ} (hx : Irrational x) (n : ℕ) :
    (tail x n - digit x n) * tail x (n+1) = 1 := by
  change _ * (Int.fract (tail x n))⁻¹ = 1
  rw [← Int.cast_natCast (digit x n) (R := ℝ), digit_eq_floor hx]
  exact mul_inv_cancel₀ (fract_pos (tail_irr hx n)).ne'

theorem err_tail {x : ℝ} (hx : Irrational x) (n : ℕ) :
    err x (n+1) * tail x n = -err x n := by
  induction n with
  | zero =>
    simpa [err, Q, P, denom, numer, tail, gauss] using mul_inv_cancel₀ (fract_pos hx).ne'
  | succ n ih =>
    rw [err_rec]
    have h := tail_recip hx n
    linear_combination (tail x (n+1)) * ih - err x (n+1) * h

theorem frame_det (x : ℝ) (n : ℕ) :
    P x n * Q x (n+1) - Q x n * P x (n+1) = (-1 : ℤ)^n := by
  induction n with
  | zero => simp [P,Q,denom,numer]
  | succ n ih =>
    rw [Q_rec, P_rec, pow_succ, ← ih]
    ring

theorem err_det (x : ℝ) (n : ℕ) :
    err x (n+1) * Q x n - err x n * Q x (n+1) = (-1 : ℝ)^n := by
  have h : ((P x n * Q x (n+1) - Q x n * P x (n+1) : ℤ) : ℝ) =
      (((-1 : ℤ)^n : ℤ) : ℝ) := congrArg Int.cast (frame_det x n)
  push_cast at h
  simp only [err]
  linarith only [h]

theorem err_abs_bound {x : ℝ} (hx : Irrational x) (n : ℕ) :
    |err x n| * (Q x (n+1) : ℝ) ≤ 1 ∧ |err x (n+1)| ≤ |err x n| := by
  have hz := tail_gt_one hx n
  have he := err_tail hx n
  have hab : |err x n| = |err x (n+1)| * tail x n := by
    simpa only [abs_mul, abs_of_pos (by linarith : 0 < tail x n), abs_neg] using
      (congrArg abs he).symm
  have hq : (0 : ℝ) ≤ Q x n := by exact_mod_cast Q_nonneg x n
  have hq' : (0 : ℝ) ≤ Q x (n+1) := by exact_mod_cast Q_nonneg x (n+1)
  have heq : err x n = -(err x (n+1)*tail x n) := by linarith only [he]
  have hid := err_det x n
  rw [heq] at hid
  have hf : err x (n+1) * (Q x n + tail x n * Q x (n+1)) = (-1 : ℝ)^n := by
    linarith only [hid]
  have hpos : 0 ≤ (Q x n : ℝ) + tail x n * Q x (n+1) := by positivity
  have habs := congrArg abs hf
  rw [abs_mul, abs_of_nonneg hpos, abs_pow] at habs
  norm_num at habs
  constructor
  · rw [hab]
    nlinarith only [habs, mul_nonneg (abs_nonneg (err x (n+1))) hq]
  · rw [hab]
    nlinarith only [mul_nonneg (abs_nonneg (err x (n+1))) (sub_nonneg.mpr hz.le)]

theorem err_unit {x : ℝ} (hx : Irrational x) (n : ℕ) : |err x n| ≤ 1 := by
  induction n with
  | zero => simp [err, P, Q]
  | succ n ih => exact (err_abs_bound hx n).2.trans ih

theorem err_same {x : ℝ} (hx : Irrational x) (n : ℕ) :
    |err x n| * (Q x n : ℝ) ≤ 1 := by
  cases n with
  | zero => simp [Q]
  | succ n =>
    have h := err_abs_bound hx n
    have hq : (0 : ℝ) ≤ Q x (n+1) := by exact_mod_cast Q_nonneg x (n+1)
    exact (mul_le_mul_of_nonneg_right h.2 hq).trans h.1

end OMA.P_arxiv_2503_11734.QuadraticCF
end

-- ==================== PartB4_Lagrange ====================
section
namespace OMA.P_arxiv_2503_11734.QuadraticCF

def form (a b c p q : ℤ) := a*p^2 + b*p*q + c*q^2

def middle (a b c p q r s : ℤ) :=
  2*a*p*r + b*(p*s+r*q) + 2*c*q*s

theorem form_discr (a b c p q r s : ℤ) :
    middle a b c p q r s ^ 2 - 4 * form a b c p q * form a b c r s =
      (b^2 - 4*a*c) * (p*s-q*r)^2 := by unfold middle form; ring

theorem bounded_form {x : ℝ} (hx : Irrational x) {a b c : ℤ}
    (he : (a : ℝ)*(Int.fract x)^2 + b*Int.fract x+c = 0) (n : ℕ) :
    |(form a b c (P x n) (Q x n) : ℝ)| ≤ |(a : ℝ)| + |2*a*Int.fract x + b| := by
  have hh : (form a b c (P x n) (Q x n) : ℝ) =
      a * (err x n)^2 - (2*a*Int.fract x+b)*(err x n * Q x n) := by
    unfold form err
    push_cast
    linear_combination ((Q x n : ℝ)^2) * he
  rw [hh]
  rw [sub_eq_add_neg]
  apply (abs_add_le ..).trans
  rw [abs_neg]
  rw [abs_mul, abs_pow, abs_mul, abs_mul, abs_of_nonneg (by exact_mod_cast Q_nonneg x n : (0 : ℝ) ≤ Q x n)]
  have he1 := err_unit hx n
  have he2 := err_same hx n
  apply add_le_add
  · exact mul_le_of_le_one_right (abs_nonneg _) (by nlinarith [abs_nonneg (err x n)])
  · exact mul_le_of_le_one_right (abs_nonneg _) he2

theorem tail_equation {x : ℝ} (hx : Irrational x) {a b c : ℤ}
    (he : (a : ℝ)*(Int.fract x)^2 + b*Int.fract x+c = 0) (n : ℕ) :
    (form a b c (P x (n+1)) (Q x (n+1)) : ℝ) * (tail x n)^2 +
      (middle a b c (P x n) (Q x n) (P x (n+1)) (Q x (n+1)) : ℝ) * tail x n +
      form a b c (P x n) (Q x n) = 0 := by
  have h := err_tail hx n
  unfold err at h
  let z := tail x n
  let p : ℝ := P x n + P x (n+1) * z
  let q : ℝ := Q x n + Q x (n+1) * z
  have hpq : p = q * Int.fract x := by dsimp [p,q,z]; linarith only [h]
  have hr : (a : ℝ)*p^2+b*p*q+c*q^2=0 := by rw [hpq]; linear_combination q^2 * he
  unfold form middle
  dsimp [p,q,z] at hr
  push_cast
  linarith only [hr]

theorem quadratic_roots_finite (a b c : ℤ) :
    Set.Finite {z : ℝ | (a ≠ 0 ∨ b ≠ 0) ∧ (a : ℝ)*z^2+b*z+c = 0} := by
  open Polynomial in
  let p : ℝ[X] := C (a : ℝ) * X^2 + C (b : ℝ) * X + C (c : ℝ)
  by_cases hab : a ≠ 0 ∨ b ≠ 0
  · have hp : p ≠ 0 := by
      intro hz
      have h0 := congrArg (fun f : Polynomial ℝ => f.eval 0) hz
      have h1 := congrArg (fun f : Polynomial ℝ => f.eval 1) hz
      have hn := congrArg (fun f : Polynomial ℝ => f.eval (-1)) hz
      norm_num [p] at h0 h1 hn
      subst c
      simp only [Int.cast_zero, add_zero] at h1 hn
      rcases hab with ha | hb
      · exact ha (by exact_mod_cast (show (a : ℝ) = 0 by linarith))
      · exact hb (by exact_mod_cast (show (b : ℝ) = 0 by linarith))
    apply (Polynomial.finite_setOfPred_isRoot hp).subset
    intro z hz
    simpa [p, Polynomial.IsRoot] using hz.2
  · simp [hab]

theorem tail_finite {x : ℝ} (hx : Irrational x) (hd : (minpoly ℚ x).natDegree = 2) :
    (Set.range (tail x)).Finite := by
  obtain ⟨a,b,c,ha,he⟩ := fract_integer_equation hd
  obtain ⟨y,hy,_,hdisc⟩ := distinct_conjugate (fract_irr hx) ha he
  have hdpos : 0 < b^2-4*a*c := by
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    have h : (0 : ℝ) < (b : ℝ)^2-4*a*c := hdisc ▸ sq_pos_of_ne_zero
      (mul_ne_zero ha' (sub_ne_zero.mpr (Ne.symm hy)))
    exact_mod_cast h
  obtain ⟨M,hM⟩ := exists_int_gt (|(a : ℝ)| + |2*a*Int.fract x + b|)
  let F (i : ℕ) := form a b c (P x i) (Q x i)
  let G (i : ℕ) := middle a b c (P x i) (Q x i) (P x (i+1)) (Q x (i+1))
  have hF (i : ℕ) : |F i| ≤ M := by
    have h := (bounded_form hx he i).trans hM.le
    exact_mod_cast h
  have hG (i : ℕ) : G i ^ 2 - 4 * F i * F (i+1) = b^2-4*a*c := by
    have h := form_discr a b c (P x i) (Q x i) (P x (i+1)) (Q x (i+1))
    rw [frame_det, ← pow_mul, Nat.mul_comm, pow_mul] at h
    simpa using h
  let N := |b^2-4*a*c| + 4*M^2 + 1
  have hGb (i : ℕ) : |G i| ≤ N := by
    have hm := mul_le_mul (hF i) (hF (i+1)) (abs_nonneg _) ((abs_nonneg _).trans (hF i))
    rw [← abs_mul] at hm
    have hle := (le_abs_self (F i*F (i+1))).trans hm
    have hdle := le_abs_self (b^2-4*a*c)
    have hsq := hG i
    have hG2 : |G i| ≤ |G i|^2 := by
      have h := Int.mul_nonneg (a := |G i|) (b := |G i|-1)
      by_cases h0 : |G i| = 0
      · simp [h0]
      · nlinarith [h (abs_nonneg _) (by have := abs_nonneg (G i); omega)]
    dsimp [N]
    rw [sq_abs] at hG2
    nlinarith
  let I := Set.Icc (-M) M
  let J := Set.Icc (-N) N
  let R (u v w : ℤ) := {z : ℝ | (u ≠ 0 ∨ v ≠ 0) ∧ (u : ℝ)*z^2+v*z+w = 0}
  have hfinite : (⋃ u ∈ I, ⋃ v ∈ J, ⋃ w ∈ I, R u v w).Finite :=
    (Set.finite_Icc _ _).biUnion fun u _ => (Set.finite_Icc _ _).biUnion fun v _ =>
      (Set.finite_Icc _ _).biUnion fun w _ => quadratic_roots_finite u v w
  apply hfinite.subset
  rintro _ ⟨i,rfl⟩
  simp only [Set.mem_iUnion, exists_prop]
  refine ⟨F (i+1), abs_le.mp (hF _), G i, abs_le.mp (hGb _), F i, abs_le.mp (hF _), ?_, tail_equation hx he i⟩
  by_contra! h
  have hg := hG i
  simp [h.1,h.2] at hg
  omega

theorem tail_repeats {x : ℝ} (hx : Irrational x) (hd : (minpoly ℚ x).natDegree = 2) :
    ∃ i d : ℕ, 0 < d ∧ ∀ n : ℕ, tail x (i+n+d) = tail x (i+n) := by
  let _ : Finite (Set.range (tail x)) := (tail_finite hx hd).to_subtype
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite (Set.rangeFactorization (tail x))
  have he' : tail x i = tail x j := congrArg Subtype.val he
  have aux {a b : ℕ} (hlt : a < b) (heq : tail x a = tail x b) :
      ∃ i d : ℕ, 0 < d ∧ ∀ n : ℕ, tail x (i+n+d) = tail x (i+n) := by
    refine ⟨a,b-a,by omega,?_⟩
    intro n
    suffices h : tail x (b+n) = tail x (a+n) by convert h using 2; omega
    induction n with
    | zero => exact heq.symm
    | succ n ih => exact congrArg gauss ih
  rcases lt_or_gt_of_ne hij with h | h
  · exact aux h he'
  · exact aux h he'.symm

theorem digit_repeats {x : ℝ} (hx : Irrational x) (hd : (minpoly ℚ x).natDegree = 2) :
    ∃ i d : ℕ, 0 < d ∧ ∀ n : ℕ, digit x (i+n+d) = digit x (i+n) := by
  obtain ⟨i,d,hp,he⟩ := tail_repeats hx hd
  exact ⟨i,d,hp,fun n => congrArg Nat.floor (he n)⟩

theorem digit_bounded {x : ℝ} (hx : Irrational x) (hd : (minpoly ℚ x).natDegree = 2) :
    ∃ B : ℕ, ∀ i, digit x i ≤ B := by
  have hf := (tail_finite hx hd).image (fun z : ℝ => ⌊z⌋₊)
  obtain ⟨B,hB⟩ := hf.bddAbove
  exact ⟨B, fun i => hB ⟨tail x i, ⟨i,rfl⟩, rfl⟩⟩

end OMA.P_arxiv_2503_11734.QuadraticCF
end

-- ==================== PartB5T_Sums ====================
section
namespace OMA.P_arxiv_2503_11734.QuadraticCF

namespace Threshold

noncomputable def fits (z : ℝ) : List ℕ → Prop
  | [] => True
  | d :: ds => d ≤ ⌊z⌋₊ ∧ fits (gauss z) ds

theorem fits_iff (x : ℝ) (i : ℕ) (w : List ℕ) :
    fits (tail x i) w ↔ ∀ k : Fin w.length, w.get k ≤ digit x (i + k.val) := by
  induction w generalizing i with
  | nil => simp [fits]
  | cons d w ih =>
    change (d ≤ digit x i ∧ fits (tail x (i+1)) w) ↔ ∀ k : Fin (w.length+1), (d::w).get k ≤ digit x (i+k.val)
    rw [ih, Fin.forall_fin_succ]
    simp [Nat.add_comm, Nat.add_left_comm]

theorem fits_append (x : ℝ) (i : ℕ) (u v : List ℕ) :
    fits (tail x i) (u ++ v) ↔ fits (tail x i) u ∧ fits (tail x (i+u.length)) v := by
  induction u generalizing i with
  | nil => simp [fits]
  | cons d u ih =>
    change (_ ∧ fits (tail x (i+1)) (u ++ v)) ↔ (_ ∧ fits (tail x (i+1)) u) ∧ _
    rw [ih]
    simp [and_assoc, Nat.add_comm, Nat.add_left_comm]

def weighted {R : Type} [Semiring R] (f : ℕ → R) (i : ℕ) : List ℕ → R
  | [] => 0
  | d :: ds => d * f i + weighted f (i+1) ds

theorem weighted_append {R : Type} [Semiring R] (f : ℕ → R) (i : ℕ) (u v : List ℕ) :
    weighted f i (u ++ v) = weighted f i u + weighted f (i+u.length) v := by
  induction u generalizing i with
  | nil => simp [weighted]
  | cons d u ih =>
    rw [List.cons_append, weighted, ih, weighted]
    simp [add_assoc, Nat.add_comm]

theorem weighted_eq_sum {R : Type} [Semiring R] (f : ℕ → R) (i : ℕ) (w : List ℕ) :
    weighted f i w = ∑ k : Fin w.length, (w.get k : R) * f (i+k.val) := by
  induction w generalizing i with
  | nil => simp [weighted]
  | cons d w ih =>
    change _ = ∑ k : Fin (w.length+1), ((d::w).get k : R) * f (i+k.val)
    rw [Fin.sum_univ_succ, weighted, ih]
    simp [Nat.add_comm, Nat.add_left_comm]

noncomputable def eSum (x : ℝ) := weighted (fun n => err x (n+1))
noncomputable def qSum (x : ℝ) := weighted (fun n => Q x (n+1))
noncomputable def pSum (x : ℝ) := weighted (fun n => P x (n+1))

theorem eSum_eq (x : ℝ) (i : ℕ) (w : List ℕ) :
    eSum x i w = qSum x i w * Int.fract x - pSum x i w := by
  induction w generalizing i with
  | nil => simp [eSum, qSum, pSum, weighted]
  | cons d w ih =>
    change (d : ℝ)*err x (i+1) + eSum x (i+1) w =
      ((d : ℤ)*Q x (i+1)+qSum x (i+1) w : ℤ)*Int.fract x -
        ((d : ℤ)*P x (i+1)+pSum x (i+1) w : ℤ)
    rw [ih]
    unfold err
    push_cast
    ring

theorem eSum_append (x : ℝ) (i : ℕ) (u v : List ℕ) :
    eSum x i (u ++ v) = eSum x i u + eSum x (i+u.length) v := weighted_append _ _ _ _

noncomputable def normalized (z : ℝ) : List ℕ → ℝ
  | [] => 0
  | d :: ds => d - normalized (gauss z) ds / gauss z

theorem normalized_spec {x : ℝ} (hx : Irrational x) (i : ℕ) (w : List ℕ) :
    eSum x i w = err x (i+1) * normalized (tail x i) w := by
  induction w generalizing i with
  | nil => simp [normalized, eSum, weighted]
  | cons d w ih =>
    change (d : ℝ)*err x (i+1) + eSum x (i+1) w =
      err x (i+1) * (d - normalized (tail x (i+1)) w / tail x (i+1))
    rw [ih]
    have h := err_tail hx (i+1)
    have hz : tail x (i+1) ≠ 0 := (tail_irr hx _).ne_zero
    field_simp
    linear_combination normalized (tail x (i+1)) w * h

theorem err_abs_step {x : ℝ} (hx : Irrational x) (i : ℕ) :
    (digit x i : ℝ) * |err x (i+1)| + |err x (i+2)| = |err x i| := by
  have ha (k : ℕ) : |err x (k+1)| * tail x k = |err x k| := by
    simpa [abs_mul, abs_of_pos (lt_trans zero_lt_one (tail_gt_one hx k))] using congrArg abs (err_tail hx k)
  have hz := tail_recip hx i
  have ht := tail_gt_one hx (i+1)
  apply (mul_left_inj' (show tail x (i+1) ≠ 0 from (tail_irr hx _).ne_zero)).mp
  linear_combination ha (i+1) + tail x (i+1) * ha i - |err x (i+1)| * hz

theorem eSum_bound {x : ℝ} (hx : Irrational x) (i : ℕ) (w : List ℕ)
    (hw : fits (tail x i) w) : |eSum x i w| ≤ |err x i| + |err x (i+1)| := by
  induction w generalizing i with
  | nil => simp [eSum, weighted]; positivity
  | cons d w ih =>
    change (d ≤ digit x i ∧ fits (tail x (i+1)) w) at hw
    change |(d : ℝ) * err x (i+1) + eSum x (i+1) w| ≤ _
    have hb := ih (i+1) hw.2
    have hd : (d : ℝ) ≤ digit x i := by exact_mod_cast hw.1
    calc
      _ ≤ |(d : ℝ)*err x (i+1)| + |eSum x (i+1) w| := abs_add_le _ _
      _ ≤ digit x i * |err x (i+1)| + (|err x (i+1)| + |err x (i+2)|) := by
        rw [abs_mul, Nat.abs_cast]
        gcongr
      _ = _ := by linarith only [err_abs_step hx i]

theorem qSum_nonneg (x : ℝ) (i : ℕ) (w : List ℕ) : 0 ≤ qSum x i w := by
  induction w generalizing i with
  | nil => exact le_refl _
  | cons d w ih =>
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (Q_nonneg _ _)) (ih _)

theorem qSum_bound {x : ℝ} (i : ℕ) (w : List ℕ) (hw : fits (tail x i) w) :
    qSum x i w + Q x i + Q x (i+1) ≤ Q x (i+w.length) + Q x (i+w.length+1) := by
  induction w generalizing i with
  | nil => simp [qSum, weighted]
  | cons d w ih =>
    change d ≤ digit x i ∧ fits (tail x (i+1)) w at hw
    have hb := ih (i+1) hw.2
    rw [Q_rec] at hb
    have hmul := mul_le_mul_of_nonneg_right (show (d : ℤ) ≤ digit x i by exact_mod_cast hw.1)
      (Q_nonneg x (i+1))
    change (d : ℤ)*Q x (i+1)+qSum x (i+1) w + Q x i + Q x (i+1) ≤ _
    simp only [List.length_cons]
    rw [show i+(w.length+1) = i+1+w.length by omega]
    linarith only [hb,hmul]

end Threshold

theorem sum_error_le {x : ℝ} (hx : Irrational x) (w : List ℕ)
    (hw : ∀ i : Fin w.length, w.get i ≤ digit x i.val) :
    |∑ i : Fin w.length, (w.get i : ℝ) * err x (i.val+1)| ≤ 1 + Int.fract x := by
  have h := Threshold.eSum_bound hx 0 w ((Threshold.fits_iff x 0 w).mpr (by simpa using hw))
  simpa [Threshold.eSum, Threshold.weighted_eq_sum, err, Q, P, denom, numer, abs_of_nonneg (Int.fract_nonneg x)] using h

end OMA.P_arxiv_2503_11734.QuadraticCF
end

-- ==================== PartB5_Cramer ====================
section
namespace OMA.P_arxiv_2503_11734.QuadraticCF

theorem Q_mono {x : ℝ} (hx : Irrational x) (i : ℕ) : Q x i ≤ Q x (i+1) := by
  cases i with
  | zero => simp [Q, denom]
  | succ i =>
    simp only [Q]
    exact_mod_cast denom_mono hx i

theorem retained_bounds {x : ℝ} (hx : Irrational x) (i : ℕ) (u v : ℤ)
    (hr : |(u : ℝ) * err x i + v * err x (i+1)| ≤ 2*(|err x i|+|err x (i+1)|))
    (hq : |u * Q x i + v * Q x (i+1)| ≤ 4 * Q x (i+1)) :
    |u| ≤ 12 ∧ |v| ≤ 12 := by
  let R : ℝ := u * err x i + v * err x (i+1)
  let H : ℝ := u * Q x i + (v : ℝ) * Q x (i+1)
  change |R| ≤ _ at hr
  have hh : |H| ≤ 4 * (Q x (i+1) : ℝ) := by dsimp [H]; exact_mod_cast hq
  have hq0 : (0 : ℝ) ≤ Q x i := by exact_mod_cast Q_nonneg x i
  have hq1 : (0 : ℝ) ≤ Q x (i+1) := by exact_mod_cast Q_nonneg x (i+1)
  have he0 := (err_abs_bound hx i).1
  have he1 := err_same hx (i+1)
  have hr1 : |R| * Q x (i+1) ≤ 4 := by
    nlinarith only [mul_le_mul_of_nonneg_right hr hq1, he0, he1]
  have hr0 : |R| * Q x i ≤ 4 :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Q_mono hx i) (abs_nonneg R)).trans hr1
  have hh0 : |H| * |err x i| ≤ 4 := by
    nlinarith only [mul_le_mul_of_nonneg_right hh (abs_nonneg (err x i)), he0]
  have hh1 : |H| * |err x (i+1)| ≤ 4 := by
    nlinarith only [mul_le_mul_of_nonneg_right hh (abs_nonneg (err x (i+1))), he1]
  have eU : (u : ℝ)*(-1 : ℝ)^i = H * err x (i+1) - R * Q x (i+1) := by
    rw [← err_det x i]
    dsimp [H,R]
    ring
  have eV : (v : ℝ)*(-1 : ℝ)^i = R * Q x i - H * err x i := by
    rw [← err_det x i]
    dsimp [H,R]
    ring
  have hab (s t : ℝ) : |s-t| ≤ |s|+|t| := by simpa [sub_eq_add_neg] using abs_add_le s (-t)
  have hu := (congrArg abs eU).le.trans (hab _ _)
  have hv := (congrArg abs eV).le.trans (hab _ _)
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_nonneg hq0,
    abs_of_nonneg hq1] at hu hv
  constructor
  · exact_mod_cast (show |(u : ℝ)| ≤ 12 by linarith)
  · exact_mod_cast (show |(v : ℝ)| ≤ 12 by linarith)

end OMA.P_arxiv_2503_11734.QuadraticCF
end

-- ==================== PartB5_Threshold ====================
section
namespace OMA.P_arxiv_2503_11734.QuadraticCF

namespace Threshold

theorem coordinates (x : ℝ) (i : ℕ) (s t : ℤ) :
    ∃ u v : ℤ, u*Q x i + v*Q x (i+1) = s ∧ u*P x i + v*P x (i+1) = t := by
  let d := P x i * Q x (i+1) - Q x i * P x (i+1)
  have hd : d^2 = 1 := by
    change (P x i * Q x (i+1) - Q x i * P x (i+1))^2 = 1
    rw [frame_det, ← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  refine ⟨d*(t*Q x (i+1)-s*P x (i+1)), d*(P x i*s-Q x i*t), ?_, ?_⟩
  · calc
      _ = d^2*s := by unfold d; ring
      _ = _ := by rw [hd,one_mul]
  · calc
      _ = d^2*t := by unfold d; ring
      _ = _ := by rw [hd,one_mul]

theorem residual_coordinates {x : ℝ} (hx : Irrational x) (j : ℤ) (w : List ℕ)
    (hw : fits (tail x 0) w) :
    ∃ u v : ℤ,
      (j : ℝ) - 2*eSum x 0 w = (u : ℝ)*err x w.length + v*err x (w.length+1) ∧
      |u * Q x w.length + v * Q x (w.length+1)| ≤ 4 * Q x (w.length+1) := by
  obtain ⟨u,v,hq,hp⟩ := coordinates x w.length (-2*qSum x 0 w) (-j-2*pSum x 0 w)
  refine ⟨u,v,?_,?_⟩
  · have hq' := congrArg (Int.cast (R := ℝ)) hq
    have hp' := congrArg (Int.cast (R := ℝ)) hp
    push_cast at hq' hp'
    rw [eSum_eq]
    unfold err
    linear_combination hp' - Int.fract x * hq'
  · have h := qSum_bound 0 w hw
    simp only [Nat.zero_add] at h
    have hm := Q_mono hx w.length
    have hpos := qSum_nonneg x 0 w
    have h0 := Q_nonneg x 0
    have h1 := Q_nonneg x 1
    rw [hq,abs_of_nonpos (by omega)]
    omega

def prefixLanguage (x : ℝ) (j : ℤ) (u v : List ℕ) : Prop :=
  fits (tail x 0) (u ++ v) ∧ (j : ℝ) ≤ 2*eSum x 0 (u ++ v)

abbrev Small := Set.Icc (-12 : ℤ) 12

abbrev Code (x : ℝ) := Option (Set.range (tail x) × Bool × (Bool ⊕ (Small × Small)))

noncomputable def decode (x : ℝ) (c : Code x) (w : List ℕ) : Prop :=
  match c with
  | none => False
  | some (z,dir,flag) =>
    fits z.1 w ∧
      match flag with
      | .inl b => b = true
      | .inr (u,v) =>
        if dir then (v.val : ℝ)-u.val*z.val ≤ 2*normalized z.val w
        else 2*normalized z.val w ≤ (v.val : ℝ)-u.val*z.val

theorem finite_languages {x : ℝ} (hx : Irrational x) (hd : (minpoly ℚ x).natDegree = 2)
    (j : ℤ) : (Set.range (prefixLanguage x j)).Finite := by
  classical
  have : Finite (Set.range (tail x)) := (tail_finite hx hd).to_subtype
  apply (Set.finite_range (decode x)).subset
  rintro _ ⟨w,rfl⟩
  by_cases hw : fits (tail x 0) w
  · obtain ⟨u,v,hrep,hq⟩ := residual_coordinates hx j w hw
    let i := w.length
    let r := (j : ℝ)-2*eSum x 0 w
    let M := 2*(|err x i|+|err x (i+1)|)
    let z : Set.range (tail x) := ⟨tail x i, i, rfl⟩
    have hL (s : List ℕ) : prefixLanguage x j w s ↔ fits z.val s ∧ r ≤ 2*eSum x i s := by
      simp only [prefixLanguage, fits_append, eSum_append, Nat.zero_add, hw, true_and]
      dsimp [r, z, i]
      exact and_congr_right (fun _ => by constructor <;> intro h <;> linarith)
    have hS (s : List ℕ) (hs : fits z.val s) : |2*eSum x i s| ≤ M := by
      rw [abs_mul]
      norm_num
      exact mul_le_mul_of_nonneg_left (eSum_bound hx i s hs) (by norm_num)
    by_cases hhi : M < r
    · refine ⟨some (z,true,Sum.inl false), ?_⟩
      funext s
      apply propext
      rw [hL]
      change (fits z.val s ∧ false = true) ↔ _
      constructor
      · simp
      · rintro ⟨hs,hh⟩
        linarith [(abs_le.mp (hS s hs)).2]
    by_cases hlo : r < -M
    · refine ⟨some (z,true,Sum.inl true), ?_⟩
      funext s
      apply propext
      rw [hL]
      change (fits z.val s ∧ true = true) ↔ _
      constructor
      · rintro ⟨hs,_⟩
        exact ⟨hs, by linarith [(abs_le.mp (hS s hs)).1]⟩
      · exact fun h => ⟨h.1,rfl⟩
    have hr : |r| ≤ M := abs_le.mpr ⟨le_of_not_gt hlo, le_of_not_gt hhi⟩
    change |(j : ℝ)-2*eSum x 0 w| ≤ _ at hr
    rw [hrep] at hr
    obtain ⟨hu,hv⟩ := retained_bounds hx i u v hr hq
    let a : Small := ⟨u, abs_le.mp hu⟩
    let b : Small := ⟨v, abs_le.mp hv⟩
    have hscaled : r = ((v : ℝ)-u*z.val)*err x (i+1) := by
      change (j : ℝ)-2*eSum x 0 w = ((v : ℝ)-u*tail x i)*err x (i+1)
      rw [hrep]
      change (u : ℝ)*err x i + v*err x (i+1) = _
      linear_combination u * err_tail hx i
    have hne : err x (i+1) ≠ 0 := by
      intro hz
      have hh := err_tail hx i
      rw [hz] at hh
      have hzero : err x i = 0 := by linarith only [hh]
      have hdet := err_det x i
      rw [hz,hzero] at hdet
      exact (pow_ne_zero i (by norm_num : (-1 : ℝ) ≠ 0)) (by simpa using hdet.symm)
    refine ⟨some (z,decide (0 < err x (i+1)),Sum.inr (a,b)), ?_⟩
    funext s
    apply propext
    rw [hL]
    change (fits z.val s ∧ (if decide (0 < err x (i+1)) then _ else _)) ↔ _
    apply and_congr_right
    intro _
    rw [hscaled, normalized_spec hx i s, mul_left_comm (2 : ℝ) (err x (i+1))]
    change (if decide (0 < err x (i+1)) then (v : ℝ) - u*z.val ≤ 2*normalized z.val s
        else 2*normalized z.val s ≤ (v : ℝ)-u*z.val) ↔
      ((v : ℝ)-u*z.val)*err x (i+1) ≤ err x (i+1)*(2*normalized z.val s)
    rw [mul_comm (err x (i+1))]
    rcases lt_or_gt_of_ne hne with hn | hp
    · simp only [hn.not_gt, decide_false, Bool.false_eq_true, if_false]
      constructor
      · exact fun h => mul_le_mul_of_nonpos_right h hn.le
      · intro h
        by_contra! hh
        exact h.not_gt (mul_lt_mul_of_neg_right hh hn)
    · simp [hp, mul_le_mul_iff_left₀ hp]
  · refine ⟨none,?_⟩
    funext s
    apply propext
    simp [prefixLanguage, fits_append, hw, decode]

end Threshold

theorem threshold_machine {x : ℝ} (hx : Irrational x) (hd : (minpoly ℚ x).natDegree = 2) (j : ℤ) :
    ∃ (S : Type) (_ : Finite S) (s : S) (t : S → ℕ → S) (accept : S → Prop),
      ∀ (w : List ℕ), (∀ i : Fin w.length, w.get i ≤ digit x i.val) →
        (accept (w.foldl t s) ↔ (j : ℝ) ≤ 2 * ∑ i : Fin w.length, (w.get i : ℝ) * err x (i.val+1)) := by
  let L : Language ℕ := {w | Threshold.fits (tail x 0) w ∧ (j : ℝ) ≤ 2*Threshold.eSum x 0 w}
  have hf : (Set.range L.leftQuotient).Finite := Threshold.finite_languages hx hd j
  refine ⟨Set.range L.leftQuotient, hf.to_subtype, L.toDFA.start, L.toDFA.step,
    fun s => s ∈ L.toDFA.accept, ?_⟩
  intro w hw
  change w ∈ L.toDFA.accepts ↔ _
  rw [Language.accepts_toDFA]
  have h := (Threshold.fits_iff x 0 w).mpr (by simpa using hw)
  change (Threshold.fits (tail x 0) w ∧ _) ↔ _
  simp [h, Threshold.eSum, Threshold.weighted_eq_sum]

end OMA.P_arxiv_2503_11734.QuadraticCF
end

-- ==================== PartB6C_FiniteColor ====================
section
namespace OMA.P_arxiv_2503_11734.QuadraticCF

theorem finite_legality_machine {x : ℝ} (hf : (Set.range (tail x)).Finite)
    (L : List ℕ → Prop) (_h0 : L []) (hsnoc : ∀ (w : List ℕ) (d : ℕ),
      L (w ++ [d]) ↔ L w ∧ d ≤ digit x w.length ∧ (d = digit x w.length → w.getLast? = some 0)) :
    ∃ (S : Type) (_ : Finite S) (s : S) (t : S → ℕ → S) (accept : S → Prop),
      ∀ (w : List ℕ), accept (w.foldl t s) ↔ L w := by
  classical
  let Ph := Set.range (tail x)
  let : Finite Ph := hf
  let next (p : Ph) : Ph := ⟨gauss p, by
    obtain ⟨n,hn⟩ := p.property
    exact ⟨n+1, congrArg gauss hn⟩⟩
  let S := Ph × Prop × Prop
  let t (s : S) (d : ℕ) : S :=
    (next s.1, d = 0, s.2.2 ∧ d ≤ ⌊(s.1 : ℝ)⌋₊ ∧ (d = ⌊(s.1 : ℝ)⌋₊ → s.2.1))
  let encode (w : List ℕ) : S :=
    (⟨tail x w.length, ⟨w.length, rfl⟩⟩, w.getLast? = some 0, L w)
  have he (w : List ℕ) : w.foldl t (encode []) = encode w := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w d ih =>
      rw [List.foldl_append, ih]
      simp only [List.foldl_cons, List.foldl_nil, encode, t, next, List.length_append,
        List.length_singleton, List.getLast?_concat, Option.some.injEq, hsnoc, digit, tail]
  exact ⟨S, inferInstance, encode [], t, fun s => s.2.2, fun w => by rw [he]⟩

noncomputable def sevenColor (h : Fin 7 → Prop) : ℤ := by
  classical
  exact if h 6 then -1 else if h 5 then 1 else if h 4 then -1 else
    if h 3 then 1 else if h 2 then -1 else if h 1 then 1 else if h 0 then -1 else 1

theorem sevenColor_range (h : Fin 7 → Prop) : sevenColor h = -1 ∨ sevenColor h = 1 := by
  unfold sevenColor
  split_ifs <;> simp

theorem sevenColor_floor {y : ℝ} (hl : -4 ≤ y) (hu : y < 4) :
    sevenColor (fun j => (((j.val : ℤ) - 3 : ℤ) : ℝ) ≤ y) =
      if Even ⌊y⌋ then 1 else -1 := by
  have hl' : -4 ≤ ⌊y⌋ := Int.le_floor.mpr (by simpa using hl)
  have hu' : ⌊y⌋ < 4 := Int.floor_lt.mpr (by simpa using hu)
  simp only [sevenColor, ← Int.le_floor]
  interval_cases h : ⌊y⌋ <;> decide

theorem int_shift_step {x y : ℝ} (n : ℕ) (p : ℤ)
    (h : (n : ℝ) * Int.fract x = y + p) :
    (if Even ⌊2 * (n : ℝ) * Int.fract x⌋ then (1 : ℤ) else -1) =
      (if Even ⌊2*y⌋ then 1 else -1) := by
  have hh : 2 * (n : ℝ) * Int.fract x = 2*y + ((2*p : ℤ) : ℝ) := by
    push_cast
    linarith only [h]
  rw [hh, Int.floor_add_intCast]
  simp [Int.even_add]

end OMA.P_arxiv_2503_11734.QuadraticCF
end

-- ==================== PartB_Helper_Greedy ====================
section
namespace OMA.P_arxiv_2503_11734.QuadraticCF

open scoped BigOperators

def LegalLSD (x : ℝ) (w : List ℕ) : Prop :=
  ∀ i : Fin w.length,
    if i.val = 0 then w.get i < digit x 0
    else w.get i ≤ digit x i.val ∧ (w.get i = digit x i.val → w[i.val - 1]? = some 0)

noncomputable def valLSD (x : ℝ) (w : List ℕ) : ℕ :=
  ∑ i : Fin w.length, w.get i * denom x i.val

theorem represents_iff_legalLSD {x : ℝ} (hx : Irrational x) (w : List ℕ) (n : ℕ) :
    represents x w n ↔ w.getLast? ≠ some 0 ∧ valLSD x w = n ∧ LegalLSD x w := by
  simp only [represents, valLSD, LegalLSD, denom_spec hx, partDen_spec hx, Option.getD_some,
    ← Nat.cast_mul, ← Nat.cast_sum, Nat.cast_inj, Nat.cast_le, Nat.cast_lt]
  congr! 3
  split <;> simp_all

@[simp] theorem legalLSD_nil (x : ℝ) : LegalLSD x [] := by simp [LegalLSD]
@[simp] theorem valLSD_nil (x : ℝ) : valLSD x [] = 0 := by simp [valLSD]

private def place (x : ℝ) (i d : ℕ) (p : Option ℕ) : Prop :=
  if i = 0 then d < digit x 0 else d ≤ digit x i ∧ (d = digit x i → p = some 0)

private theorem legal_indices (x : ℝ) (w : List ℕ) :
    LegalLSD x w ↔ ∀ i (hi : i < w.length), place x i w[i] w[i-1]? := by
  simp [LegalLSD, place, Fin.forall_iff, List.get_eq_getElem]

theorem legalLSD_snoc (x : ℝ) (w : List ℕ) (d : ℕ) :
    LegalLSD x (w ++ [d]) ↔ LegalLSD x w ∧
      (if w.length = 0 then d < digit x 0
       else d ≤ digit x w.length ∧ (d = digit x w.length → w.getLast? = some 0)) := by
  rw [legal_indices, legal_indices]
  have low (i : ℕ) (hi : i < w.length) :
      place x i ((w ++ [d])[i]'(by simp; omega)) ((w ++ [d])[i-1]?) ↔
      place x i w[i] w[i-1]? := by
    rw [List.getElem_append_left hi, List.getElem?_append_left (by omega : i-1 < w.length)]
  have top : place x w.length ((w ++ [d])[w.length]'(by simp))
      ((w ++ [d])[w.length-1]?) ↔ place x w.length d w.getLast? := by
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
    by_cases hz : w.length = 0
    · simp [place, hz]
    · rw [List.getElem?_append_left (by omega : w.length-1 < w.length), ← List.getLast?_eq_getElem?]
  constructor
  · intro h
    exact ⟨fun i hi => (low i hi).1 (h i (by simp; omega)), top.1 (h _ (by simp))⟩
  · rintro ⟨h, hd⟩ i hi
    by_cases hl : i < w.length
    · exact (low i hl).2 (h i hl)
    · have he : i = w.length := by simp at hi; omega
      subst i
      exact top.2 hd

theorem valLSD_snoc (x : ℝ) (w : List ℕ) (d : ℕ) :
    valLSD x (w ++ [d]) = valLSD x w + d * denom x w.length := by
  unfold valLSD
  have he : (w ++ [d]).length = w.length + 1 := by simp
  rw [← (finCongr he.symm).sum_comp]
  rw [Fin.sum_univ_castSucc]
  simp [List.get_eq_getElem]

theorem valLSD_lt_denom {x : ℝ} (_hx : Irrational x) {w : List ℕ} (hw : LegalLSD x w) :
    valLSD x w < denom x w.length := by
  generalize hlen : w.length = k
  induction k using Nat.strong_induction_on generalizing w with
  | h k strong =>
   cases w using List.reverseRecOn with
   | nil => simp at hlen; simp [← hlen, denom]
   | append_singleton w d =>
    obtain ⟨hl, hd⟩ := (legalLSD_snoc x w d).1 hw
    have hlow := strong w.length (by simp at hlen; omega) hl rfl
    rw [← hlen]
    rw [valLSD_snoc]
    cases w using List.reverseRecOn with
    | nil => simpa [denom] using hd
    | append_singleton v e =>
      have he := (legalLSD_snoc x v e).1 hl
      simp only [List.length_append, List.length_singleton, Nat.add_eq_zero_iff,
        Nat.one_ne_zero, and_false, if_false, List.getLast?_concat, Option.some.injEq] at hd
      simp only [List.length_append, List.length_singleton] at hlow ⊢
      change _ < digit x (v.length+1) * denom x (v.length+1) + denom x v.length
      by_cases eq : d = digit x (v.length+1)
      · have ez := hd.2 eq
        subst e
        rw [valLSD_snoc, zero_mul, add_zero, eq]
        have hv : valLSD x v < denom x v.length := by
          exact strong v.length (by simp at hlen; omega) he.1 rfl
        omega
      · have lt := lt_of_le_of_ne hd.1 eq
        have hm := Nat.mul_le_mul_right (denom x (v.length+1)) (Nat.succ_le_of_lt lt)
        rw [Nat.succ_mul] at hm
        omega

theorem valLSD_lt_prev {x : ℝ} (hx : Irrational x) {w : List ℕ} {k : ℕ}
    (hw : LegalLSD x w) (hl : w.length = k) (hk : 1 ≤ k)
    (hz : w.get ⟨k-1, by omega⟩ = 0) : valLSD x w < denom x (k-1) := by
  cases w using List.reverseRecOn with
  | nil => simp at hl; omega
  | append_singleton v d =>
    simp at hl
    subst k
    simp [List.get_eq_getElem] at hz
    subst d
    simpa [valLSD_snoc] using valLSD_lt_denom hx ((legalLSD_snoc x v 0).1 hw).1

private theorem compare_digits {x : ℝ} (hx : Irrational x) {A : ℕ} (u v : List (Fin A))
    (hl : u.length = v.length) (hu : LegalLSD x (u.reverse.map Fin.val))
    (hv : LegalLSD x (v.reverse.map Fin.val)) :
    (msdLt u v ↔ valLSD x (u.reverse.map Fin.val) < valLSD x (v.reverse.map Fin.val)) ∧
    (valLSD x (u.reverse.map Fin.val) = valLSD x (v.reverse.map Fin.val) → u = v) := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [msdLt]
  | cons a u ih =>
    cases v with
    | nil => simp at hl
    | cons b v =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      simp only [List.reverse_cons, List.map_append, List.map_singleton, legalLSD_snoc] at hu hv
      have ⟨hlt, hinj⟩ := ih v hl hu.1 hv.1
      have h₁ := valLSD_lt_denom hx hu.1
      have h₂ := valLSD_lt_denom hx hv.1
      simp only [List.length_map, List.length_reverse, hl] at h₁ h₂
      simp only [List.reverse_cons, List.map_append, List.map_singleton, valLSD_snoc,
        List.length_map, List.length_reverse, hl, msdLt, List.cons.injEq]
      rcases lt_trichotomy a b with hab | hab | hab
      · have hm := Nat.mul_le_mul_right (denom x v.length) (show a.val + 1 ≤ b.val from hab)
        rw [Nat.succ_mul] at hm
        constructor
        · exact iff_of_true (Or.inl hab) (by omega)
        · omega
      · subst b
        simpa only [lt_irrefl, true_and, false_or, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff] using And.intro hlt hinj
      · have hm := Nat.mul_le_mul_right (denom x v.length) (show b.val + 1 ≤ a.val from hab)
        rw [Nat.succ_mul] at hm
        constructor
        · exact iff_of_false (by rintro (h | ⟨h, _⟩); exact hab.not_gt h; exact hab.ne' h) (by omega)
        · omega

theorem msdLt_reverse_iff {x : ℝ} (hx : Irrational x) {A : ℕ} (u v : List (Fin A))
    (hl : u.length = v.length) (hu : LegalLSD x (u.map Fin.val))
    (hv : LegalLSD x (v.map Fin.val)) :
    msdLt u.reverse v.reverse ↔ valLSD x (u.map Fin.val) < valLSD x (v.map Fin.val) := by
  simpa using (compare_digits hx u.reverse v.reverse (by simpa) (by simpa) (by simpa)).1

theorem valLSD_injective {x : ℝ} (hx : Irrational x) {A : ℕ} (u v : List (Fin A))
    (hl : u.length = v.length) (hu : LegalLSD x (u.map Fin.val))
    (hv : LegalLSD x (v.map Fin.val)) (he : valLSD x (u.map Fin.val) = valLSD x (v.map Fin.val)) :
    u = v := by
  have h := (compare_digits hx u.reverse v.reverse (by simpa) (by simpa) (by simpa)).2 (by simpa)
  simpa using congrArg List.reverse h

private theorem greedy_aux {x : ℝ} (hx : Irrational x) {M : ℕ} (hb : ∀ i, digit x i ≤ M)
    (k n : ℕ) (hn : n < denom x k) :
    ∃ w : List (Fin (M+1)), w.length = k ∧ LegalLSD x (w.map Fin.val) ∧
      valLSD x (w.map Fin.val) = n ∧
      (0 < k → n < denom x (k-1) → w.getLast? = some 0) := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa [denom] using hn
    exact ⟨[], rfl, legalLSD_nil _, by simp [this], by omega⟩
  | succ k ih =>
    let q := denom x k
    have hq : 0 < q := denom_pos hx k
    let d := n / q
    let r := n % q
    have hr : r < q := Nat.mod_lt _ hq
    have hdec : r + d*q = n := Nat.mod_add_div' _ _
    have hd0 : k = 0 → d < digit x 0 := by
      rintro rfl
      simpa [d, q, denom] using hn
    have hds (hk : k ≠ 0) : d ≤ digit x k ∧ (d = digit x k → r < denom x (k-1)) := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      change n < digit x t.succ * q + denom x t at hn
      have hm : denom x t ≤ q := denom_mono hx t
      constructor
      · by_contra! h
        have hh := Nat.mul_le_mul_right q h
        rw [Nat.succ_mul] at hh
        omega
      · intro he
        rw [he] at hdec
        simpa using (show r < denom x t by omega)
    have hd : d ≤ M := by
      by_cases hk : k = 0
      · exact (hd0 hk).le.trans (hb 0)
      · exact (hds hk).1.trans (hb k)
    let e : Fin (M+1) := ⟨d, by omega⟩
    obtain ⟨w, hw, hl, hv, hz⟩ := ih r hr
    refine ⟨w ++ [e], by simp [hw], ?_, ?_, ?_⟩
    · simp only [List.map_append, List.map_singleton, legalLSD_snoc, List.length_map, hw]
      refine ⟨hl, ?_⟩
      split_ifs with hk
      · exact hd0 hk
      · refine ⟨(hds hk).1, fun he => ?_⟩
        simp [List.getLast?_map, hz (by omega) ((hds hk).2 he)]
    · simpa [valLSD_snoc, hw, hv, e, q] using hdec
    · intro _ h
      have hd' : d = 0 := Nat.div_eq_of_lt (by simpa [q] using h)
      simp [e, hd']

theorem greedy_coverage {x : ℝ} (hx : Irrational x) {M : ℕ} (hb : ∀ i, digit x i ≤ M)
    (k n : ℕ) (hn : n < denom x k) :
    ∃ w : List (Fin (M+1)), w.length = k ∧ LegalLSD x (w.map Fin.val) ∧
      valLSD x (w.map Fin.val) = n := by
  obtain ⟨w, hl, hw, hv, _⟩ := greedy_aux hx hb k n hn
  exact ⟨w, hl, hw, hv⟩

theorem greedy_zero_coverage {x : ℝ} (hx : Irrational x) {M : ℕ} (hb : ∀ i, digit x i ≤ M)
    (k n : ℕ) (hk : 1 ≤ k) (hn : n < denom x (k-1)) :
    ∃ (w : List (Fin (M+1))) (hl : w.length = k), LegalLSD x (w.map Fin.val) ∧
      valLSD x (w.map Fin.val) = n ∧ w.get ⟨k-1, by omega⟩ = 0 := by
  have hm := denom_mono hx (k-1)
  have he : k-1+1 = k := by omega
  rw [he] at hm
  obtain ⟨w, hl, hw, hv, hz⟩ := greedy_aux hx hb k n (hn.trans_le hm)
  refine ⟨w, hl, hw, hv, ?_⟩
  have h := hz hk hn
  rwa [List.getLast?_eq_getElem?, hl, List.getElem?_eq_getElem (by omega), Option.some.injEq] at h

theorem canonical_coverage {x : ℝ} (hx : Irrational x) {M : ℕ} (hb : ∀ i, digit x i ≤ M)
    (n : ℕ) : ∃ w : List (Fin (M+1)), represents x (w.map Fin.val) n := by
  have grow (t : ℕ) : t < denom x (2*t) := by
    induction t with
    | zero => simp [denom]
    | succ t ih =>
      rw [Nat.mul_succ]
      have := denom_growth hx (2*t)
      omega
  obtain ⟨w, hlen, hw, hv⟩ := greedy_coverage hx hb _ _ (grow n)
  clear hlen
  induction w using List.reverseRecOn with
  | nil => exact ⟨[], (represents_iff_legalLSD hx _ _).2 ⟨by simp, hv, hw⟩⟩
  | append_singleton w d ih =>
    by_cases hz : d.val = 0
    · apply ih
      · exact ((legalLSD_snoc _ _ _).1 (by simpa using hw)).1
      · simpa [valLSD_snoc, hz] using hv
    · exact ⟨_, (represents_iff_legalLSD hx _ _).2 ⟨by simpa using (show d ≠ 0 from fun h => hz (by simp [h])), hv, hw⟩⟩

end OMA.P_arxiv_2503_11734.QuadraticCF
end

-- ==================== PartB6C_Combine ====================
section
namespace OMA.P_arxiv_2503_11734.QuadraticCF

open scoped Classical

theorem error_sum_shift (x : ℝ) (w : List ℕ) :
    ∃ p : ℤ, (valLSD x w : ℝ) * Int.fract x =
        (∑ i : Fin w.length, (w.get i : ℝ) * err x (i.val+1)) + p := by
  refine ⟨∑ i : Fin w.length, (w.get i : ℤ) * P x (i.val+1), ?_⟩
  simp only [valLSD, Nat.cast_sum, Nat.cast_mul, Int.cast_sum, Int.cast_mul,
    Int.cast_natCast, Finset.sum_mul, ← Finset.sum_add_distrib, err, Q]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem combine_step_machines {x : ℝ} (A : ℕ)
    (hleg : ∃ (S : Type) (_ : Finite S) (s : S) (t : S → Fin A → S) (accept : S → Prop),
      ∀ w : List (Fin A), accept (w.foldl t s) ↔ LegalLSD x (w.map Fin.val))
    (hth : ∀ j : Fin 7, ∃ (S : Type) (_ : Finite S) (s : S) (t : S → ℕ → S) (accept : S → Prop),
      ∀ (w : List ℕ), LegalLSD x w →
        (accept (w.foldl t s) ↔ (((j.val : ℤ) - 3 : ℤ) : ℝ) ≤
          2 * ∑ i : Fin w.length, (w.get i : ℝ) * err x (i.val+1)))
    (hb : ∀ (w : List ℕ), LegalLSD x w →
      |∑ i : Fin w.length, (w.get i : ℝ) * err x (i.val+1)| < 2) :
    ∃ (S : Type) (_ : Finite S) (s : S) (t : S → Fin A → S) (color : S → ℤ),
      (∀ s, color s = -1 ∨ color s = 0 ∨ color s = 1) ∧
      ∀ (w : List (Fin A)), color (w.foldl t s) =
        if LegalLSD x (w.map Fin.val) then stepSign x (valLSD x (w.map Fin.val)) else 0 := by
  classical
  obtain ⟨L, hL, l, u, legal, hlegal⟩ := hleg
  choose T hT s t check ht using hth
  let : Finite L := hL
  let : ∀ j : Fin 7, Finite (T j) := hT
  let S := L × ((j : Fin 7) → T j)
  let start : S := (l, s)
  let step (q : S) (d : Fin A) : S := (u q.1 d, fun j => t j (q.2 j) d.val)
  let color (q : S) : ℤ := if legal q.1 then sevenColor (fun j => check j (q.2 j)) else 0
  refine ⟨S, inferInstance, start, step, color, ?_, ?_⟩
  · intro q
    by_cases h : legal q.1
    · simp only [color, if_pos h]
      rcases sevenColor_range (fun j => check j (q.2 j)) with h | h <;> tauto
    · simp [color,h]
  · intro w
    have hfirst : w.foldl u l = (w.foldl step start).1 :=
      List.foldl_hom Prod.fst (g₁ := step) (g₂ := u) (init := start) (l := w) (fun _ _ => rfl)
    simp only [← hlegal, color, ← hfirst]
    by_cases hh : legal (w.foldl u l)
    · simp only [if_pos hh]
      have hlegal' := (hlegal w).1 hh
      let v := w.map Fin.val
      let e := ∑ i : Fin v.length, (v.get i : ℝ) * err x (i.val+1)
      have hcoord (j : Fin 7) : v.foldl (t j) (s j) = (w.foldl step start).2 j := by
        dsimp only [v]
        rw [List.foldl_map]
        exact List.foldl_hom (fun q : S => q.2 j) (g₁ := step) (g₂ := fun a (d : Fin A) => t j a d.val) (init := start) (l := w) (fun _ _ => rfl)
      have heq : (fun j => check j ((w.foldl step start).2 j)) =
          (fun j => (((j.val : ℤ) - 3 : ℤ) : ℝ) ≤ 2 * e) := by
        funext j
        rw [← hcoord]
        exact propext (ht j v hlegal')
      have hbound := abs_lt.mp (hb v hlegal')
      change -2 < e ∧ e < 2 at hbound
      obtain ⟨p,hp⟩ := error_sum_shift x v
      rw [heq, sevenColor_floor (by linarith : -4 ≤ 2*e) (by linarith : 2*e < 4)]
      exact (int_shift_step (valLSD x v) p hp).symm
    · simp only [if_neg hh]

end OMA.P_arxiv_2503_11734.QuadraticCF
end

-- ==================== PartB6_Legality ====================
section
namespace OMA.P_arxiv_2503_11734.QuadraticCF

theorem legal_digit_le {x : ℝ} {w : List ℕ} (h : LegalLSD x w)
    (i : Fin w.length) : w.get i ≤ digit x i.val := by
  have hi := h i
  by_cases hz : i.val = 0
  · rw [if_pos hz] at hi
    rw [hz]
    exact hi.le
  · rw [if_neg hz] at hi
    exact hi.1

theorem legal_machine {x : ℝ} (hx : Irrational x) (hd : (minpoly ℚ x).natDegree = 2)
    (A : ℕ) :
    ∃ (S : Type) (_ : Finite S) (s : S) (t : S → Fin A → S) (accept : S → Prop),
      ∀ w : List (Fin A), accept (w.foldl t s) ↔ LegalLSD x (w.map Fin.val) := by
  have hsnoc (w : List ℕ) (d : ℕ) :
      LegalLSD x (w ++ [d]) ↔ LegalLSD x w ∧ d ≤ digit x w.length ∧
        (d = digit x w.length → w.getLast? = some 0) := by
    rw [legalLSD_snoc]
    by_cases hw : w.length = 0
    · have hnil := List.length_eq_zero_iff.mp hw
      subst w
      simp only [List.length_nil, if_true, List.getLast?_nil, reduceCtorEq, imp_false]
      exact and_congr_right fun _ => lt_iff_le_and_ne
    · rw [if_neg hw]
  obtain ⟨S,hS,s,t,a,h⟩ :=
    finite_legality_machine (tail_finite hx hd) (LegalLSD x) (legalLSD_nil x) hsnoc
  exact ⟨S, hS, s, fun z d => t z d.val, a, fun w => by simpa only [List.foldl_map] using h (w.map Fin.val)⟩

end OMA.P_arxiv_2503_11734.QuadraticCF
end

-- ==================== PartB6_Color ====================
section
namespace OMA.P_arxiv_2503_11734.QuadraticCF

open scoped Classical

theorem exists_step_machine {x : ℝ} (hx : Irrational x) (hd : (minpoly ℚ x).natDegree = 2)
    (A : ℕ) :
    ∃ (S : Type) (_ : Finite S) (s : S) (t : S → Fin A → S) (color : S → ℤ),
      (∀ s, color s = -1 ∨ color s = 0 ∨ color s = 1) ∧
      ∀ (w : List (Fin A)), color (w.foldl t s) =
        if LegalLSD x (w.map Fin.val) then stepSign x (valLSD x (w.map Fin.val)) else 0 := by
  apply combine_step_machines A (legal_machine hx hd A)
  · intro j
    obtain ⟨S,hS,s,t,accept,hspec⟩ := threshold_machine hx hd ((j.val : ℤ)-3)
    exact ⟨S,hS,s,t,accept,fun w hw => hspec w (legal_digit_le hw)⟩
  · intro w hw
    exact (sum_error_le hx w (legal_digit_le hw)).trans_lt (by linarith [Int.fract_lt_one x])

end OMA.P_arxiv_2503_11734.QuadraticCF
end

-- ==================== PartB7_Reversal ====================
section
namespace OMA.P_arxiv_2503_11734.QuadraticCF

/-- A word read from its other end acts on every possible initial state. -/
private def reverseAction {S α : Type*} (step : S → α → S) (w : List α) (s : S) : S :=
  w.reverse.foldl step s

private theorem reverseAction_snoc {S α : Type*} (step : S → α → S)
    (w : List α) (d : α) :
    reverseAction step (w ++ [d]) = fun s => reverseAction step w (step s d) := by
  funext s
  simp [reverseAction]

/-- Index the transformations induced by reversed words. Right extension of an access
word precomposes its transformation with the transition of the new digit. -/
theorem exists_reversed_machine {A : ℕ} {S : Type*} [Finite S]
    (s₀ : S) (step : S → Fin A → S) (color : S → ℤ)
    (hc : ∀ s, color s = -1 ∨ color s = 0 ∨ color s = 1) :
    ∃ (Q : ℕ) (D : ColoredMachine A Q),
      (∀ w : List (Fin A), D.color (runMSD D D.start w) =
        color (w.reverse.foldl step s₀)) ∧
      ∀ s : Fin Q, ∃ u, runMSD D D.start u = s := by
  classical
  let T := Set.range (reverseAction step)
  let point (u : List (Fin A)) : T := ⟨reverseAction step u, u, rfl⟩
  let next (t : T) (d : Fin A) : T := ⟨fun s => t.val (step s d), by
    obtain ⟨u,hu⟩ := t.property
    exact ⟨u ++ [d], by rw [reverseAction_snoc, hu]⟩⟩
  let _ : Fintype T := Fintype.ofFinite T
  let e := Fintype.equivFin T
  let D : ColoredMachine A (Fintype.card T) := {
    start := e (point [])
    step := fun s d => e (next (e.symm s) d)
    color := fun s => color ((e.symm s).val s₀)
    color_mem := fun s => hc _ }
  have hnext (u : List (Fin A)) (d : Fin A) :
      D.step (e (point u)) d = e (point (u ++ [d])) := by
    change e (next (e.symm (e (point u))) d) = _
    rw [e.symm_apply_apply]
    apply congrArg e
    apply Subtype.ext
    exact (reverseAction_snoc step u d).symm
  have hrun (w u : List (Fin A)) :
      runMSD D (e (point u)) w = e (point (u ++ w)) := by
    induction w generalizing u with
    | nil => simp [runMSD]
    | cons d w ih =>
      change runMSD D (D.step (e (point u)) d) w = _
      rw [hnext, ih]
      simp
  have hstart (w : List (Fin A)) : runMSD D D.start w = e (point w) := by
    simpa only [List.nil_append] using hrun w []
  refine ⟨_, D, ?_, ?_⟩
  · intro w
    rw [hstart]
    change color ((e.symm (e (point w))).val s₀) = _
    rw [e.symm_apply_apply]
    rfl
  · intro s
    obtain ⟨u,hu⟩ := (e.symm s).property
    use u
    rw [hstart, ← e.apply_symm_apply s]
    exact congrArg e (Subtype.ext hu)

end OMA.P_arxiv_2503_11734.QuadraticCF
end

-- ==================== PartB8_RecordTransfer ====================
section
namespace OMA.P_arxiv_2503_11734.RecordTransfer

def words (A : ℕ) : ℕ → List (List (Fin A))
  | 0 => [[]]
  | k+1 => (List.finRange A).flatMap (fun d => (words A k).map (d :: ·))

theorem mem_words {A k : ℕ} (u : List (Fin A)) :
    u ∈ words A k ↔ u.length = k := by
  induction k generalizing u with
  | zero => simp [words]
  | succ k ih =>
    cases u with
    | nil => simp [words]
    | cons d v => simp [words, ih]

theorem sorted_words (A k : ℕ) : (words A k).Pairwise msdLt := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [words, List.pairwise_flatMap]
    constructor
    · intro d _
      simpa [List.pairwise_map, msdLt] using ih
    · apply (List.pairwise_lt_finRange A).imp
      intro d e h a ha b hb
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hb
      exact Or.inl h

private theorem msdLt_irrefl {A : ℕ} (v : List (Fin A)) : ¬ msdLt v v := by
  induction v with
  | nil => simp [msdLt]
  | cons d v ih => simp [msdLt, ih]

theorem nodup_words (A k : ℕ) : (words A k).Nodup := by
  change (words A k).Pairwise (· ≠ ·)
  apply (sorted_words A k).imp
  rintro v _ h rfl
  exact msdLt_irrefl v h

variable {A Q : ℕ} (D : ColoredMachine A Q)

def terminal (s : Fin Q) (w : List (Fin A)) : ℤ := D.color (runMSD D s w)

noncomputable def validWords (k : ℕ) (s : Fin Q) : List (List (Fin A)) :=
  (words A k).filter (fun v => decide (terminal D s v ≠ 0))

theorem mem_validWords {k : ℕ} {s : Fin Q} (w : List (Fin A)) :
    w ∈ validWords D k s ↔ w.length = k ∧ validMSD D s w := by
  simp only [validWords, List.mem_filter, mem_words, decide_eq_true_eq]
  rfl

theorem sorted_validWords (k : ℕ) (s : Fin Q) :
    (validWords D k s).Pairwise msdLt :=
  (sorted_words A k).filter _

theorem blockWord_eq (k : ℕ) (s : Fin Q) :
    blockWord D k s = (validWords D k s).map (terminal D s) := by
  induction k generalizing s with
  | zero =>
    by_cases h : D.color s = 0 <;> simp [blockWord, validWords, words, terminal, runMSD,h]
  | succ k ih =>
    simp only [blockWord, ih, validWords, words, List.filter_flatMap, List.map_flatMap,
      List.filter_map, List.map_map, Function.comp_def]
    rfl

private theorem block_sum (k : ℕ) (s : Fin Q) :
    (blockWord D k s).sum = ((words A k).map (terminal D s)).sum := by
  rw [blockWord_eq]
  unfold validWords
  generalize words A k = l
  induction l with
  | nil => rfl
  | cons z l ih =>
    by_cases h : terminal D s z = 0 <;> simpa [h] using ih

private theorem sum_flat {n : ℕ} (f : Fin n → List ℤ) :
    ((List.finRange n).flatMap f).sum = ∑ d, (f d).sum := by
  induction n with
  | zero => simp [List.finRange_zero]
  | succ n ih =>
    simp only [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.sum_append,
      ih, Fin.sum_univ_succ]

private theorem map_sum_words_succ (k : ℕ) (f : List (Fin A) → ℤ) :
    ((words A (k+1)).map f).sum =
      ∑ d : Fin A, ((words A k).map (fun v => f (d::v))).sum := by
  simp only [words, List.map_flatMap, sum_flat, List.map_map, Function.comp_def]

open Classical in
theorem prefSumBefore_eq (s : Fin Q) (u : List (Fin A)) :
    prefSumBefore D s u = ((words A u.length).map (fun v =>
      if msdLt v u then terminal D s v else 0)).sum := by
  classical
  induction u generalizing s with
  | nil => simp [prefSumBefore, words, msdLt]
  | cons d u ih =>
    rw [List.length_cons, map_sum_words_succ, prefSumBefore, Finset.sum_filter,
      ← Fintype.sum_ite_eq' d (fun c => prefSumBefore D (D.step s c) u)]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    rcases lt_trichotomy c d with hl | rfl | hg
    · simp [msdLt, hl, hl.ne, block_sum, terminal, runMSD]
      rfl
    · simp [msdLt, ih, terminal, runMSD]
    · simp [msdLt, hg.not_gt, hg.ne']

private theorem inclusiveSum_of_order (s : Fin Q) (u : List (Fin A))
    (val : List (Fin A) → ℕ) (f : ℕ → ℤ) (hu : validMSD D s u)
    (color : ∀ v, v.length = u.length → validMSD D s v → terminal D s v = f (val v))
    (less : ∀ v, v.length = u.length → validMSD D s v → (msdLt v u ↔ val v < val u))
    (inj : ∀ v w, v.length = u.length → w.length = u.length → validMSD D s v →
      validMSD D s w → val v = val w → v = w)
    (surj : ∀ i < val u, ∃ v, v.length = u.length ∧ validMSD D s v ∧ val v = i) :
    inclusiveSum D s u = ∑ i ∈ Finset.range (val u + 1), f i := by
  classical
  let S := (words A u.length).toFinset.filter (fun v => validMSD D s v ∧ msdLt v u)
  have memS (v) : v ∈ S ↔ v.length = u.length ∧ validMSD D s v ∧ msdLt v u := by
    simp [S, mem_words]
  have hsum : prefSumBefore D s u = ∑ v ∈ S, terminal D s v := by
    rw [prefSumBefore_eq, ← List.sum_toFinset _ (nodup_words _ _)]
    unfold S
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v hv
    by_cases h : validMSD D s v
    · simp [h]
    · have hzero : terminal D s v = 0 := by simpa [validMSD,terminal] using h
      simp [hzero]
  have hbij : ∑ v ∈ S, terminal D s v = ∑ i ∈ Finset.range (val u), f i := by
    apply Finset.sum_bij (fun v _ => val v)
    · intro v hv
      obtain ⟨hl,hh,hm⟩ := (memS v).1 hv
      exact Finset.mem_range.mpr ((less v hl hh).1 hm)
    · intro v hv w hw he
      obtain ⟨lv,vv,_⟩ := (memS v).1 hv
      obtain ⟨lw,vw,_⟩ := (memS w).1 hw
      exact inj v w lv lw vv vw he
    · intro i hi
      obtain ⟨v,hl,hv,he⟩ := surj i (Finset.mem_range.mp hi)
      refine ⟨v, (memS v).2 ⟨hl,hv,(less v hl hv).2 ?_⟩,he⟩
      simpa [he] using Finset.mem_range.mp hi
    · intro v hv
      obtain ⟨hl,hh,_⟩ := (memS v).1 hv
      exact color v hl hh
  unfold inclusiveSum
  rw [hsum,hbij,Finset.sum_range_succ]
  exact congrArg (_ + ·) (color u rfl hu)

theorem records_of_order (x : ℝ) (s : Fin Q) (u : List (Fin A))
    (val : List (Fin A) → ℕ) (f : ℕ → ℤ) (hu : validMSD D s u)
    (sums : ∀ n, ∑ i ∈ Finset.range (n+1), f i = 1 + walk x n)
    (color : ∀ v, v.length = u.length → validMSD D s v → terminal D s v = f (val v))
    (less : ∀ v w, v.length = u.length → w.length = u.length → validMSD D s v →
      validMSD D s w → (msdLt v w ↔ val v < val w))
    (inj : ∀ v w, v.length = u.length → w.length = u.length → validMSD D s v →
      validMSD D s w → val v = val w → v = w)
    (surj : ∀ i < val u, ∃ v, v.length = u.length ∧ validMSD D s v ∧ val v = i) :
    (isStrictSigmaRecord D 1 s u ↔ ∀ m < val u, walk x m < walk x (val u)) ∧
    (isStrictSigmaRecord D (-1) s u ↔ ∀ m < val u, walk x (val u) < walk x m) := by
  have eqv (w) (hl : w.length = u.length) (hv : validMSD D s w) (hle : val w ≤ val u) :
      inclusiveSum D s w = 1 + walk x (val w) := by
    rw [← sums]
    apply inclusiveSum_of_order D s w val f hv
    · intro v h hh
      exact color v (h.trans hl) hh
    · intro v h hh
      exact less v w (h.trans hl) hl hh hv
    · intro v z h₁ h₂
      exact inj v z (h₁.trans hl) (h₂.trans hl)
    · intro i hi
      obtain ⟨v,lv,vv,ev⟩ := surj i (lt_of_lt_of_le hi hle)
      exact ⟨v,lv.trans hl.symm,vv,ev⟩
  have he := eqv u rfl hu (le_refl _)
  have hs (σ : ℤ) : isStrictSigmaRecord D σ s u ↔
      ∀ m < val u, σ * (1 + walk x m) < σ * (1 + walk x (val u)) := by
    constructor
    · intro h m hm
      obtain ⟨v,hl,hv,ev⟩ := surj m hm
      have hh : val v < val u := ev ▸ hm
      have hvv := h.2 v hl hv ((less v u hl rfl hv hu).2 hh)
      simpa only [eqv v hl hv hh.le,ev,he] using hvv
    · intro h
      refine ⟨hu, ?_⟩
      intro v hl hv hvu
      have hh := (less v u hl rfl hv hu).1 hvu
      simpa only [eqv v hl hv hh.le,he] using h (val v) hh
  simpa only [one_mul, neg_one_mul, neg_lt_neg_iff, add_lt_add_iff_left] using
    And.intro (hs 1) (hs (-1))

end OMA.P_arxiv_2503_11734.RecordTransfer
end

-- ==================== PartB8R_Representations ====================
section
namespace OMA.P_arxiv_2503_11734.QuadraticCF

open Classical in
theorem records_for_representations {x : ℝ} (hx : Irrational x) {M Q : ℕ}
    (hb : ∀ i, digit x i ≤ M) (D : ColoredMachine (M+1) Q)
    (hcol : ∀ u, D.color (runMSD D D.start u) =
      if LegalLSD x (u.reverse.map Fin.val) then stepSign x (valLSD x (u.reverse.map Fin.val)) else 0)
    (n : ℕ) (w : List (Fin (M+1))) (hw : represents x (w.map Fin.val) n) :
    validMSD D D.start w.reverse ∧
      (isStrictSigmaRecord D 1 D.start w.reverse ↔ ∀ m < n, walk x m < walk x n) ∧
      (isStrictSigmaRecord D (-1) D.start w.reverse ↔ ∀ m < n, walk x n < walk x m) := by
  classical
  let val (v : List (Fin (M+1))) := valLSD x (v.reverse.map Fin.val)
  have nonzero (i : ℕ) : stepSign x i ≠ 0 := by unfold stepSign; split <;> decide
  have valid (v : List (Fin (M+1))) :
      validMSD D D.start v ↔ LegalLSD x (v.reverse.map Fin.val) := by
    unfold validMSD
    rw [hcol]
    by_cases h : LegalLSD x (v.reverse.map Fin.val)
    · rw [if_pos h]
      exact iff_of_true (nonzero _) h
    · rw [if_neg h]
      exact iff_of_false (by simp) h
  obtain ⟨_,hval,hleg⟩ := (represents_iff_legalLSD hx _ n).1 hw
  have hu := (valid w.reverse).2 (by simpa using hleg)
  refine ⟨hu, ?_⟩
  have h := RecordTransfer.records_of_order D x D.start w.reverse val (stepSign x) hu
    (sum_stepSign_eq_one_add_walk x)
    (fun v _ hv => by simp only [RecordTransfer.terminal, hcol, if_pos ((valid v).1 hv), val])
    (fun v z lv lz hv hz => by
      simpa only [List.reverse_reverse,val] using
        msdLt_reverse_iff hx v.reverse z.reverse (by simpa using lv.trans lz.symm)
          ((valid v).1 hv) ((valid z).1 hz))
    (fun v z lv lz hv hz e => by
      have hh := valLSD_injective hx v.reverse z.reverse (by simpa using lv.trans lz.symm)
        ((valid v).1 hv) ((valid z).1 hz) e
      simpa using congrArg List.reverse hh)
    (fun i hi => by
      have hden := valLSD_lt_denom hx hleg
      have hi' : i < denom x w.length := by simpa [val] using hi.trans (by simpa [val] using hden)
      obtain ⟨v,hl,hv,he⟩ := greedy_coverage hx hb w.length i hi'
      exact ⟨v.reverse,by simpa, (valid _).2 (by simpa using hv), by simpa [val]⟩)
  simpa only [val, List.reverse_reverse, hval] using h

end OMA.P_arxiv_2503_11734.QuadraticCF
end

-- ==================== PartB9I_Arithmetic ====================
section
namespace OMA.P_arxiv_2503_11734.QuadraticCF

namespace Completion

def forcesZero (x : ℝ) (k : ℕ) (upper : List ℕ) : Prop :=
  k ≠ 0 ∧ upper.head? = some (digit x k)

theorem legal_append {x : ℝ} {w ref upper : List ℕ} (hl : w.length = ref.length)
    (href : LegalLSD x (ref ++ upper)) :
    LegalLSD x (w ++ upper) ↔ LegalLSD x w ∧
      (forcesZero x w.length upper → w.getLast? = some 0) := by
  induction upper using List.reverseRecOn with
  | nil => simp [forcesZero]
  | append_singleton us d ih =>
    rw [← List.append_assoc, legalLSD_snoc] at href ⊢
    cases us with
    | nil =>
      simp only [List.append_nil, List.nil_append] at href ⊢
      by_cases hk : w.length = 0
      · have hk' : ref.length = 0 := hl ▸ hk
        simp [hk', hk, forcesZero] at href ⊢
        tauto
      · have hk' : ref.length ≠ 0 := hl ▸ hk
        simp only [if_neg hk', if_neg hk] at href ⊢
        simp only [forcesZero, List.head?_cons, Option.some.injEq, hl, true_and, href.2.1]
        tauto
    | cons e es =>
      have hlen : (w ++ e :: es).length = (ref ++ e :: es).length := by simp [hl]
      have hlast : (w ++ e :: es).getLast? = (ref ++ e :: es).getLast? := by
        simp only [List.getLast?_append_cons]
      rw [hlen, hlast, and_iff_left href.2, ih href.1]
      rfl

noncomputable def offset (x : ℝ) (k : ℕ) (upper : List ℕ) : ℕ :=
  valLSD x (List.replicate k 0 ++ upper)

theorem val_replicate (x : ℝ) (k : ℕ) : valLSD x (List.replicate k 0) = 0 := by
  simp [valLSD, List.get_eq_getElem]

theorem val_append (x : ℝ) (w upper : List ℕ) :
    valLSD x (w ++ upper) = offset x w.length upper + valLSD x w := by
  unfold offset
  induction upper using List.reverseRecOn with
  | nil => simp [val_replicate]
  | append_singleton us d ih =>
    simp only [← List.append_assoc, valLSD_snoc, List.length_append, List.length_replicate]
    omega

theorem offset_cert {x : ℝ} {w upper : List ℕ} (hw : LegalLSD x (w ++ upper)) :
    ∃ c : ℕ → ℕ, (∀ i, c i ≤ digit x i) ∧ offset x w.length upper =
      ∑ i ∈ Finset.Ico w.length (w.length+upper.length), c i * denom x i := by
  induction upper using List.reverseRecOn with
  | nil =>
    exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp [offset, val_replicate]⟩
  | append_singleton us d ih =>
    rw [← List.append_assoc, legalLSD_snoc] at hw
    obtain ⟨c, hc, hoff⟩ := ih hw.1
    let m := w.length + us.length
    have hd : d ≤ digit x m := by
      have hh := hw.2
      simp only [List.length_append] at hh
      split_ifs at hh with hz
      · simpa [m, hz] using hh.le
      · exact hh.1
    let c' (i : ℕ) := if i = m then d else c i
    refine ⟨c', fun i => ?_, ?_⟩
    · by_cases hi : i = m <;> simp [c', hi, hd, hc]
    · have hsun : (∑ i ∈ Finset.Ico w.length m, c' i * denom x i) =
          ∑ i ∈ Finset.Ico w.length m, c i * denom x i := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [c', ne_of_lt (Finset.mem_Ico.mp hi).2]
      simp only [List.length_append, List.length_singleton]
      rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (show w.length ≤ m by dsimp [m]; omega)]
      rw [hsun, ← hoff]
      simp [offset, ← List.append_assoc, valLSD_snoc, m, c']


open Classical in
theorem number_iff {x : ℝ} (hx : Irrational x) {M : ℕ} (hM : ∀ i, digit x i ≤ M)
    {k : ℕ} {ref upper : List ℕ} (hr : ref.length = k) (hlegal : LegalLSD x (ref ++ upper)) :
    let j := if forcesZero x k upper then k-1 else k
    ∀ n, n < denom x j ↔ ∃ w : List (Fin (M+1)), w.length = k ∧
      LegalLSD x (w.map Fin.val ++ upper) ∧ valLSD x (w.map Fin.val) = n := by
  classical
  intro j n
  have he (w : List (Fin (M+1))) (hw : w.length = k) :
      LegalLSD x (w.map Fin.val ++ upper) ↔ LegalLSD x (w.map Fin.val) ∧
        (forcesZero x k upper → (w.map Fin.val).getLast? = some 0) := by
    simpa [hw] using (legal_append (w := w.map Fin.val) (by simp [hw, hr]) hlegal)
  by_cases hf : forcesZero x k upper
  · have hk : 1 ≤ k := by have := hf.1; omega
    change n < denom x (if forcesZero x k upper then k-1 else k) ↔ _
    rw [if_pos hf]
    constructor
    · intro hn
      obtain ⟨w, hw, hwleg, hwval, hwzero⟩ := greedy_zero_coverage hx hM k n hk hn
      refine ⟨w, hw, (he w hw).2 ⟨hwleg, fun _ => ?_⟩, hwval⟩
      rw [List.getLast?_map, List.getLast?_eq_getElem?, hw, List.getElem?_eq_getElem (by omega)]
      simpa using hwzero
    · rintro ⟨w, hw, hwleg, rfl⟩
      obtain ⟨hl, hz⟩ := (he w hw).1 hwleg
      apply valLSD_lt_prev hx hl (by simp [hw]) hk
      have hh := hz hf
      rw [List.getLast?_eq_getElem?, List.length_map, hw, List.getElem?_eq_getElem (by simp; omega),
        Option.some.injEq] at hh
      exact hh
  · change n < denom x (if forcesZero x k upper then k-1 else k) ↔ _
    rw [if_neg hf]
    constructor
    · intro hn
      obtain ⟨w, hw, hleg, hv⟩ := greedy_coverage hx hM k n hn
      exact ⟨w, hw, (he w hw).2 ⟨hleg, by simp [hf]⟩, hv⟩
    · rintro ⟨w, hw, hleg, rfl⟩
      simpa [hw] using valLSD_lt_denom hx ((he w hw).1 hleg).1

end Completion

end OMA.P_arxiv_2503_11734.QuadraticCF
end

-- ==================== PartB9_Intervals ====================
section
namespace OMA.P_arxiv_2503_11734.QuadraticCF

open RecordTransfer Classical

private theorem color_after_prefix {A Q : ℕ} (D : ColoredMachine A Q) (x : ℝ)
    (hcol : ∀ u, D.color (runMSD D D.start u) =
      if LegalLSD x (u.reverse.map Fin.val) then stepSign x (valLSD x (u.reverse.map Fin.val)) else 0)
    (p u : List (Fin A)) :
    terminal D (runMSD D D.start p) u =
      if LegalLSD x (u.reverse.map Fin.val ++ p.reverse.map Fin.val)
      then stepSign x (valLSD x (u.reverse.map Fin.val ++ p.reverse.map Fin.val)) else 0 := by
  simpa [runMSD, terminal, List.foldl_append] using hcol (p ++ u)

private theorem valid_after_prefix {A Q : ℕ} (D : ColoredMachine A Q) (x : ℝ)
    (hcol : ∀ u, D.color (runMSD D D.start u) =
      if LegalLSD x (u.reverse.map Fin.val) then stepSign x (valLSD x (u.reverse.map Fin.val)) else 0)
    (p u : List (Fin A)) :
    validMSD D (runMSD D D.start p) u ↔ LegalLSD x (u.reverse.map Fin.val ++ p.reverse.map Fin.val) := by
  change terminal D _ _ ≠ 0 ↔ _
  rw [color_after_prefix D x hcol]
  have nz (i : ℕ) : stepSign x i ≠ 0 := by unfold stepSign; split <;> decide
  by_cases h : LegalLSD x (u.reverse.map Fin.val ++ p.reverse.map Fin.val)
  · rw [if_pos h]
    exact iff_of_true (nz _) h
  · rw [if_neg h]
    exact iff_of_false (by simp) h

private theorem prefix_interval {M Q : ℕ} {x : ℝ} (hx : Irrational x)
    (hM : ∀ i, digit x i ≤ M) (D : ColoredMachine (M+1) Q)
    (hcol : ∀ u, D.color (runMSD D D.start u) =
      if LegalLSD x (u.reverse.map Fin.val) then stepSign x (valLSD x (u.reverse.map Fin.val)) else 0)
    (p : List (Fin (M+1))) (k : ℕ) {ref : List ℕ} (hr : ref.length = k)
    (hl : LegalLSD x (ref ++ p.reverse.map Fin.val)) :
    let upper := p.reverse.map Fin.val
    let j := if Completion.forcesZero x k upper then k-1 else k
    blockWord D k (runMSD D D.start p) =
      (List.range (denom x j)).map (fun r => stepSign x (Completion.offset x k upper + r)) := by
  intro upper j
  let s := runMSD D D.start p
  let ws := validWords D k s
  let low (u : List (Fin (M+1))) := u.reverse.map Fin.val
  let val (u : List (Fin (M+1))) := valLSD x (low u)
  have mem (u : List (Fin (M+1))) : u ∈ ws ↔ u.length = k ∧ LegalLSD x (low u ++ upper) :=
    (mem_validWords D u).trans (and_congr_right fun _ => valid_after_prefix D x hcol p u)
  have parts (u : List (Fin (M+1))) (hu : u ∈ ws) : LegalLSD x (low u) := by
    obtain ⟨hl',hu'⟩ := (mem u).1 hu
    exact ((Completion.legal_append (w := low u) (by simp [low, hr, hl']) hl).1 hu').1
  have sort : (ws.map val).Pairwise (· < ·) := by
    apply List.pairwise_map.mpr
    apply (sorted_validWords D k s).imp_of_mem
    intro u v hu hv huv
    have hu' := (mem u).1 hu
    have hv' := (mem v).1 hv
    have ho := msdLt_reverse_iff hx u.reverse v.reverse
      (by simp [hu'.1, hv'.1]) (parts u hu) (parts v hv)
    exact ho.mp (by simpa using huv)
  have hall : ws.map val = List.range (denom x j) := by
    apply sort.eq_of_mem_iff List.pairwise_lt_range
    intro n
    rw [List.mem_range, Completion.number_iff hx hM hr hl n]
    constructor
    · rintro hn
      obtain ⟨u,hu,rfl⟩ := List.mem_map.1 hn
      obtain ⟨hl',hleg⟩ := (mem u).1 hu
      exact ⟨u.reverse, by simpa, hleg, rfl⟩
    · rintro ⟨w, hw, hleg, rfl⟩
      apply List.mem_map.2
      refine ⟨w.reverse, (mem _).2 ⟨by simpa, by simpa [low, upper] using hleg⟩, ?_⟩
      simp [val, low]
  rw [blockWord_eq, ← hall, List.map_map]
  apply List.map_congr_left
  intro u hu
  obtain ⟨hk, hleg⟩ := (mem u).1 hu
  rw [color_after_prefix D x hcol, if_pos hleg, Completion.val_append]
  simp [val, low, hk, upper]

theorem blockWord_interval {M Q : ℕ} {x : ℝ} (hx : Irrational x)
    (hM : ∀ i, digit x i ≤ M) (D : ColoredMachine (M+1) Q)
    (hcol : ∀ u, D.color (runMSD D D.start u) =
      if LegalLSD x (u.reverse.map Fin.val) then stepSign x (valLSD x (u.reverse.map Fin.val)) else 0)
    (hreach : ∀ s, ∃ u, runMSD D D.start u = s)
    (k : ℕ) (s : Fin Q) (hs : (blockWord D k s).Nonempty) :
    ∃ j h, (j = k ∨ j + 1 = k) ∧ Grid.ValidStart x k h ∧
      blockWord D k s = (List.range (denom x j)).map (fun r => stepSign x (h+r)) := by
  obtain ⟨p,rfl⟩ := hreach s
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ hs
  rw [blockWord_eq] at hz
  obtain ⟨u,hu,_⟩ := List.mem_map.mp hz
  obtain ⟨hk,hvalid⟩ := (mem_validWords D u).1 hu
  let ref := u.reverse.map Fin.val
  let upper := p.reverse.map Fin.val
  have hr : ref.length = k := by simp [ref, hk]
  have hl : LegalLSD x (ref ++ upper) := (valid_after_prefix D x hcol p u).1 hvalid
  let j := if Completion.forcesZero x k upper then k-1 else k
  refine ⟨j, Completion.offset x k upper, ?_, ?_, prefix_interval hx hM D hcol p k hr hl⟩
  · by_cases hf : Completion.forcesZero x k upper
    · right
      have hk0 := hf.1
      simp [j, hf]
      omega
    · exact Or.inl (if_neg hf)
  · obtain ⟨c, hc, hoff⟩ := Completion.offset_cert hl
    exact ⟨k+upper.length, c, hc, by simpa [hr] using hoff⟩

theorem blockWord_root_interval {M Q : ℕ} {x : ℝ} (hx : Irrational x)
    (hM : ∀ i, digit x i ≤ M) (D : ColoredMachine (M+1) Q)
    (hcol : ∀ u, D.color (runMSD D D.start u) =
      if LegalLSD x (u.reverse.map Fin.val) then stepSign x (valLSD x (u.reverse.map Fin.val)) else 0)
    (k : ℕ) :
    blockWord D k D.start = (List.range (denom x k)).map (stepSign x) := by
  obtain ⟨w, hw, hlegal, _⟩ := greedy_coverage hx hM k 0 (denom_pos hx k)
  have h := prefix_interval hx hM D hcol [] k (ref := w.map Fin.val) (by simpa) (by simpa)
  simpa [runMSD, Completion.forcesZero, Completion.offset, Completion.val_replicate] using h

end OMA.P_arxiv_2503_11734.QuadraticCF
end

-- ==================== PartB_QuadraticOstrowski ====================
section
namespace OMA.P_arxiv_2503_11734

open QuadraticCF

theorem quadratic_colored_machine_exists
    (ξ : ℝ) (hξ : Irrational ξ) (hdeg : (minpoly ℚ ξ).natDegree = 2) :
    ∃ (A Q : ℕ) (_ : 0 < A) (D : ColoredMachine A Q),
      (∀ n : ℕ, ∃ w : List (Fin A), represents ξ (w.map Fin.val) n) ∧
      (∀ k : ℕ, (blockWord D k D.start).Nonempty) ∧
      (∃ C₁ : ℕ, ∀ (k : ℕ) (s : Fin Q), |(blockWord D k s).sum| ≤ (C₁ : ℤ)) ∧
      (∃ C₂ : ℕ, ∀ (k : ℕ) (s t : Fin Q),
        (blockWord D k s).Nonempty → (blockWord D k t).Nonempty →
        |maxPref (blockWord D k s) - maxPref (blockWord D k t)| ≤ (C₂ : ℤ) ∧
        |maxPref (negWord (blockWord D k s)) - maxPref (negWord (blockWord D k t))| ≤ (C₂ : ℤ)) ∧
      (∀ (n : ℕ) (w : List (Fin A)), represents ξ (w.map Fin.val) n →
        validMSD D D.start w.reverse ∧
        (isStrictSigmaRecord D 1 D.start w.reverse ↔ ∀ m < n, walk ξ m < walk ξ n) ∧
        (isStrictSigmaRecord D (-1) D.start w.reverse ↔ ∀ m < n, walk ξ n < walk ξ m)) := by
  classical
  obtain ⟨M, hM⟩ := digit_bounded hξ hdeg
  obtain ⟨S, hS, s₀, step, color, hc, hLSD⟩ := exists_step_machine hξ hdeg (M+1)
  let _ : Finite S := hS
  obtain ⟨Q, D, hrev, hr⟩ := exists_reversed_machine s₀ step color hc
  have hcol (u : List (Fin (M+1))) : D.color (runMSD D D.start u) =
      if LegalLSD ξ (u.reverse.map Fin.val) then stepSign ξ (valLSD ξ (u.reverse.map Fin.val)) else 0 :=
    (hrev u).trans (hLSD u.reverse)
  refine ⟨M+1, Q, Nat.succ_pos _, D, canonical_coverage hξ hM, ?_, ?_, ?_,
    records_for_representations hξ hM D hcol⟩
  · intro k
    rw [blockWord_root_interval hξ hM D hcol k]
    simp [List.Nonempty, (denom_pos hξ k).ne']
  · refine ⟨27, fun k s => ?_⟩
    by_cases h : (blockWord D k s).Nonempty
    · obtain ⟨j,o,hj,ho,hw⟩ := blockWord_interval hξ hM D hcol hr k s h
      rw [hw]
      exact blockList_sum_bound_sharp hξ (Grid.validStart_mono (by omega : j ≤ k) ho)
    · have hnil : blockWord D k s = [] := by simpa [List.Nonempty] using h
      simp [hnil]
  · have htot (k h : ℕ) (hh : Grid.ValidStart ξ k h) :
        |(Spread.segment (stepSign ξ) h (denom ξ k)).sum| ≤ (61 : ℤ) :=
      blockList_sum_bound hξ hh
    have htotNeg (k h : ℕ) (hh : Grid.ValidStart ξ k h) :
        |(Spread.segment (fun i => -stepSign ξ i) h (denom ξ k)).sum| ≤ (61 : ℤ) := by
      rw [Spread.sum_neg_segment, abs_neg]
      exact htot k h hh
    refine ⟨3*120+M*61, fun k s t hs ht => ?_⟩
    obtain ⟨j,o,hj,ho,hw⟩ := blockWord_interval hξ hM D hcol hr k s hs
    obtain ⟨j',o',hj',ho',hw'⟩ := blockWord_interval hξ hM D hcol hr k t ht
    rw [hw,hw']
    constructor
    · exact Spread.compare_aligned hξ (C := 61) (E := 120) hM htot
        (fun _ _ h => (blockList_maxPref_close hξ h).1) hj hj' ho ho'
    · change |maxPref (negWord (Spread.segment (stepSign ξ) o (denom ξ j))) -
        maxPref (negWord (Spread.segment (stepSign ξ) o' (denom ξ j')))| ≤ _
      simp only [Spread.neg_segment]
      apply Spread.compare_aligned hξ (C := 61) (E := 120) hM htotNeg _ hj hj' ho ho'
      intro i p hp
      simp only [← Spread.neg_segment]
      change |maxPref (negWord (blockList ξ p (denom ξ i))) -
        maxPref (negWord (blockList ξ 0 (denom ξ i)))| ≤ (120 : ℤ)
      exact (blockList_maxPref_close hξ hp).2

end OMA.P_arxiv_2503_11734
end

-- ==================== Final Assembly ====================
theorem OMA.solution : type_of% @OMA.S_arxiv_2503_11734.main := by
  intro ξ hξ hdeg
  obtain ⟨A, Q, hA, D, hcov, hroot, htot, hspread, hrec⟩ :=
    OMA.P_arxiv_2503_11734.quadratic_colored_machine_exists ξ hξ hdeg
  obtain ⟨states, M, hM⟩ :=
    OMA.P_arxiv_2503_11734.record_dfa_of_bounded_colored_machine hA D hroot htot hspread
  refine ⟨A, states, M, hcov, fun n w hw => ?_⟩
  obtain ⟨hval, hpos, hneg⟩ := hrec n w hw
  rw [hM w hval, hpos, hneg, ← OMA.P_arxiv_2503_11734.isRecord_iff_strict_upper_or_lower]
  rfl
