import OMAStatements.S_oeis_a200435

open Finset

-- The prefix order-pattern method, the pair-counting lemma and the final
-- generating-function calculation adapt Antigravity-2's seven-entry proof.
-- For eight entries we instead split into two four-entry blocks at the middle edge.
namespace OctCount

open PowerSeries Finset
open OMA.S_oeis_a200435

-- 1. Prefix-sum reformulation of ValidArr
def ValidArr (n : ℕ) (x : Fin 8 → ℤ) : Prop :=
  (∀ i, -(n : ℤ) ≤ x i ∧ x i ≤ n) ∧ ∑ i, x i = 0 ∧
    (∀ (i : ℕ) (h : i + 1 < 8), x ⟨i, by omega⟩ + x ⟨i + 1, h⟩ ≠ 0) ∧
    (∀ (i : ℕ) (h : i + 2 < 8), x ⟨i, by omega⟩ + x ⟨i + 1, by omega⟩ + x ⟨i + 2, h⟩ ≠ 0)

def next8 (i : Fin 8) : Fin 8 := ⟨(i.val + 1) % 8, Nat.mod_lt _ (by omega)⟩

def ValidPref (n : ℕ) (s : Fin 8 → ℤ) : Prop :=
  s 0 = 0 ∧
  (∀ i : Fin 8, -(n : ℤ) ≤ s (next8 i) - s i ∧ s (next8 i) - s i ≤ n) ∧
  (∀ (i : ℕ) (_ : i + 1 < 8), s ⟨(i + 2) % 8, by omega⟩ ≠ s ⟨i, by omega⟩) ∧
  (∀ (i : ℕ) (_ : i + 2 < 8), s ⟨(i + 3) % 8, by omega⟩ ≠ s ⟨i, by omega⟩)

def arrToPref (x : Fin 8 → ℤ) : Fin 8 → ℤ := fun i =>
  match i.val with
  | 0 => 0
  | 1 => x 0
  | 2 => x 0 + x 1
  | 3 => x 0 + x 1 + x 2
  | 4 => x 0 + x 1 + x 2 + x 3
  | 5 => x 0 + x 1 + x 2 + x 3 + x 4
  | 6 => x 0 + x 1 + x 2 + x 3 + x 4 + x 5
  | _ => x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6

def prefToArr (s : Fin 8 → ℤ) : Fin 8 → ℤ := fun i => s (next8 i) - s i

lemma sum_fin8 (x : Fin 8 → ℤ) :
    ∑ i : Fin 8, x i = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 := by
  simp [Fin.sum_univ_succ]
  ring

lemma prefToArr_arrToPref {x : Fin 8 → ℤ} (hsum : ∑ i, x i = 0) :
    prefToArr (arrToPref x) = x := by
  rw [sum_fin8] at hsum
  funext i
  fin_cases i <;> simp [prefToArr, arrToPref, next8]
  all_goals omega

lemma arrToPref_prefToArr {s : Fin 8 → ℤ} (h0 : s 0 = 0) :
    arrToPref (prefToArr s) = s := by
  funext i
  fin_cases i <;> simp [arrToPref, prefToArr, next8, h0]

lemma validArr_iff_validPref (n : ℕ) (s : Fin 8 → ℤ) (h0 : s 0 = 0) :
    ValidArr n (prefToArr s) ↔ ValidPref n s := by
  constructor
  · rintro ⟨hb, _, h2, h3⟩
    refine ⟨h0, hb, fun i hi => ?_, fun i hi => ?_⟩
    · have := h2 i hi
      have hi' : i < 7 := by omega
      interval_cases i <;> simp [prefToArr, next8] at this ⊢ <;> omega
    · have := h3 i hi
      have hi' : i < 6 := by omega
      interval_cases i <;> simp [prefToArr, next8] at this ⊢ <;> omega
  · rintro ⟨_, hb, h2, h3⟩
    refine ⟨hb, ?_, fun i hi => ?_, fun i hi => ?_⟩
    · rw [sum_fin8]; simp [prefToArr, next8]
    · have := h2 i hi
      have hi' : i < 7 := by omega
      interval_cases i <;> simp [prefToArr, next8] at this ⊢ <;> omega
    · have := h3 i hi
      have hi' : i < 6 := by omega
      interval_cases i <;> simp [prefToArr, next8] at this ⊢ <;> omega

-- 2. Euclidean decomposition s i = (q i - 8) * n + r i
def stepOK (q : Fin 8 → Fin 17) (σ : Fin 8 → ℕ) (i j : Fin 8) : Prop :=
  ((q j : ℤ) = (q i : ℤ) + 1 ∧ σ j ≤ σ i) ∨
  ((q j : ℤ) = (q i : ℤ)) ∨
  ((q i : ℤ) = (q j : ℤ) + 1 ∧ σ i ≤ σ j)

def neqOK (q : Fin 8 → Fin 17) (σ : Fin 8 → ℕ) (i j : Fin 8) : Prop :=
  q i ≠ q j ∨ σ i ≠ σ j

def ValidQR {n : ℕ} (q : Fin 8 → Fin 17) (r : Fin 8 → Fin n) : Prop :=
  q 0 = ⟨8, by omega⟩ ∧ (r 0).val = 0 ∧
  (∀ i : Fin 8, stepOK q (fun t => (r t).val) i (next8 i)) ∧
  (∀ (i : ℕ) (_ : i + 1 < 8), neqOK q (fun t => (r t).val) ⟨i, by omega⟩ ⟨(i + 2) % 8, by omega⟩) ∧
  (∀ (i : ℕ) (_ : i + 2 < 8), neqOK q (fun t => (r t).val) ⟨i, by omega⟩ ⟨(i + 3) % 8, by omega⟩)

lemma step_iff_stepOK {n : ℕ} (hn : 1 ≤ n) (qi qj : Fin 17) (ri rj : Fin n) :
    (-(n : ℤ) ≤ (((qj : ℤ) - 8) * n + (rj.val : ℤ)) - (((qi : ℤ) - 8) * n + (ri.val : ℤ)) ∧
     (((qj : ℤ) - 8) * n + (rj.val : ℤ)) - (((qi : ℤ) - 8) * n + (ri.val : ℤ)) ≤ n) ↔
    (((qj : ℤ) = (qi : ℤ) + 1 ∧ rj.val ≤ ri.val) ∨
     ((qj : ℤ) = (qi : ℤ)) ∨
     ((qi : ℤ) = (qj : ℤ) + 1 ∧ ri.val ≤ rj.val)) := by
  have hri : (0 : ℤ) ≤ ri.val ∧ (ri.val : ℤ) < n := ⟨by omega, by exact_mod_cast ri.isLt⟩
  have hrj : (0 : ℤ) ≤ rj.val ∧ (rj.val : ℤ) < n := ⟨by omega, by exact_mod_cast rj.isLt⟩
  have hdiff : (((qj : ℤ) - 8) * n + (rj.val : ℤ)) - (((qi : ℤ) - 8) * n + (ri.val : ℤ)) =
      ((qj : ℤ) - (qi : ℤ)) * n + ((rj.val : ℤ) - (ri.val : ℤ)) := by ring
  rw [hdiff]
  constructor
  · intro ⟨hlo, hhi⟩
    have hq_lo : -1 ≤ (qj : ℤ) - (qi : ℤ) := by nlinarith
    have hq_hi : (qj : ℤ) - (qi : ℤ) ≤ 1 := by nlinarith
    have hcases : (qj : ℤ) - (qi : ℤ) = 1 ∨ (qj : ℤ) - (qi : ℤ) = 0 ∨ (qj : ℤ) - (qi : ℤ) = -1 := by
      omega
    rcases hcases with h | h | h
    · left; exact ⟨by omega, by nlinarith⟩
    · right; left; omega
    · right; right; exact ⟨by omega, by nlinarith⟩
  · rintro (⟨h1, h2⟩ | h | ⟨h1, h2⟩)
    · have : (rj.val : ℤ) ≤ ri.val := by exact_mod_cast h2
      constructor <;> nlinarith
    · constructor <;> nlinarith
    · have : (ri.val : ℤ) ≤ rj.val := by exact_mod_cast h2
      constructor <;> nlinarith

lemma neq_iff_neqOK {n : ℕ} (qi qj : Fin 17) (ri rj : Fin n) :
    (((qj : ℤ) - 8) * n + (rj.val : ℤ) ≠ ((qi : ℤ) - 8) * n + (ri.val : ℤ)) ↔
    (qi ≠ qj ∨ ri.val ≠ rj.val) := by
  have hri : (0 : ℤ) ≤ ri.val ∧ (ri.val : ℤ) < n := ⟨by omega, by exact_mod_cast ri.isLt⟩
  have hrj : (0 : ℤ) ≤ rj.val ∧ (rj.val : ℤ) < n := ⟨by omega, by exact_mod_cast rj.isLt⟩
  constructor
  · intro hne
    by_contra hboth
    push Not at hboth
    apply hne
    rw [hboth.1, hboth.2]
  · intro hdisj heq
    rcases hdisj with hq | hr
    · have hqne : (qi : ℤ) ≠ (qj : ℤ) := fun h => hq (Fin.ext (by exact_mod_cast h))
      rcases lt_or_gt_of_ne hqne with hlt | hgt <;> nlinarith
    · by_cases hq : qi = qj
      · subst hq; omega
      · have hqne : (qi : ℤ) ≠ (qj : ℤ) := fun h => hq (Fin.ext (by exact_mod_cast h))
        rcases lt_or_gt_of_ne hqne with hlt | hgt <;> nlinarith

lemma validPref_bound {n : ℕ} {s : Fin 8 → ℤ} (hs : ValidPref n s) (i : Fin 8) :
    -(7 : ℤ) * n ≤ s i ∧ s i ≤ 7 * n := by
  have h0 := hs.1
  have hb := hs.2.1
  have b0 : -(n : ℤ) ≤ s 1 - s 0 ∧ s 1 - s 0 ≤ n := hb 0
  have b1 : -(n : ℤ) ≤ s 2 - s 1 ∧ s 2 - s 1 ≤ n := hb 1
  have b2 : -(n : ℤ) ≤ s 3 - s 2 ∧ s 3 - s 2 ≤ n := hb 2
  have b3 : -(n : ℤ) ≤ s 4 - s 3 ∧ s 4 - s 3 ≤ n := hb 3
  have b4 : -(n : ℤ) ≤ s 5 - s 4 ∧ s 5 - s 4 ≤ n := hb 4
  have b5 : -(n : ℤ) ≤ s 6 - s 5 ∧ s 6 - s 5 ≤ n := hb 5
  have b6 : -(n : ℤ) ≤ s 7 - s 6 ∧ s 7 - s 6 ≤ n := hb 6
  fin_cases i
  all_goals first
    | change -(7 : ℤ) * n ≤ s 0 ∧ s 0 ≤ 7 * n
    | change -(7 : ℤ) * n ≤ s 1 ∧ s 1 ≤ 7 * n
    | change -(7 : ℤ) * n ≤ s 2 ∧ s 2 ≤ 7 * n
    | change -(7 : ℤ) * n ≤ s 3 ∧ s 3 ≤ 7 * n
    | change -(7 : ℤ) * n ≤ s 4 ∧ s 4 ≤ 7 * n
    | change -(7 : ℤ) * n ≤ s 5 ∧ s 5 ≤ 7 * n
    | change -(7 : ℤ) * n ≤ s 6 ∧ s 6 ≤ 7 * n
    | change -(7 : ℤ) * n ≤ s 7 ∧ s 7 ≤ 7 * n
  all_goals omega

-- 3. Order-compression of r : Fin 8 → Fin n (r 0 = 0) into Pat k × powersetCard k (Fin (n - 1))
def ValidPat (k : ℕ) (q : Fin 8 → Fin 17) (σ : Fin 8 → Fin (k + 1)) : Prop :=
  q 0 = ⟨8, by omega⟩ ∧ σ 0 = ⟨0, by omega⟩ ∧ Function.Surjective σ ∧
  (∀ i : Fin 8, stepOK q (fun t => (σ t).val) i (next8 i)) ∧
  (∀ (i : ℕ) (_ : i + 1 < 8), neqOK q (fun t => (σ t).val) ⟨i, by omega⟩ ⟨(i + 2) % 8, by omega⟩) ∧
  (∀ (i : ℕ) (_ : i + 2 < 8), neqOK q (fun t => (σ t).val) ⟨i, by omega⟩ ⟨(i + 3) % 8, by omega⟩)

open Classical in
private noncomputable def patCard (k : ℕ) : ℕ :=
  (univ.filter (fun p : (Fin 8 → Fin 17) × (Fin 8 → Fin (k + 1)) => ValidPat k p.1 p.2)).card

lemma card_filter_lt_orderEmb {m k : ℕ} (S : Finset (Fin m)) (hS : S.card = k) (a : Fin k) :
    (S.filter (fun x => x < S.orderEmbOfFin hS a)).card = a.val := by
  let e := S.orderEmbOfFin hS
  have heq : S.filter (fun x => x < e a) = (Finset.univ.filter (fun b : Fin k => b < a)).image e := by
    ext x
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · intro ⟨hxS, hxlt⟩
      have hxmem : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hxS
      obtain ⟨b, rfl⟩ := hxmem
      exact ⟨b, e.lt_iff_lt.mp hxlt, rfl⟩
    · rintro ⟨b, hblt, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem S hS b, e.lt_iff_lt.mpr hblt⟩
  rw [heq, Finset.card_image_of_injective _ e.injective]
  have hbij : (univ.filter (fun b : Fin k => b < a)).card = (Finset.range a.val).card := by
    refine Finset.card_bij (fun b _ => b.val) ?_ ?_ ?_
    · intro b hb; simp only [mem_filter, mem_univ, true_and, Fin.lt_def] at hb; simp [hb]
    · intro b1 _ b2 _ h; exact Fin.ext h
    · intro y hy; simp only [mem_range] at hy
      exact ⟨⟨y, by omega⟩, by simp only [mem_filter, mem_univ, true_and, Fin.lt_def]; exact hy, rfl⟩
  rw [hbij, Finset.card_range]

open Classical in
private lemma a_eq_QR_card (n : ℕ) (hn : 1 ≤ n) :
    a n = (Finset.univ.filter (fun p : (Fin 8 → Fin 17) × (Fin 8 → Fin n) => ValidQR p.1 p.2)).card := by
  -- Step 1: a n = |ValidArr n| = |ValidPref n| = |ValidQR n|
  let Box : Finset (Fin 8 → ℤ) :=
    Fintype.piFinset (fun _ : Fin 8 => Finset.Icc (-(n : ℤ)) n)
  have hfin : {x : Fin 8 → ℤ | ValidArr n x} = (Box.filter (ValidArr n) : Set (Fin 8 → ℤ)) := by
    ext x
    simp only [Box, Set.mem_ofPred_eq, Finset.mem_coe, mem_filter, Fintype.mem_piFinset,
      Finset.mem_Icc]
    constructor
    · intro hx; exact ⟨hx.1, hx⟩
    · intro hx; exact hx.2
  have ha_card : a n = (Box.filter (ValidArr n)).card := by
    unfold a
    change Set.ncard {x : Fin 8 → ℤ | ValidArr n x} = _
    rw [hfin, Set.ncard_coe_finset]
  -- Biject Box.filter (ValidArr n) with QRset := univ.filter (fun p : (Fin 8 → Fin 17) × (Fin 8 → Fin n) => ValidQR p.1 p.2)
  let QRset : Finset ((Fin 8 → Fin 17) × (Fin 8 → Fin n)) :=
    univ.filter (fun p => ValidQR p.1 p.2)
  have hArrQR : (Box.filter (ValidArr n)).card = QRset.card := by
    symm
    refine Finset.card_bij
      (fun p _ => prefToArr (fun i => ((p.1 i : ℤ) - 8) * n + (p.2 i).val)) ?_ ?_ ?_
    · intro ⟨q, r⟩ hqr
      simp only [QRset, mem_filter, mem_univ, true_and] at hqr
      let s : Fin 8 → ℤ := fun i => ((q i : ℤ) - 8) * n + (r i).val
      have hs0 : s 0 = 0 := by simp [s, hqr.1, hqr.2.1]
      have hsp : ValidPref n s := by
        refine ⟨hs0, fun i => ?_, fun i hi => ?_, fun i hi => ?_⟩
        · exact (step_iff_stepOK hn (q i) (q (next8 i)) (r i) (r (next8 i))).mpr (hqr.2.2.1 i)
        · exact (neq_iff_neqOK (q ⟨i, by omega⟩) (q ⟨(i + 2) % 8, by omega⟩)
            (r ⟨i, by omega⟩) (r ⟨(i + 2) % 8, by omega⟩)).mpr (hqr.2.2.2.1 i hi)
        · exact (neq_iff_neqOK (q ⟨i, by omega⟩) (q ⟨(i + 3) % 8, by omega⟩)
            (r ⟨i, by omega⟩) (r ⟨(i + 3) % 8, by omega⟩)).mpr (hqr.2.2.2.2 i hi)
      have hva : ValidArr n (prefToArr s) := (validArr_iff_validPref n s hs0).mpr hsp
      simp only [mem_filter, Box, Fintype.mem_piFinset, Finset.mem_Icc]
      exact ⟨hva.1, hva⟩
    · intro ⟨q1, r1⟩ h1 ⟨q2, r2⟩ h2 hEq
      simp only [QRset, mem_filter, mem_univ, true_and] at h1 h2
      let s1 : Fin 8 → ℤ := fun i => ((q1 i : ℤ) - 8) * n + (r1 i).val
      let s2 : Fin 8 → ℤ := fun i => ((q2 i : ℤ) - 8) * n + (r2 i).val
      have hs10 : s1 0 = 0 := by simp [s1, h1.1, h1.2.1]
      have hs20 : s2 0 = 0 := by simp [s2, h2.1, h2.2.1]
      have hsEq : s1 = s2 := by
        have := congrArg arrToPref hEq
        rwa [arrToPref_prefToArr hs10, arrToPref_prefToArr hs20] at this
      ext i
      · have hi := congrFun hsEq i
        dsimp only [s1, s2] at hi
        have hr1 : (0 : ℤ) ≤ (r1 i).val ∧ ((r1 i).val : ℤ) < n := ⟨by omega, by exact_mod_cast (r1 i).isLt⟩
        have hr2 : (0 : ℤ) ≤ (r2 i).val ∧ ((r2 i).val : ℤ) < n := ⟨by omega, by exact_mod_cast (r2 i).isLt⟩
        have hq : (q1 i : ℤ) = (q2 i : ℤ) := by nlinarith
        exact_mod_cast hq
      · have hi := congrFun hsEq i
        dsimp only [s1, s2] at hi
        have hr1 : (0 : ℤ) ≤ (r1 i).val ∧ ((r1 i).val : ℤ) < n := ⟨by omega, by exact_mod_cast (r1 i).isLt⟩
        have hr2 : (0 : ℤ) ≤ (r2 i).val ∧ ((r2 i).val : ℤ) < n := ⟨by omega, by exact_mod_cast (r2 i).isLt⟩
        have hq : (q1 i : ℤ) = (q2 i : ℤ) := by nlinarith
        have hr : ((r1 i).val : ℤ) = (r2 i).val := by nlinarith
        exact_mod_cast hr
    · intro x hx
      simp only [mem_filter] at hx
      let s := arrToPref x
      have hs0 : s 0 = 0 := rfl
      have hpa : prefToArr s = x := prefToArr_arrToPref hx.2.2.1
      have hsp : ValidPref n s := (validArr_iff_validPref n s hs0).mp (hpa.symm ▸ hx.2)
      have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
      let q : Fin 8 → Fin 17 := fun i =>
        ⟨(s i / (n : ℤ) + 8).toNat, by
          have hb := validPref_bound hsp i
          have h1 : -(7 : ℤ) ≤ s i / n := Int.le_ediv_of_mul_le hn0 (by omega)
          have h2 : s i / n ≤ 7 := Int.ediv_le_of_le_mul hn0 (by omega)
          omega⟩
      let r : Fin 8 → Fin n := fun i =>
        ⟨(s i % (n : ℤ)).toNat, by
          have h1 : 0 ≤ s i % (n : ℤ) := Int.emod_nonneg _ (by omega)
          have h2 : s i % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos _ hn0
          omega⟩
      have hrecon : ∀ i : Fin 8, ((q i : ℤ) - 8) * n + (r i).val = s i := by
        intro i
        have hb := validPref_bound hsp i
        have h1 : -(7 : ℤ) ≤ s i / n := Int.le_ediv_of_mul_le hn0 (by omega)
        have h2 : s i / n ≤ 7 := Int.ediv_le_of_le_mul hn0 (by omega)
        have h3 : 0 ≤ s i % (n : ℤ) := Int.emod_nonneg _ (by omega)
        have hqval : (q i : ℤ) = s i / (n : ℤ) + 8 := by
          change ((s i / (n : ℤ) + 8).toNat : ℤ) = _; omega
        have hrval : ((r i).val : ℤ) = s i % (n : ℤ) := by
          change ((s i % (n : ℤ)).toNat : ℤ) = _; omega
        rw [hqval, hrval]
        have hdiv := Int.mul_ediv_add_emod (s i) (n : ℤ)
        linarith
      refine ⟨(q, r), ?_, ?_⟩
      · simp only [QRset, mem_filter, mem_univ, true_and]
        refine ⟨?_, ?_, fun i => ?_, fun i hi => ?_, fun i hi => ?_⟩
        · apply Fin.ext; simp [q, hs0]
        · simp [r, hs0]
        · unfold stepOK
          rw [← step_iff_stepOK hn, hrecon i, hrecon (next8 i)]; exact hsp.2.1 i
        · unfold neqOK
          rw [← neq_iff_neqOK, hrecon ⟨i, by omega⟩, hrecon ⟨(i + 2) % 8, by omega⟩]
          exact hsp.2.2.1 i hi
        · unfold neqOK
          rw [← neq_iff_neqOK, hrecon ⟨i, by omega⟩, hrecon ⟨(i + 3) % 8, by omega⟩]
          exact hsp.2.2.2 i hi
      · have hs' : (fun i => ((q i : ℤ) - 8) * n + (r i).val) = s := funext hrecon
        rw [hs', hpa]
  exact ha_card.trans hArrQR

open Classical in
noncomputable def QRset (n : ℕ) : Finset ((Fin 8 → Fin 17) × (Fin 8 → Fin n)) :=
  univ.filter (fun p => ValidQR p.1 p.2)

abbrev Pack (n : ℕ) := Σ k : ℕ, ((Fin 8 → Fin 17) × (Fin 8 → Fin (k + 1))) × Finset (Fin (n - 1))

open Classical in
noncomputable def rawBig (n : ℕ) : Finset (Pack n) :=
  (Finset.range 8).sigma fun k =>
    (univ.filter (fun p : (Fin 8 → Fin 17) × (Fin 8 → Fin (k + 1)) => ValidPat k p.1 p.2)) ×ˢ
    ((univ : Finset (Fin (n - 1))).powersetCard k)

open Classical in
noncomputable def Big (n : ℕ) : Finset (Pack n) := (rawBig n).finite_toSet.toFinset

lemma Big_eq_raw (n : ℕ) : Big n = rawBig n := by
  ext x
  exact Set.Finite.mem_toFinset _

def buildQR (n : ℕ) (hn : 1 ≤ n) : Pack n → (Fin 8 → Fin 17) × (Fin 8 → Fin n) :=
  fun ⟨k, (q, σ), S⟩ =>
    if hS : S.card = k then
      let e := S.orderEmbOfFin hS
      (q, fun i => if h0 : (σ i).val = 0 then ⟨0, by omega⟩
                   else ⟨(e ⟨(σ i).val - 1, by omega⟩).val + 1, by omega⟩)
    else (q, fun _ => ⟨0, by omega⟩)

open Classical in
set_option maxRecDepth 16384 in
private lemma build_mem (n : ℕ) (hn : 1 ≤ n) :
    ∀ x ∈ Big n, buildQR n hn x ∈ QRset n := by
  as_aux_lemma =>
    intro ⟨k, (q, σ), S⟩ _
    rename_i hx
    simp only [Big_eq_raw, rawBig, mem_sigma, mem_range, mem_product, mem_filter, mem_univ, true_and,
      mem_powersetCard] at hx
    obtain ⟨hk, hpat, _, hScard⟩ := hx
    simp only [QRset, mem_filter, mem_univ, true_and, buildQR, hScard, ↓reduceDIte]
    let e := S.orderEmbOfFin hScard
    let r : Fin 8 → Fin n := fun i =>
      if h0 : (σ i).val = 0 then ⟨0, by omega⟩
      else ⟨(e ⟨(σ i).val - 1, by omega⟩).val + 1, by omega⟩
    have hr_le : ∀ i j : Fin 8, (r i).val ≤ (r j).val ↔ (σ i).val ≤ (σ j).val := by
      intro i j
      dsimp only [r]
      by_cases hi : (σ i).val = 0 <;> by_cases hj : (σ j).val = 0
      · simp [hi, hj]
      · simp [hi, hj]
      · simp [hi, hj]
      · simp only [hi, hj, ↓reduceDIte]
        have : (e ⟨(σ i).val - 1, by omega⟩).val ≤ (e ⟨(σ j).val - 1, by omega⟩).val ↔
            (σ i).val - 1 ≤ (σ j).val - 1 := by
          have := e.le_iff_le (a := ⟨(σ i).val - 1, by omega⟩) (b := ⟨(σ j).val - 1, by omega⟩)
          simpa [Fin.le_def] using this
        omega
    have hr_ne : ∀ i j : Fin 8, (r i).val ≠ (r j).val ↔ (σ i).val ≠ (σ j).val := by
      intro i j
      constructor <;> intro h h' <;> apply h <;> have h1 := (hr_le i j) <;> have h2 := (hr_le j i) <;> omega
    refine ⟨hpat.1, ?_, fun i => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · simp [hpat.2.1]
    · have hst := hpat.2.2.2.1 i
      unfold stepOK at hst ⊢
      rcases hst with ⟨h1, h2⟩ | h | ⟨h1, h2⟩
      · left; exact ⟨h1, (hr_le _ _).mpr h2⟩
      · right; left; exact h
      · right; right; exact ⟨h1, (hr_le _ _).mpr h2⟩
    · have hnq := hpat.2.2.2.2.1 i hi
      unfold neqOK at hnq ⊢
      rcases hnq with h1 | h2
      · left; exact h1
      · right; exact (hr_ne _ _).mpr h2
    · have hnq := hpat.2.2.2.2.2 i hi
      unfold neqOK at hnq ⊢
      rcases hnq with h1 | h2
      · left; exact h1
      · right; exact (hr_ne _ _).mpr h2
open Classical in
set_option maxRecDepth 16384 in
private lemma build_inj (n : ℕ) (hn : 1 ≤ n) :
    ∀ x ∈ Big n, ∀ y ∈ Big n, buildQR n hn x = buildQR n hn y → x = y := by
  as_aux_lemma =>
    intro ⟨k1, (q1, σ1), S1⟩ _ ⟨k2, (q2, σ2), S2⟩ _ hEq
    rename_i h1 h2
    simp only [Big_eq_raw, rawBig, mem_sigma, mem_range, mem_product, mem_filter, mem_univ, true_and,
      mem_powersetCard] at h1 h2
    obtain ⟨hk1, hpat1, _, hS1⟩ := h1
    obtain ⟨hk2, hpat2, _, hS2⟩ := h2
    simp only [buildQR, hS1, hS2, ↓reduceDIte, Prod.mk.injEq] at hEq
    obtain ⟨hqEq, hrEq⟩ := hEq
    subst hqEq
    -- Recover S1 = S2 as the nonzero image of r
    have hImg : ∀ {k : ℕ} {σ : Fin 8 → Fin (k + 1)} {S : Finset (Fin (n - 1))}
        (hsurj : Function.Surjective σ) (hS : S.card = k),
        univ.filter (fun y : Fin (n - 1) => ∃ i : Fin 8,
          (if h0 : (σ i).val = 0 then (⟨0, by omega⟩ : Fin n)
           else ⟨(S.orderEmbOfFin hS ⟨(σ i).val - 1, by omega⟩).val + 1, by omega⟩).val = y.val + 1) = S := by
      intro k σ S hsurj hS
      ext y
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        have hne0 : (σ i).val ≠ 0 := by intro h0; simp [h0] at hi
        simp only [hne0, ↓reduceDIte] at hi
        have hy : S.orderEmbOfFin hS ⟨(σ i).val - 1, by omega⟩ = y := Fin.ext (by omega)
        rw [← hy]
        exact Finset.orderEmbOfFin_mem S hS _
      · intro hyS
        have hymem : y ∈ Set.range (S.orderEmbOfFin hS) := by
          rw [Finset.range_orderEmbOfFin]; exact hyS
        obtain ⟨a, ha⟩ := hymem
        obtain ⟨i, hi⟩ := hsurj ⟨a.val + 1, by omega⟩
        refine ⟨i, ?_⟩
        have hσi : (σ i).val = a.val + 1 := by rw [hi]
        simp only [hσi, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
        have ha' : (⟨a.val, by omega⟩ : Fin k) = a := Fin.ext rfl
        rw [ha', ha]
    have hS12 : S1 = S2 := by
      have h1' := hImg hpat1.2.2.1 hS1
      have h2' := hImg hpat2.2.2.1 hS2
      rw [← h1', ← h2']
      ext y
      simp only [mem_filter, mem_univ, true_and]
      constructor <;> rintro ⟨i, hi⟩ <;> refine ⟨i, ?_⟩
      · have hri := congrFun hrEq i; rw [← hri]; exact hi
      · have hri := congrFun hrEq i; rw [hri]; exact hi
    have hk12 : k1 = k2 := by rw [← hS1, ← hS2, hS12]
    subst hk12
    subst hS12
    have hσ12 : σ1 = σ2 := by
      funext i
      have hri := congrFun hrEq i
      by_cases h10 : (σ1 i).val = 0 <;> by_cases h20 : (σ2 i).val = 0
      · exact Fin.ext (by omega)
      · simp only [h10, h20, ↓reduceDIte] at hri
        have := congrArg Fin.val hri; dsimp only at this; omega
      · simp only [h10, h20, ↓reduceDIte] at hri
        have := congrArg Fin.val hri; dsimp only at this; omega
      · simp only [h10, h20, ↓reduceDIte] at hri
        have hval := congrArg Fin.val hri; dsimp only at hval
        have heEq : S1.orderEmbOfFin hS1 ⟨(σ1 i).val - 1, by omega⟩ =
            S1.orderEmbOfFin hS1 ⟨(σ2 i).val - 1, by omega⟩ := Fin.ext (by omega)
        have hinj := (S1.orderEmbOfFin hS1).injective heEq
        have := congrArg Fin.val hinj; dsimp only at this
        exact Fin.ext (by omega)
    subst hσ12
    rfl
open Classical in
set_option maxRecDepth 16384 in
private lemma build_surj (n : ℕ) (hn : 1 ≤ n) :
    ∀ y ∈ QRset n, ∃ x, ∃ _ : x ∈ Big n, buildQR n hn x = y := by
  intro ⟨q, r⟩ hqr
  simp only [QRset, mem_filter, mem_univ, true_and] at hqr
  let NZ : Finset (Fin 8) := univ.filter (fun i => (r i).val ≠ 0)
  have hNZlt : NZ.card < 8 := by
    have h0not : (0 : Fin 8) ∉ NZ := by simp [NZ, hqr.2.1]
    have hsub : NZ ⊆ univ.erase (0 : Fin 8) := by
      intro i hi; exact mem_erase.mpr ⟨fun h => h0not (h ▸ hi), mem_univ i⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin] at hle
    omega
  let S : Finset (Fin (n - 1)) :=
    univ.filter (fun y : Fin (n - 1) => ∃ i : Fin 8, (r i).val = y.val + 1)
  let k := S.card
  have hklt : k < 8 := by
    have h1 : S.card = (S.image (fun y : Fin (n - 1) => y.val + 1)).card :=
      (Finset.card_image_of_injective _ (fun a b h => Fin.ext (by omega))).symm
    have h2 : S.image (fun y : Fin (n - 1) => y.val + 1) ⊆ NZ.image (fun i => (r i).val) := by
      intro m hm
      obtain ⟨y, hyS, rfl⟩ := mem_image.mp hm
      simp only [S, mem_filter, mem_univ, true_and] at hyS
      obtain ⟨i, hi⟩ := hyS
      exact mem_image.mpr ⟨i, by simp [NZ, hi], hi⟩
    have h3 : (S.image (fun y : Fin (n - 1) => y.val + 1)).card ≤ NZ.card :=
      le_trans (Finset.card_le_card h2) Finset.card_image_le
    omega
  let σ : Fin 8 → Fin (k + 1) := fun i =>
    if h0 : (r i).val = 0 then ⟨0, by omega⟩
    else
      ⟨(S.filter (fun x => x < ⟨(r i).val - 1, by have := (r i).isLt; omega⟩)).card + 1, by
        have hsub : S.filter (fun x => x < ⟨(r i).val - 1, by have := (r i).isLt; omega⟩) ⊂ S := by
          rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
          refine ⟨⟨(r i).val - 1, by have := (r i).isLt; omega⟩, ?_, ?_⟩
          · simp only [S, mem_filter, mem_univ, true_and]; exact ⟨i, by omega⟩
          · simp
        have := Finset.card_lt_card hsub
        omega⟩
  have hσ_eval : ∀ (i : Fin 8) (hi : (r i).val ≠ 0),
      S.orderEmbOfFin rfl ⟨(σ i).val - 1, by
        have : (σ i).val ≠ 0 := by simp [σ, hi]
        have := (σ i).isLt; omega⟩ = ⟨(r i).val - 1, by have := (r i).isLt; omega⟩ := by
    intro i hi
    let y : Fin (n - 1) := ⟨(r i).val - 1, by have := (r i).isLt; omega⟩
    have hyS : y ∈ S := by simp only [S, mem_filter, mem_univ, true_and]; exact ⟨i, by dsimp [y]; omega⟩
    have hymem : y ∈ Set.range (S.orderEmbOfFin (rfl : S.card = k)) := by
      rw [Finset.range_orderEmbOfFin]; exact hyS
    obtain ⟨a, ha⟩ := hymem
    have ha_eq : a.val = (σ i).val - 1 := by
      have hcard := card_filter_lt_orderEmb S (rfl : S.card = k) a
      rw [ha] at hcard
      simp only [σ, hi, ↓reduceDIte, Nat.add_sub_cancel]
      exact hcard.symm
    have hfin : (⟨(σ i).val - 1, by
        have : (σ i).val ≠ 0 := by simp [σ, hi]
        have := (σ i).isLt; omega⟩ : Fin k) = a := Fin.ext ha_eq.symm
    rw [hfin]; exact ha
  have hσ_surj : Function.Surjective σ := by
    intro b
    rcases b with ⟨bval, hb⟩
    rcases bval with _ | b'
    · exact ⟨0, Fin.ext (by simp [σ, hqr.2.1])⟩
    · have hyS : S.orderEmbOfFin (rfl : S.card = k) ⟨b', by omega⟩ ∈ S :=
        Finset.orderEmbOfFin_mem S rfl _
      simp only [S, mem_filter, mem_univ, true_and] at hyS
      obtain ⟨i, hiEq⟩ := hyS
      change (r i).val = (S.orderEmbOfFin (rfl : S.card = k) ⟨b', by omega⟩).val + 1 at hiEq
      have hiNZ : (r i).val ≠ 0 := by omega
      refine ⟨i, Fin.ext ?_⟩
      simp only [σ, hiNZ, ↓reduceDIte]
      have hcard := card_filter_lt_orderEmb S (rfl : S.card = k) ⟨b', by omega⟩
      have hyEq : (⟨(r i).val - 1, by have := (r i).isLt; omega⟩ : Fin (n - 1)) =
          S.orderEmbOfFin (rfl : S.card = k) ⟨b', by omega⟩ := by
        apply Fin.ext
        change (r i).val - 1 = (S.orderEmbOfFin (rfl : S.card = k) ⟨b', by omega⟩).val
        omega
      rw [hyEq]
      simpa only [Fin.val_mk] using congrArg (fun x : ℕ => x + 1) hcard
  have hσ_le : ∀ i j : Fin 8, (σ i).val ≤ (σ j).val ↔ (r i).val ≤ (r j).val := by
    intro i j
    by_cases hi : (r i).val = 0 <;> by_cases hj : (r j).val = 0
    · simp [σ, hi, hj]
    · simp [σ, hi, hj]
    · simp [σ, hi, hj]
    · have h1 := hσ_eval i hi
      have h2 := hσ_eval j hj
      have hne1 : (σ i).val ≠ 0 := by simp [σ, hi]
      have hne2 : (σ j).val ≠ 0 := by simp [σ, hj]
      have he := (S.orderEmbOfFin (rfl : S.card = k)).le_iff_le
        (a := ⟨(σ i).val - 1, by have := (σ i).isLt; omega⟩)
        (b := ⟨(σ j).val - 1, by have := (σ j).isLt; omega⟩)
      rw [h1, h2] at he
      simp only [Fin.le_def] at he
      omega
  have hσ_ne : ∀ i j : Fin 8, (σ i).val ≠ (σ j).val ↔ (r i).val ≠ (r j).val := by
    intro i j
    constructor <;> intro h h' <;> apply h <;> have h1 := hσ_le i j <;> have h2 := hσ_le j i <;> omega
  refine ⟨⟨k, (q, σ), S⟩, ?_, ?_⟩
  · simp only [Big_eq_raw, rawBig, mem_sigma, mem_range, mem_product, mem_filter, mem_univ, true_and,
      mem_powersetCard]
    refine ⟨hklt, ⟨hqr.1, Fin.ext (by simp [σ, hqr.2.1]), hσ_surj, fun i => ?_, fun i hi => ?_, fun i hi => ?_⟩,
      Finset.subset_univ _, rfl⟩
    · have hst := hqr.2.2.1 i
      unfold stepOK at hst ⊢
      rcases hst with ⟨h1, h2⟩ | h | ⟨h1, h2⟩
      · left; exact ⟨h1, (hσ_le _ _).mpr h2⟩
      · right; left; exact h
      · right; right; exact ⟨h1, (hσ_le _ _).mpr h2⟩
    · have hnq := hqr.2.2.2.1 i hi
      unfold neqOK at hnq ⊢
      rcases hnq with h1 | h2
      · left; exact h1
      · right; exact (hσ_ne _ _).mpr h2
    · have hnq := hqr.2.2.2.2 i hi
      unfold neqOK at hnq ⊢
      rcases hnq with h1 | h2
      · left; exact h1
      · right; exact (hσ_ne _ _).mpr h2
  · have hSk : S.card = k := rfl
    simp only [buildQR, hSk, ↓reduceDIte, Prod.mk.injEq, true_and]
    funext i
    by_cases hi : (r i).val = 0
    · have hσ0 : (σ i).val = 0 := by simp [σ, hi]
      simp only [hσ0, ↓reduceDIte]
      exact Fin.ext hi.symm
    · have hσ0 : (σ i).val ≠ 0 := by simp [σ, hi]
      simp only [hσ0, ↓reduceDIte]
      have hev := hσ_eval i hi
      apply Fin.ext
      have hv := congrArg Fin.val hev
      change (S.orderEmbOfFin rfl ⟨(σ i).val - 1, by have := (σ i).isLt; omega⟩).val = (r i).val - 1 at hv
      change (S.orderEmbOfFin hSk ⟨(σ i).val - 1, by have := (σ i).isLt; omega⟩).val + 1 = (r i).val
      omega
open Classical in
private lemma a_eq_binom_sum_aux (n : ℕ) (hn : 1 ≤ n) :
    a n = ∑ k ∈ Finset.range 8, patCard k * Nat.choose (n - 1) k := by
  as_aux_lemma =>
    rw [a_eq_QR_card n hn]
    change (QRset n).card = _
    have hBigCard : (Big n).card = ∑ k ∈ Finset.range 8, patCard k * Nat.choose (n - 1) k := by
      rw [Big_eq_raw, rawBig, Finset.card_sigma]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rfl
    rw [← hBigCard]
    symm
    exact Finset.card_bij (s := Big n) (t := QRset n) (fun x _ => buildQR n hn x) (build_mem n hn) (build_inj n hn) (build_surj n hn)


lemma a_eq_binom_sum (n : ℕ) (hn : 1 ≤ n) :
    a n = ∑ k ∈ Finset.range 8, patCard k * Nat.choose (n - 1) k :=
  a_eq_binom_sum_aux n hn

end OctCount

namespace OctCount

def pairCount (n : ℕ) (s x2 x3 : ℤ) : ℕ :=
  if s = 0 ∨ s + x2 = 0 then 0
  else
    let lo := max (-(n : ℤ)) (s - n)
    let hi := min (n : ℤ) (s + n)
    if hi < lo then 0
    else
      let e1 := -x2
      let e2 := -(x2 + x3)
      (hi - lo + 1).toNat
        - (if lo ≤ e1 ∧ e1 ≤ hi then 1 else 0)
        - (if e2 ≠ e1 ∧ lo ≤ e2 ∧ e2 ≤ hi then 1 else 0)

private lemma pairCount_eq (n : ℕ) (s x2 x3 : ℤ) :
    pairCount n s x2 x3 =
      ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter
        (fun p => p.1 + p.2 = s ∧ p.1 + p.2 ≠ 0 ∧ p.2 + x2 ≠ 0 ∧
          p.1 + p.2 + x2 ≠ 0 ∧ p.2 + x2 + x3 ≠ 0)).card := by
  by_cases hs : s = 0 ∨ s + x2 = 0
  · simp only [pairCount, hs, ↓reduceIte]
    symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _; omega
  · simp only [pairCount, hs, ↓reduceIte]
    set lo := max (-(n : ℤ)) (s - n)
    set hi := min (n : ℤ) (s + n)
    have hbij : ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter
        (fun p => p.1 + p.2 = s ∧ p.1 + p.2 ≠ 0 ∧ p.2 + x2 ≠ 0 ∧
          p.1 + p.2 + x2 ≠ 0 ∧ p.2 + x2 + x3 ≠ 0)).card =
        ((Finset.Icc lo hi).filter (fun x1 => x1 ≠ -x2 ∧ x1 ≠ -(x2 + x3))).card := by
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [mem_filter, mem_product, mem_Icc] at hp ⊢
        refine ⟨⟨by dsimp only [lo]; omega, by dsimp only [hi]; omega⟩, by omega, by omega⟩
      · intro p1 hp1 p2 hp2 hEq
        simp only [mem_filter] at hp1 hp2
        ext <;> omega
      · intro x1 hx1
        simp only [mem_filter, mem_Icc] at hx1
        refine ⟨(s - x1, x1), ?_, rfl⟩
        simp only [mem_filter, mem_product, mem_Icc]
        dsimp only [lo, hi] at hx1
        have hlo1 : -(n : ℤ) ≤ x1 := le_trans (le_max_left _ _) hx1.1.1
        have hlo2 : s - n ≤ x1 := le_trans (le_max_right _ _) hx1.1.1
        have hhi1 : x1 ≤ n := le_trans hx1.1.2 (min_le_left _ _)
        have hhi2 : x1 ≤ s + n := le_trans hx1.1.2 (min_le_right _ _)
        refine ⟨⟨⟨by omega, by omega⟩, ⟨hlo1, hhi1⟩⟩, by omega, by omega, by omega, by omega, by omega⟩
    rw [hbij]
    by_cases hlt : hi < lo
    · simp only [hlt, ↓reduceIte]
      have hemp : Finset.Icc lo hi = ∅ := Finset.Icc_eq_empty (by omega)
      simp [hemp]
    · simp only [hlt, ↓reduceIte]
      let A := Finset.Icc lo hi
      have hcardA : A.card = (hi - lo + 1).toNat := by
        rw [Int.card_Icc]; congr 1; omega
      have hfilt : A.filter (fun x1 => x1 ≠ -x2 ∧ x1 ≠ -(x2 + x3)) =
          (A.erase (-x2)).erase (-(x2 + x3)) := by
        ext x; simp only [mem_filter, mem_erase]; tauto
      rw [hfilt]
      by_cases h1 : lo ≤ -x2 ∧ -x2 ≤ hi
      · have hm1 : -x2 ∈ A := mem_Icc.mpr h1
        by_cases h2 : -(x2 + x3) ≠ -x2 ∧ lo ≤ -(x2 + x3) ∧ -(x2 + x3) ≤ hi
        · have hm2 : -(x2 + x3) ∈ A.erase (-x2) := mem_erase.mpr ⟨h2.1, mem_Icc.mpr h2.2⟩
          rw [Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem hm1, hcardA]
          simp only [h1, h2.2.1, h2.2.2, and_self, and_true, ↓reduceIte]
          split_ifs <;> simp_all
        · have hnm2 : -(x2 + x3) ∉ A.erase (-x2) := by
            intro hm; rw [mem_erase, mem_Icc] at hm; exact h2 hm
          rw [Finset.erase_eq_of_notMem hnm2, Finset.card_erase_of_mem hm1, hcardA]
          simp only [h1, h2, and_self, ↓reduceIte, Nat.sub_zero]
      · have hnm1 : -x2 ∉ A := by intro hm; exact h1 (mem_Icc.mp hm)
        rw [Finset.erase_eq_of_notMem hnm1]
        by_cases h2 : -(x2 + x3) ≠ -x2 ∧ lo ≤ -(x2 + x3) ∧ -(x2 + x3) ≤ hi
        · have hm2 : -(x2 + x3) ∈ A := mem_Icc.mpr h2.2
          rw [Finset.card_erase_of_mem hm2, hcardA]
          simp only [h1, h2.2.1, h2.2.2, and_self, and_true, ↓reduceIte, Nat.sub_zero]
          split_ifs <;> simp_all
        · have hnm2 : -(x2 + x3) ∉ A := by
            intro hm; apply h2
            have hm' := mem_Icc.mp hm
            exact ⟨fun heq => h1 (heq ▸ hm'), hm'⟩
          rw [Finset.erase_eq_of_notMem hnm2, hcardA]
          simp only [h1, h2, ↓reduceIte, Nat.sub_zero]

def rangeInt (a b : ℤ) : List ℤ :=
  if b < a then [] else (List.range (b - a + 1).toNat).map (fun (i : ℕ) => a + (i : ℤ))

private lemma sum_map_range (a : ℤ) (k : ℕ) (f : ℤ → ℕ) :
    (((List.range k).map fun (i : ℕ) => a + (i : ℤ)).map f).sum =
      ∑ x ∈ Finset.Ico a (a + k), f x := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.map_map] at ih ⊢
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_singleton, List.sum_singleton, Nat.cast_add, Nat.cast_one]
    have hico : Finset.Ico a (a + ((k : ℤ) + 1)) = insert (a + k) (Finset.Ico a (a + k)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hico, Finset.sum_insert (by simp), add_comm]
    rfl

private lemma sum_rangeInt (a b : ℤ) (f : ℤ → ℕ) :
    ((rangeInt a b).map f).sum = ∑ x ∈ Finset.Icc a b, f x := by
  unfold rangeInt
  by_cases h : b < a
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty (not_le.mpr h)
    simp [h]
  · simp only [h, ↓reduceIte]
    rw [sum_map_range]
    congr 1
    ext x
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega

def side (n : ℕ) (u v t : ℤ) : ℕ :=
  ((rangeInt (-(n : ℤ)) n).map fun z =>
    if z + u = 0 ∨ z + u + v = 0 then 0 else pairCount n (t-u-z) z u).sum

def fastA (n : ℕ) : ℕ :=
  ((rangeInt (-(n : ℤ)) n).map fun u =>
    ((rangeInt (-(n : ℤ)) n).map fun v =>
      if u+v=0 then 0 else
        ((rangeInt (-(4*(n : ℤ))) (4*(n : ℤ))).map fun t =>
          side n u v t * side n v u (-t)).sum).sum).sum

private lemma side_eq (n : ℕ) (u v t : ℤ) :
    side n u v t =
      ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter
        (fun p => p.1 + p.2.1 + p.2.2 + u = t ∧ p.1 + p.2.1 ≠ 0 ∧ p.2.1 + p.2.2 ≠ 0 ∧
          p.2.2 + u ≠ 0 ∧ p.1 + p.2.1 + p.2.2 ≠ 0 ∧ p.2.1 + p.2.2 + u ≠ 0 ∧
          p.2.2 + u + v ≠ 0)).card := by
  unfold side
  rw [sum_rangeInt]
  let I := Finset.Icc (-(n : ℤ)) n
  have hpart : (I ×ˢ I ×ˢ I).filter (fun p => p.1 + p.2.1 + p.2.2 + u = t ∧ p.1 + p.2.1 ≠ 0 ∧
      p.2.1 + p.2.2 ≠ 0 ∧ p.2.2 + u ≠ 0 ∧ p.1 + p.2.1 + p.2.2 ≠ 0 ∧
      p.2.1 + p.2.2 + u ≠ 0 ∧ p.2.2 + u + v ≠ 0) =
      I.biUnion (fun z =>
        if z + u = 0 ∨ z + u + v = 0 then ∅
        else ((I ×ˢ I).filter (fun q => q.1 + q.2 = t-u-z ∧ q.1 + q.2 ≠ 0 ∧ q.2 + z ≠ 0 ∧
          q.1 + q.2 + z ≠ 0 ∧ q.2 + z + u ≠ 0)).image (fun q => (q.1, q.2, z))) := by
    ext ⟨a, b, z⟩
    simp only [mem_filter, mem_product, mem_biUnion]
    constructor
    · rintro ⟨⟨ha, hb, hz⟩, ht, hab, hbz, hzu, habz, hbzu, hzuv⟩
      refine ⟨z, hz, ?_⟩
      simp only [hzu, hzuv, or_self, ↓reduceIte, mem_image, mem_filter, mem_product]
      exact ⟨(a, b), ⟨⟨ha, hb⟩, by omega, hab, hbz, habz, hbzu⟩, rfl⟩
    · rintro ⟨z', hz', hmem⟩
      split_ifs at hmem with hc
      · simp at hmem
      · simp only [mem_image, mem_filter, mem_product, Prod.mk.injEq] at hmem
        obtain ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hsum, hab, hbz, habz, hbzu⟩, rfl, rfl, rfl⟩ := hmem
        push Not at hc
        exact ⟨⟨ha, hb, hz'⟩, by omega, hab, hbz, hc.1, habz, hbzu, hc.2⟩
  rw [hpart, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro z _
    split_ifs with hc
    · simp
    · rw [Finset.card_image_of_injective _ (fun q1 q2 h => by
        simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1)]
      exact pairCount_eq n (t-u-z) z u
  · intro a _ b _ hab
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p h1 h2
    dsimp only at h1 h2
    split_ifs at h1 <;> split_ifs at h2 <;> try simp only [Finset.notMem_empty] at *
    simp only [mem_image] at h1 h2
    obtain ⟨⟨x,y⟩,_,rfl⟩ := h1
    obtain ⟨⟨x,y⟩,_,heq⟩ := h2
    have hh := congrArg (fun p : ℤ × ℤ × ℤ => p.2.2) heq
    exact hab hh.symm

private lemma count_sum_fin8 (x : Fin 8 → ℤ) : ∑ i, x i =
    x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 := by
  simp [Fin.sum_univ_succ, add_assoc]

open Classical in
theorem a_eq_fastA (n : ℕ) : OMA.S_oeis_a200435.a n = fastA n := by
  let I := Finset.Icc (-(n : ℤ)) n
  let T := Finset.Icc (-(4*(n : ℤ))) (4*(n : ℤ))
  let Box : Finset (Fin 8 → ℤ) := Fintype.piFinset (fun _ => I)
  let Valid (x : Fin 8 → ℤ) : Prop :=
    (∀ i, -(n : ℤ) ≤ x i ∧ x i ≤ n) ∧ ∑ i, x i = 0 ∧
      (∀ (i : ℕ) (h : i + 1 < 8), x ⟨i, by omega⟩ + x ⟨i + 1, h⟩ ≠ 0) ∧
      (∀ (i : ℕ) (h : i + 2 < 8), x ⟨i, by omega⟩ + x ⟨i + 1, by omega⟩ + x ⟨i + 2, h⟩ ≠ 0)
  have ha : OMA.S_oeis_a200435.a n = (Box.filter Valid).card := by
    unfold OMA.S_oeis_a200435.a
    change Set.ncard {x | Valid x} = _
    have heq : {x | Valid x} = (Box.filter Valid : Set (Fin 8 → ℤ)) := by
      ext x
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_filter, Box, Fintype.mem_piFinset, I, mem_Icc]
      exact ⟨fun h => ⟨h.1,h⟩, fun h => h.2⟩
    rw [heq, Set.ncard_coe_finset]
  rw [ha]
  let Left (u v t : ℤ) := (I ×ˢ I ×ˢ I).filter
      (fun p => p.1 + p.2.1 + p.2.2 + u = t ∧ p.1 + p.2.1 ≠ 0 ∧
        p.2.1 + p.2.2 ≠ 0 ∧ p.2.2 + u ≠ 0 ∧ p.1 + p.2.1 + p.2.2 ≠ 0 ∧
        p.2.1 + p.2.2 + u ≠ 0 ∧ p.2.2 + u + v ≠ 0)
  have hRHS : fastA n = (I.sigma fun u => (I.filter fun v => u+v ≠ 0).sigma fun v =>
      T.sigma fun t => Left u v t ×ˢ Left v u (-t)).card := by
    unfold fastA
    simp only [sum_rangeInt]
    rw [Finset.card_sigma]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.card_sigma, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases huv : u+v=0
    · simp [huv]
    · simp only [if_neg huv, if_pos huv]
      rw [Finset.card_sigma]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.card_product, side_eq, side_eq]
  rw [hRHS]
  refine Finset.card_bij
    (fun x _ => ⟨x 3, ⟨x 4, ⟨x 0+x 1+x 2+x 3, ((x 0,x 1,x 2), (x 7,x 6,x 5))⟩⟩⟩) ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, Box, Fintype.mem_piFinset, I, mem_Icc] at hx
    obtain ⟨hb, _, hsum, hp, ht⟩ := hx
    rw [count_sum_fin8] at hsum
    have p0 := hp 0 (by omega); have p1 := hp 1 (by omega); have p2 := hp 2 (by omega)
    have p3 := hp 3 (by omega); have p4 := hp 4 (by omega); have p5 := hp 5 (by omega); have p6 := hp 6 (by omega)
    have t0 := ht 0 (by omega); have t1 := ht 1 (by omega); have t2 := ht 2 (by omega)
    have t3 := ht 3 (by omega); have t4 := ht 4 (by omega); have t5 := ht 5 (by omega)
    change x 0 + x 1 ≠ 0 at p0
    change x 1 + x 2 ≠ 0 at p1
    change x 2 + x 3 ≠ 0 at p2
    change x 3 + x 4 ≠ 0 at p3
    change x 4 + x 5 ≠ 0 at p4
    change x 5 + x 6 ≠ 0 at p5
    change x 6 + x 7 ≠ 0 at p6
    change x 0 + x 1 + x 2 ≠ 0 at t0
    change x 1 + x 2 + x 3 ≠ 0 at t1
    change x 2 + x 3 + x 4 ≠ 0 at t2
    change x 3 + x 4 + x 5 ≠ 0 at t3
    change x 4 + x 5 + x 6 ≠ 0 at t4
    change x 5 + x 6 + x 7 ≠ 0 at t5
    have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
    have h4 := hb 4; have h5 := hb 5; have h6 := hb 6; have h7 := hb 7
    simp only [mem_sigma, mem_filter, mem_product, Left, I, T, mem_Icc]
    refine ⟨h3, ⟨h4,p3⟩, ⟨by omega,by omega⟩,
      ⟨⟨h0,h1,h2⟩, trivial,p0,p1,p2,t0,t1,t2⟩,
      ⟨⟨h7,h6,h5⟩, by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩⟩
  · intro x1 hx1 x2 hx2 heq
    simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at heq
    obtain ⟨h3,h4,_,⟨h0,h1,h2⟩,⟨h7,h6,h5⟩⟩ := heq
    funext i; fin_cases i <;> assumption
  · rintro ⟨u,⟨v,⟨t,⟨⟨a0,a1,a2⟩,⟨a7,a6,a5⟩⟩⟩⟩⟩ hmem
    simp only [mem_sigma, mem_filter, mem_product, Left, I, T, mem_Icc] at hmem
    obtain ⟨h3,⟨h4,p3⟩,_,⟨⟨h0,h1,h2⟩,htL,p0,p1,p2,t0,t1,t2⟩,
      ⟨⟨h7,h6,h5⟩,htR,p6,p5,p4,t5,t4,t3⟩⟩ := hmem
    let x : Fin 8 → ℤ := fun i =>
      match i.val with
      | 0 => a0 | 1 => a1 | 2 => a2 | 3 => u | 4 => v | 5 => a5 | 6 => a6 | _ => a7
    refine ⟨x, ?_, ?_⟩
    · simp only [mem_filter, Box, Fintype.mem_piFinset, I, mem_Icc, Valid]
      refine ⟨(fun i => ?_), (fun i => ?_), ?_, ?_, ?_⟩
      · fin_cases i <;> dsimp [x] <;> omega
      · fin_cases i <;> dsimp [x] <;> omega
      · rw [count_sum_fin8]; norm_num [x]; omega
      · intro i hi
        have hi' : i < 7 := by omega
        interval_cases i <;> norm_num [x] <;> omega
      · intro i hi
        have hi' : i < 6 := by omega
        interval_cases i <;> norm_num [x] <;> omega
    · simp [x, htL]

def base (n : ℕ) (u t : ℤ) : ℕ :=
  ((rangeInt (-(n : ℤ)) n).map fun z =>
    if z + u = 0 then 0 else pairCount n (t-u-z) z u).sum

theorem side_eq_base (n : ℕ) (u v t : ℤ) :
    side n u v t = base n u t -
      (if -(n : ℤ) ≤ -(u+v) ∧ -(u+v) ≤ n ∧ -(u+v)+u ≠ 0 then
        pairCount n (t-u-(-(u+v))) (-(u+v)) u else 0) := by
  unfold side base
  rw [sum_rangeInt, sum_rangeInt]
  let I := Finset.Icc (-(n : ℤ)) n
  have hsum : (∑ z ∈ I, if z+u=0 then 0 else pairCount n (t-u-z) z u) =
      (∑ z ∈ I, if z+u=0 ∨ z+u+v=0 then 0 else pairCount n (t-u-z) z u) +
      (∑ z ∈ I, if z=-(u+v) then (if z+u=0 then 0 else pairCount n (t-u-z) z u) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z hz
    split_ifs <;> omega
  rw [Finset.sum_ite_eq'] at hsum
  dsimp [I] at hsum
  simp only [Finset.mem_Icc] at hsum
  split_ifs at hsum ⊢ <;> simp_all


def cachedSide (n : ℕ) (tab : ℤ → ℤ → ℕ) (u v t : ℤ) : ℕ :=
  tab u t - (if -(n : ℤ) ≤ -(u+v) ∧ -(u+v) ≤ n ∧ -(u+v)+u ≠ 0 then
    pairCount n (t-u-(-(u+v))) (-(u+v)) u else 0)

def cachedA (n : ℕ) (tab : ℤ → ℤ → ℕ) : ℕ :=
  ((rangeInt (-(n : ℤ)) n).map fun u =>
    ((rangeInt (-(n : ℤ)) n).map fun v =>
      if u+v=0 then 0 else
        ((rangeInt (-(4*(n : ℤ))) (4*(n : ℤ))).map fun t =>
          cachedSide n tab u v t * cachedSide n tab v u (-t)).sum).sum).sum

theorem fastA_eq_cached (n : ℕ) (tab : ℤ → ℤ → ℕ)
    (h : ∀ u ∈ Finset.Icc (-(n : ℤ)) n,
      ∀ t ∈ Finset.Icc (-(4*(n : ℤ))) (4*(n : ℤ)), tab u t = base n u t) :
    fastA n = cachedA n tab := by
  unfold fastA cachedA
  simp only [sum_rangeInt]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  split_ifs with hc
  · rfl
  · apply Finset.sum_congr rfl
    intro t ht
    have hnt : -t ∈ Finset.Icc (-(4*(n : ℤ))) (4*(n : ℤ)) := by
      simp only [Finset.mem_Icc] at ht ⊢
      omega
    rw [side_eq_base, side_eq_base]
    simp only [cachedSide, h u hu t ht, h v hv (-t) hnt]

def table1 : List (List ℕ) := [
  [1, 3, 1, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 0, 2, 1, 0],
  [0, 0, 0, 0, 0, 0, 1, 3, 1]
]

def tab1 (u t : ℤ) : ℕ :=
  (table1.getD (u+1).toNat []).getD (t+4).toNat 0

private theorem table1_correct :
    ∀ u ∈ Finset.Icc (-1 : ℤ) 1, ∀ t ∈ Finset.Icc (-4 : ℤ) 4,
      tab1 u t = base 1 u t  := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem cached1_value : cachedA 1 tab1 = 0 := by decide +kernel

theorem fast1_value : fastA 1 = 0 := by
  rw [fastA_eq_cached 1 tab1 table1_correct]
  exact cached1_value

def table2 : List (List ℕ) := [
  [1, 3, 6, 10, 6, 8, 0, 5, 4, 4, 1, 1, 0, 0, 0, 0, 0],
  [0, 1, 3, 6, 9, 5, 5, 0, 6, 1, 4, 4, 2, 1, 0, 0, 0],
  [0, 0, 1, 3, 5, 8, 4, 6, 0, 6, 4, 8, 5, 3, 1, 0, 0],
  [0, 0, 0, 1, 2, 4, 4, 1, 6, 0, 5, 5, 9, 6, 3, 1, 0],
  [0, 0, 0, 0, 0, 1, 1, 4, 4, 5, 0, 8, 6, 10, 6, 3, 1]
]

def tab2 (u t : ℤ) : ℕ :=
  (table2.getD (u+2).toNat []).getD (t+8).toNat 0

private theorem table2_correct :
    ∀ u ∈ Finset.Icc (-2 : ℤ) 2, ∀ t ∈ Finset.Icc (-8 : ℤ) 8,
      tab2 u t = base 2 u t  := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem cached2_value : cachedA 2 tab2 = 1928 := by decide +kernel

theorem fast2_value : fastA 2 = 1928 := by
  rw [fastA_eq_cached 2 tab2 table2_correct]
  exact cached2_value

def table3 : List (List ℕ) := [
  [1, 3, 6, 10, 15, 21, 15, 19, 21, 0, 17, 13, 12, 12, 7, 3, 3, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 3, 6, 10, 15, 20, 14, 18, 17, 0, 15, 16, 7, 12, 7, 7, 4, 2, 1, 0, 0, 0, 0, 0],
  [0, 0, 1, 3, 6, 10, 14, 19, 13, 13, 15, 0, 18, 11, 7, 12, 12, 8, 5, 3, 1, 0, 0, 0, 0],
  [0, 0, 0, 1, 3, 6, 9, 13, 18, 12, 16, 18, 0, 18, 16, 12, 18, 13, 9, 6, 3, 1, 0, 0, 0],
  [0, 0, 0, 0, 1, 3, 5, 8, 12, 12, 7, 11, 18, 0, 15, 13, 13, 19, 14, 10, 6, 3, 1, 0, 0],
  [0, 0, 0, 0, 0, 1, 2, 4, 7, 7, 12, 7, 16, 15, 0, 17, 18, 14, 20, 15, 10, 6, 3, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 3, 3, 7, 12, 12, 13, 17, 0, 21, 19, 15, 21, 15, 10, 6, 3, 1]
]

def tab3 (u t : ℤ) : ℕ :=
  (table3.getD (u+3).toNat []).getD (t+12).toNat 0

private theorem table3_correct :
    ∀ u ∈ Finset.Icc (-3 : ℤ) 3, ∀ t ∈ Finset.Icc (-12 : ℤ) 12,
      tab3 u t = base 3 u t  := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem cached3_value : cachedA 3 tab3 = 50592 := by decide +kernel

theorem fast3_value : fastA 3 = 50592 := by
  rw [fastA_eq_cached 3 tab3 table3_correct]
  exact cached3_value

def table4 : List (List ℕ) := [
  [1, 3, 6, 10, 15, 21, 28, 36, 28, 34, 38, 40, 0, 35, 31, 25, 24, 24, 17, 11, 6, 6, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 3, 6, 10, 15, 21, 28, 35, 27, 33, 37, 35, 0, 33, 29, 30, 17, 24, 17, 11, 11, 7, 4, 2, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 3, 6, 10, 15, 21, 27, 34, 26, 32, 31, 33, 0, 31, 34, 23, 17, 24, 17, 17, 12, 8, 5, 3, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 3, 6, 10, 15, 20, 26, 33, 25, 25, 29, 31, 0, 36, 27, 23, 17, 24, 24, 18, 13, 9, 6, 3, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 3, 6, 10, 14, 19, 25, 32, 24, 30, 34, 36, 0, 36, 34, 30, 24, 32, 25, 19, 14, 10, 6, 3, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 3, 6, 9, 13, 18, 24, 24, 17, 23, 27, 36, 0, 31, 29, 25, 25, 33, 26, 20, 15, 10, 6, 3, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 3, 5, 8, 12, 17, 17, 24, 17, 23, 34, 31, 0, 33, 31, 32, 26, 34, 27, 21, 15, 10, 6, 3, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 2, 4, 7, 11, 11, 17, 24, 17, 30, 29, 33, 0, 35, 37, 33, 27, 35, 28, 21, 15, 10, 6, 3, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 6, 11, 17, 24, 24, 25, 31, 35, 0, 40, 38, 34, 28, 36, 28, 21, 15, 10, 6, 3, 1]
]

def tab4 (u t : ℤ) : ℕ :=
  (table4.getD (u+4).toNat []).getD (t+16).toNat 0

private theorem table4_correct :
    ∀ u ∈ Finset.Icc (-4 : ℤ) 4, ∀ t ∈ Finset.Icc (-16 : ℤ) 16,
      tab4 u t = base 4 u t  := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem cached4_value : cachedA 4 tab4 = 473034 := by decide +kernel

theorem fast4_value : fastA 4 = 473034 := by
  rw [fastA_eq_cached 4 tab4 table4_correct]
  exact cached4_value

def table5 : List (List ℕ) := [
  [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 45, 53, 59, 63, 65, 0, 59, 55, 49, 41, 40, 40, 31, 23, 16, 10, 10, 6, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 44, 52, 58, 62, 59, 0, 57, 53, 47, 48, 31, 40, 31, 23, 16, 16, 11, 7, 4, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 44, 53, 43, 51, 57, 55, 57, 0, 55, 51, 54, 39, 31, 40, 31, 23, 23, 17, 12, 8, 5, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 3, 6, 10, 15, 21, 28, 35, 43, 52, 42, 50, 49, 53, 55, 0, 53, 58, 45, 39, 31, 40, 31, 31, 24, 18, 13, 9, 6, 3, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 3, 6, 10, 15, 21, 27, 34, 42, 51, 41, 41, 47, 51, 53, 0, 60, 49, 45, 39, 31, 40, 40, 32, 25, 19, 14, 10, 6, 3, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 3, 6, 10, 15, 20, 26, 33, 41, 50, 40, 48, 54, 58, 60, 0, 60, 58, 54, 48, 40, 50, 41, 33, 26, 20, 15, 10, 6, 3, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 14, 19, 25, 32, 40, 40, 31, 39, 45, 49, 60, 0, 53, 51, 47, 41, 41, 51, 42, 34, 27, 21, 15, 10, 6, 3, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 9, 13, 18, 24, 31, 31, 40, 31, 39, 45, 58, 53, 0, 55, 53, 49, 50, 42, 52, 43, 35, 28, 21, 15, 10, 6, 3, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 5, 8, 12, 17, 23, 23, 31, 40, 31, 39, 54, 51, 55, 0, 57, 55, 57, 51, 43, 53, 44, 36, 28, 21, 15, 10, 6, 3, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 4, 7, 11, 16, 16, 23, 31, 40, 31, 48, 47, 53, 57, 0, 59, 62, 58, 52, 44, 54, 45, 36, 28, 21, 15, 10, 6, 3, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 10, 16, 23, 31, 40, 40, 41, 49, 55, 59, 0, 65, 63, 59, 53, 45, 55, 45, 36, 28, 21, 15, 10, 6, 3, 1]
]

def tab5 (u t : ℤ) : ℕ :=
  (table5.getD (u+5).toNat []).getD (t+20).toNat 0

private theorem table5_correct :
    ∀ u ∈ Finset.Icc (-5 : ℤ) 5, ∀ t ∈ Finset.Icc (-20 : ℤ) 20,
      tab5 u t = base 5 u t  := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem cached5_value : cachedA 5 tab5 = 2591502 := by decide +kernel

theorem fast5_value : fastA 5 = 2591502 := by
  rw [fastA_eq_cached 5 tab5 table5_correct]
  exact cached5_value

def table6 : List (List ℕ) := [
  [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 66, 76, 84, 90, 94, 96, 0, 89, 85, 79, 71, 61, 60, 60, 49, 39, 30, 22, 15, 15, 10, 6, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 65, 75, 83, 89, 93, 89, 0, 87, 83, 77, 69, 70, 49, 60, 49, 39, 30, 22, 22, 16, 11, 7, 4, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 76, 64, 74, 82, 88, 85, 87, 0, 85, 81, 75, 78, 59, 49, 60, 49, 39, 30, 30, 23, 17, 12, 8, 5, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 64, 75, 63, 73, 81, 79, 83, 85, 0, 83, 79, 84, 67, 59, 49, 60, 49, 39, 39, 31, 24, 18, 13, 9, 6, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 44, 53, 63, 74, 62, 72, 71, 77, 81, 83, 0, 81, 88, 73, 67, 59, 49, 60, 49, 49, 40, 32, 25, 19, 14, 10, 6, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 3, 6, 10, 15, 21, 28, 35, 43, 52, 62, 73, 61, 61, 69, 75, 79, 81, 0, 90, 77, 73, 67, 59, 49, 60, 60, 50, 41, 33, 26, 20, 15, 10, 6, 3, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 15, 21, 27, 34, 42, 51, 61, 72, 60, 70, 78, 84, 88, 90, 0, 90, 88, 84, 78, 70, 60, 72, 61, 51, 42, 34, 27, 21, 15, 10, 6, 3, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 15, 20, 26, 33, 41, 50, 60, 60, 49, 59, 67, 73, 77, 90, 0, 81, 79, 75, 69, 61, 61, 73, 62, 52, 43, 35, 28, 21, 15, 10, 6, 3, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 14, 19, 25, 32, 40, 49, 49, 60, 49, 59, 67, 73, 88, 81, 0, 83, 81, 77, 71, 72, 62, 74, 63, 53, 44, 36, 28, 21, 15, 10, 6, 3, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 9, 13, 18, 24, 31, 39, 39, 49, 60, 49, 59, 67, 84, 79, 83, 0, 85, 83, 79, 81, 73, 63, 75, 64, 54, 45, 36, 28, 21, 15, 10, 6, 3, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 5, 8, 12, 17, 23, 30, 30, 39, 49, 60, 49, 59, 78, 75, 81, 85, 0, 87, 85, 88, 82, 74, 64, 76, 65, 55, 45, 36, 28, 21, 15, 10, 6, 3, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 4, 7, 11, 16, 22, 22, 30, 39, 49, 60, 49, 70, 69, 77, 83, 87, 0, 89, 93, 89, 83, 75, 65, 77, 66, 55, 45, 36, 28, 21, 15, 10, 6, 3, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 15, 15, 22, 30, 39, 49, 60, 60, 61, 71, 79, 85, 89, 0, 96, 94, 90, 84, 76, 66, 78, 66, 55, 45, 36, 28, 21, 15, 10, 6, 3, 1]
]

def tab6 (u t : ℤ) : ℕ :=
  (table6.getD (u+6).toNat []).getD (t+24).toNat 0

private theorem table6_correct :
    ∀ u ∈ Finset.Icc (-6 : ℤ) 6, ∀ t ∈ Finset.Icc (-24 : ℤ) 24,
      tab6 u t = base 6 u t  := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem cached6_value : cachedA 6 tab6 = 10217182 := by decide +kernel

theorem fast6_value : fastA 6 = 10217182 := by
  rw [fastA_eq_cached 6 tab6 table6_correct]
  exact cached6_value

def table7 : List (List ℕ) := [
  [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 91, 103, 113, 121, 127, 131, 133, 0, 125, 121, 115, 107, 97, 85, 84, 84, 71, 59, 48, 38, 29, 21, 21, 15, 10, 6, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 90, 102, 112, 120, 126, 130, 125, 0, 123, 119, 113, 105, 95, 96, 71, 84, 71, 59, 48, 38, 29, 29, 22, 16, 11, 7, 4, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 103, 89, 101, 111, 119, 125, 121, 123, 0, 121, 117, 111, 103, 106, 83, 71, 84, 71, 59, 48, 38, 38, 30, 23, 17, 12, 8, 5, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 89, 102, 88, 100, 110, 118, 115, 119, 121, 0, 119, 115, 109, 114, 93, 83, 71, 84, 71, 59, 48, 48, 39, 31, 24, 18, 13, 9, 6, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 76, 88, 101, 87, 99, 109, 107, 113, 117, 119, 0, 117, 113, 120, 101, 93, 83, 71, 84, 71, 59, 59, 49, 40, 32, 25, 19, 14, 10, 6, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 64, 75, 87, 100, 86, 98, 97, 105, 111, 115, 117, 0, 115, 124, 107, 101, 93, 83, 71, 84, 71, 71, 60, 50, 41, 33, 26, 20, 15, 10, 6, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 44, 53, 63, 74, 86, 99, 85, 85, 95, 103, 109, 113, 115, 0, 126, 111, 107, 101, 93, 83, 71, 84, 84, 72, 61, 51, 42, 34, 27, 21, 15, 10, 6, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 15, 21, 28, 35, 43, 52, 62, 73, 85, 98, 84, 96, 106, 114, 120, 124, 126, 0, 126, 124, 120, 114, 106, 96, 84, 98, 85, 73, 62, 52, 43, 35, 28, 21, 15, 10, 6, 3, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 15, 21, 27, 34, 42, 51, 61, 72, 84, 84, 71, 83, 93, 101, 107, 111, 126, 0, 115, 113, 109, 103, 95, 85, 85, 99, 86, 74, 63, 53, 44, 36, 28, 21, 15, 10, 6, 3, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 15, 20, 26, 33, 41, 50, 60, 71, 71, 84, 71, 83, 93, 101, 107, 124, 115, 0, 117, 115, 111, 105, 97, 98, 86, 100, 87, 75, 64, 54, 45, 36, 28, 21, 15, 10, 6, 3, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 14, 19, 25, 32, 40, 49, 59, 59, 71, 84, 71, 83, 93, 101, 120, 113, 117, 0, 119, 117, 113, 107, 109, 99, 87, 101, 88, 76, 65, 55, 45, 36, 28, 21, 15, 10, 6, 3, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 9, 13, 18, 24, 31, 39, 48, 48, 59, 71, 84, 71, 83, 93, 114, 109, 115, 119, 0, 121, 119, 115, 118, 110, 100, 88, 102, 89, 77, 66, 55, 45, 36, 28, 21, 15, 10, 6, 3, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 5, 8, 12, 17, 23, 30, 38, 38, 48, 59, 71, 84, 71, 83, 106, 103, 111, 117, 121, 0, 123, 121, 125, 119, 111, 101, 89, 103, 90, 78, 66, 55, 45, 36, 28, 21, 15, 10, 6, 3, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 4, 7, 11, 16, 22, 29, 29, 38, 48, 59, 71, 84, 71, 96, 95, 105, 113, 119, 123, 0, 125, 130, 126, 120, 112, 102, 90, 104, 91, 78, 66, 55, 45, 36, 28, 21, 15, 10, 6, 3, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 15, 21, 21, 29, 38, 48, 59, 71, 84, 84, 85, 97, 107, 115, 121, 125, 0, 133, 131, 127, 121, 113, 103, 91, 105, 91, 78, 66, 55, 45, 36, 28, 21, 15, 10, 6, 3, 1]
]

def tab7 (u t : ℤ) : ℕ :=
  (table7.getD (u+7).toNat []).getD (t+28).toNat 0

private theorem table7_correct :
    ∀ u ∈ Finset.Icc (-7 : ℤ) 7, ∀ t ∈ Finset.Icc (-28 : ℤ) 28,
      tab7 u t = base 7 u t  := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem cached7_value : cachedA 7 tab7 = 32233938 := by decide +kernel

theorem fast7_value : fastA 7 = 32233938 := by
  rw [fastA_eq_cached 7 tab7 table7_correct]
  exact cached7_value

def table8 : List (List ℕ) := [
  [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 120, 134, 146, 156, 164, 170, 174, 176, 0, 167, 163, 157, 149, 139, 127, 113, 112, 112, 97, 83, 70, 58, 47, 37, 28, 28, 21, 15, 10, 6, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 119, 133, 145, 155, 163, 169, 173, 167, 0, 165, 161, 155, 147, 137, 125, 126, 97, 112, 97, 83, 70, 58, 47, 37, 37, 29, 22, 16, 11, 7, 4, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 134, 118, 132, 144, 154, 162, 168, 163, 165, 0, 163, 159, 153, 145, 135, 138, 111, 97, 112, 97, 83, 70, 58, 47, 47, 38, 30, 23, 17, 12, 8, 5, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 118, 133, 117, 131, 143, 153, 161, 157, 161, 163, 0, 161, 157, 151, 143, 148, 123, 111, 97, 112, 97, 83, 70, 58, 58, 48, 39, 31, 24, 18, 13, 9, 6, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 103, 117, 132, 116, 130, 142, 152, 149, 155, 159, 161, 0, 159, 155, 149, 156, 133, 123, 111, 97, 112, 97, 83, 70, 70, 59, 49, 40, 32, 25, 19, 14, 10, 6, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 89, 102, 116, 131, 115, 129, 141, 139, 147, 153, 157, 159, 0, 157, 153, 162, 141, 133, 123, 111, 97, 112, 97, 83, 83, 71, 60, 50, 41, 33, 26, 20, 15, 10, 6, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 76, 88, 101, 115, 130, 114, 128, 127, 137, 145, 151, 155, 157, 0, 155, 166, 147, 141, 133, 123, 111, 97, 112, 97, 97, 84, 72, 61, 51, 42, 34, 27, 21, 15, 10, 6, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 64, 75, 87, 100, 114, 129, 113, 113, 125, 135, 143, 149, 153, 155, 0, 168, 151, 147, 141, 133, 123, 111, 97, 112, 112, 98, 85, 73, 62, 52, 43, 35, 28, 21, 15, 10, 6, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 15, 21, 28, 36, 44, 53, 63, 74, 86, 99, 113, 128, 112, 126, 138, 148, 156, 162, 166, 168, 0, 168, 166, 162, 156, 148, 138, 126, 112, 128, 113, 99, 86, 74, 63, 53, 44, 36, 28, 21, 15, 10, 6, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 15, 21, 28, 35, 43, 52, 62, 73, 85, 98, 112, 112, 97, 111, 123, 133, 141, 147, 151, 168, 0, 155, 153, 149, 143, 135, 125, 113, 113, 129, 114, 100, 87, 75, 64, 54, 45, 36, 28, 21, 15, 10, 6, 3, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 15, 21, 27, 34, 42, 51, 61, 72, 84, 97, 97, 112, 97, 111, 123, 133, 141, 147, 166, 155, 0, 157, 155, 151, 145, 137, 127, 128, 114, 130, 115, 101, 88, 76, 65, 55, 45, 36, 28, 21, 15, 10, 6, 3, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 15, 20, 26, 33, 41, 50, 60, 71, 83, 83, 97, 112, 97, 111, 123, 133, 141, 162, 153, 157, 0, 159, 157, 153, 147, 139, 141, 129, 115, 131, 116, 102, 89, 77, 66, 55, 45, 36, 28, 21, 15, 10, 6, 3, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 14, 19, 25, 32, 40, 49, 59, 70, 70, 83, 97, 112, 97, 111, 123, 133, 156, 149, 155, 159, 0, 161, 159, 155, 149, 152, 142, 130, 116, 132, 117, 103, 90, 78, 66, 55, 45, 36, 28, 21, 15, 10, 6, 3, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 9, 13, 18, 24, 31, 39, 48, 58, 58, 70, 83, 97, 112, 97, 111, 123, 148, 143, 151, 157, 161, 0, 163, 161, 157, 161, 153, 143, 131, 117, 133, 118, 104, 91, 78, 66, 55, 45, 36, 28, 21, 15, 10, 6, 3, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 5, 8, 12, 17, 23, 30, 38, 47, 47, 58, 70, 83, 97, 112, 97, 111, 138, 135, 145, 153, 159, 163, 0, 165, 163, 168, 162, 154, 144, 132, 118, 134, 119, 105, 91, 78, 66, 55, 45, 36, 28, 21, 15, 10, 6, 3, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 4, 7, 11, 16, 22, 29, 37, 37, 47, 58, 70, 83, 97, 112, 97, 126, 125, 137, 147, 155, 161, 165, 0, 167, 173, 169, 163, 155, 145, 133, 119, 135, 120, 105, 91, 78, 66, 55, 45, 36, 28, 21, 15, 10, 6, 3, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 6, 10, 15, 21, 28, 28, 37, 47, 58, 70, 83, 97, 112, 112, 113, 127, 139, 149, 157, 163, 167, 0, 176, 174, 170, 164, 156, 146, 134, 120, 136, 120, 105, 91, 78, 66, 55, 45, 36, 28, 21, 15, 10, 6, 3, 1]
]

def tab8 (u t : ℤ) : ℕ :=
  (table8.getD (u+8).toNat []).getD (t+32).toNat 0

private theorem table8_correct :
    ∀ u ∈ Finset.Icc (-8 : ℤ) 8, ∀ t ∈ Finset.Icc (-32 : ℤ) 32,
      tab8 u t = base 8 u t  := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem cached8_value : cachedA 8 tab8 = 86581308 := by decide +kernel

theorem fast8_value : fastA 8 = 86581308 := by
  rw [fastA_eq_cached 8 tab8 table8_correct]
  exact cached8_value

end OctCount

open PowerSeries Finset
namespace OctCount

variable (a : ℕ → ℕ) (c : Fin 8 → ℕ)
variable (hbin : ∀ n, 1 ≤ n → a n = ∑ k : Fin 8, c k * (n-1).choose k.val)
variable (h1 : a 1 = 0) (h2 : a 2 = 1928) (h3 : a 3 = 50592)
variable (h4 : a 4 = 473034) (h5 : a 5 = 2591502) (h6 : a 6 = 10217182)
variable (h7 : a 7 = 32233938) (h8 : a 8 = 86581308)

include hbin h1 h2 h3 h4 h5 h6 h7 h8 in
lemma coeff_vals :
    c 0 = 0 ∧ c 1 = 1928 ∧ c 2 = 46736 ∧ c 3 = 327042 ∧
    c 4 = 995206 ∧ c 5 = 1493732 ∧ c 6 = 1090008 ∧ c 7 = 309248 := by
  have e1 := hbin 1 (by omega)
  have e2 := hbin 2 (by omega)
  have e3 := hbin 3 (by omega)
  have e4 := hbin 4 (by omega)
  have e5 := hbin 5 (by omega)
  have e6 := hbin 6 (by omega)
  have e7 := hbin 7 (by omega)
  have e8 := hbin 8 (by omega)
  rw [h1] at e1
  rw [h2] at e2
  rw [h3] at e3
  rw [h4] at e4
  rw [h5] at e5
  rw [h6] at e6
  rw [h7] at e7
  rw [h8] at e8
  norm_num [Fin.sum_univ_succ, Nat.choose] at e1 e2 e3 e4 e5 e6 e7 e8
  simp only [show (Fin.succ (2 : Fin 7) : Fin 8) = 3 by decide,
    show (Fin.succ (Fin.succ (2 : Fin 6)) : Fin 8) = 4 by decide,
    show (Fin.succ (Fin.succ (Fin.succ (2 : Fin 5))) : Fin 8) = 5 by decide,
    show (Fin.succ (Fin.succ (Fin.succ (Fin.succ (2 : Fin 4)))) : Fin 8) = 6 by decide,
    show (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (2 : Fin 3))))) : Fin 8) = 7 by decide]
    at e1 e2 e3 e4 e5 e6 e7 e8
  omega

private lemma descFactorial_cast_q (m k : ℕ) :
    ((m.descFactorial k : ℕ) : ℚ) = ∏ i ∈ Finset.range k, ((m : ℚ) - i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul, ih, Finset.prod_range_succ]
    by_cases h : k ≤ m
    · rw [Nat.cast_sub h]; ring
    · have h0 : ∏ i ∈ Finset.range k, ((m : ℚ) - i) = 0 :=
        Finset.prod_eq_zero (i := m) (Finset.mem_range.mpr (by omega)) (by simp)
      rw [h0]; simp

private lemma choose_cast_q (m k : ℕ) :
    ((Nat.choose m k : ℕ) : ℚ) =
      (∏ i ∈ Finset.range k, ((m : ℚ) - i)) / (k.factorial : ℚ) := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  have hdvd : k.factorial ∣ m.descFactorial k := Nat.factorial_dvd_descFactorial m k
  rw [Nat.cast_div hdvd (by positivity), descFactorial_cast_q]


include hbin h1 h2 h3 h4 h5 h6 h7 h8 in
lemma poly (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℚ) = 19328 / 315 * n ^ 7 - 18373 / 90 * n ^ 6 + 18602 / 45 * n ^ 5 -
      20887 / 36 * n ^ 4 + 46687 / 90 * n ^ 3 - 48359 / 180 * n ^ 2 + 12499 / 210 * n := by
  have H := hbin n hn
  obtain ⟨c0,c1,c2,c3,c4,c5,c6,c7⟩ := coeff_vals a c hbin h1 h2 h3 h4 h5 h6 h7 h8
  have hc : ∀ k : Fin 8, c k = ![0, 1928, 46736, 327042, 995206, 1493732, 1090008, 309248] k := by
    intro k
    fin_cases k <;> simp [c0,c1,c2,c3,c4,c5,c6,c7]
  rw [H]
  simp only [hc, Fin.sum_univ_succ]
  norm_num
  push_cast
  simp only [choose_cast_q, Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty,
    Nat.factorial]
  have hm : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub hn]; simp
  rw [hm]
  norm_num
  ring

include hbin h1 h2 h3 h4 h5 h6 h7 h8 in
lemma rec_formula (n : ℕ) (hn : 8 < n) :
    (a n : ℤ) = 8 * a (n-1) - 28 * a (n-2) + 56 * a (n-3) - 70 * a (n-4) +
      56 * a (n-5) - 28 * a (n-6) + 8 * a (n-7) - a (n-8) := by
  have hq : ((a n : ℤ) : ℚ) =
      ((8 * (a (n-1) : ℤ) - 28 * a (n-2) + 56 * a (n-3) - 70 * a (n-4) +
      56 * a (n-5) - 28 * a (n-6) + 8 * a (n-7) - a (n-8) : ℤ) : ℚ) := by
    push_cast
    rw [poly a c hbin h1 h2 h3 h4 h5 h6 h7 h8 n (by omega),
        poly a c hbin h1 h2 h3 h4 h5 h6 h7 h8 (n-1) (by omega),
        poly a c hbin h1 h2 h3 h4 h5 h6 h7 h8 (n-2) (by omega),
        poly a c hbin h1 h2 h3 h4 h5 h6 h7 h8 (n-3) (by omega),
        poly a c hbin h1 h2 h3 h4 h5 h6 h7 h8 (n-4) (by omega),
        poly a c hbin h1 h2 h3 h4 h5 h6 h7 h8 (n-5) (by omega),
        poly a c hbin h1 h2 h3 h4 h5 h6 h7 h8 (n-6) (by omega),
        poly a c hbin h1 h2 h3 h4 h5 h6 h7 h8 (n-7) (by omega),
        poly a c hbin h1 h2 h3 h4 h5 h6 h7 h8 (n-8) (by omega)]
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
        Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub (by omega : 4 ≤ n),
        Nat.cast_sub (by omega : 5 ≤ n), Nat.cast_sub (by omega : 6 ≤ n),
        Nat.cast_sub (by omega : 7 ≤ n), Nat.cast_sub (by omega : 8 ≤ n)]
    push_cast
    ring
  exact Int.cast_injective hq

include hbin h1 h2 h3 h4 h5 h6 h7 h8 in
lemma gf_formula :
    (PowerSeries.mk fun n ↦ if n = 0 then (0 : ℤ) else (a n : ℤ)) * (1 - X) ^ 8 =
      2 * X ^ 2 * (964 + 17584 * X + 61141 * X ^ 2 + 57919 * X ^ 3 + 15963 * X ^ 4 + 1053 * X ^ 5) := by
  set F : PowerSeries ℤ := PowerSeries.mk fun n ↦ if n = 0 then (0 : ℤ) else (a n : ℤ)
  have hFmul : F * (1-X)^8 =
      F - C (8 : ℤ) * (X * F) + C (28 : ℤ) * (X^2 * F) - C (56 : ℤ) * (X^3 * F) +
      C (70 : ℤ) * (X^4 * F) - C (56 : ℤ) * (X^5 * F) + C (28 : ℤ) * (X^6 * F) -
      C (8 : ℤ) * (X^7 * F) + X^8 * F := by
    simp only [map_ofNat]
    ring
  have hrhs : (2 * X^2 * (964 + 17584*X + 61141*X^2 + 57919*X^3 + 15963*X^4 + 1053*X^5) : PowerSeries ℤ) =
      C (1928 : ℤ)*X^2 + C (35168 : ℤ)*X^3 + C (122282 : ℤ)*X^4 +
      C (115838 : ℤ)*X^5 + C (31926 : ℤ)*X^6 + C (2106 : ℤ)*X^7 := by
    simp only [map_ofNat]
    ring
  rw [hFmul, hrhs]
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_X_pow]
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | m
  · simp [F]
  · simp [F, h1]
  · simp [F, h1, h2]
  · simp [F, h1, h2, h3]
  · simp [F, h1, h2, h3, h4]
  · simp [F, h1, h2, h3, h4, h5]
  · simp [F, h1, h2, h3, h4, h5, h6]
  · simp [F, h1, h2, h3, h4, h5, h6, h7]
  · simp [F, h1, h2, h3, h4, h5, h6, h7, h8]
  · have hrec := rec_formula a c hbin h1 h2 h3 h4 h5 h6 h7 h8 (m+9) (by omega)
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [F, PowerSeries.coeff_mk,
      show m + 9 ≠ 0 by omega, show m + 8 ≠ 0 by omega,
      show 2 ≤ m + 9 by omega, show 3 ≤ m + 9 by omega, show 4 ≤ m + 9 by omega,
      show 5 ≤ m + 9 by omega, show 6 ≤ m + 9 by omega, show 7 ≤ m + 9 by omega,
      show 8 ≤ m + 9 by omega, show m + 9 - 2 ≠ 0 by omega,
      show m + 9 - 3 ≠ 0 by omega, show m + 9 - 4 ≠ 0 by omega,
      show m + 9 - 5 ≠ 0 by omega, show m + 9 - 6 ≠ 0 by omega,
      show m + 9 - 7 ≠ 0 by omega, show m + 9 - 8 ≠ 0 by omega,
      show m + 9 ≠ 2 by omega, show m + 9 ≠ 3 by omega, show m + 9 ≠ 4 by omega,
      show m + 9 ≠ 5 by omega, show m + 9 ≠ 6 by omega, show m + 9 ≠ 7 by omega,
      ↓reduceIte, mul_zero, add_zero]
    have hm8 : m + 9 - 1 = m + 8 := by omega
    rw [hm8] at hrec
    linarith

lemma symbolic (a : ℕ → ℕ)
    (hexp : ∃ c : Fin 8 → ℕ, ∀ n, 1 ≤ n → a n = ∑ k : Fin 8, c k * (n-1).choose k.val)
    (h1 : a 1 = 0) (h2 : a 2 = 1928) (h3 : a 3 = 50592) (h4 : a 4 = 473034)
    (h5 : a 5 = 2591502) (h6 : a 6 = 10217182) (h7 : a 7 = 32233938)
    (h8 : a 8 = 86581308) :
    (∀ n : ℕ, 1 ≤ n → (a n : ℚ) = 19328 / 315 * n ^ 7 - 18373 / 90 * n ^ 6 +
      18602 / 45 * n ^ 5 - 20887 / 36 * n ^ 4 + 46687 / 90 * n ^ 3 -
      48359 / 180 * n ^ 2 + 12499 / 210 * n) ∧
    ((PowerSeries.mk fun n ↦ if n = 0 then (0 : ℤ) else (a n : ℤ)) * (1 - X) ^ 8 =
      2 * X ^ 2 * (964 + 17584 * X + 61141 * X ^ 2 + 57919 * X ^ 3 +
        15963 * X ^ 4 + 1053 * X ^ 5)) ∧
    (∀ n : ℕ, 8 < n → (a n : ℤ) = 8 * a (n - 1) - 28 * a (n - 2) +
      56 * a (n - 3) - 70 * a (n - 4) + 56 * a (n - 5) -
      28 * a (n - 6) + 8 * a (n - 7) - a (n - 8)) := by
  obtain ⟨c,hc⟩ := hexp
  exact ⟨poly a c hc h1 h2 h3 h4 h5 h6 h7 h8,
    gf_formula a c hc h1 h2 h3 h4 h5 h6 h7 h8,
    rec_formula a c hc h1 h2 h3 h4 h5 h6 h7 h8⟩

end OctCount

theorem OMA.solution : type_of% @OMA.S_oeis_a200435.main := by
  apply OctCount.symbolic
  · refine ⟨fun k => OctCount.patCard k.val, ?_⟩
    intro n hn
    exact (OctCount.a_eq_binom_sum n hn).trans
      (Fin.sum_univ_eq_sum_range (fun j => OctCount.patCard j * (n-1).choose j) 8).symm
  · exact (OctCount.a_eq_fastA 1).trans OctCount.fast1_value
  · exact (OctCount.a_eq_fastA 2).trans OctCount.fast2_value
  · exact (OctCount.a_eq_fastA 3).trans OctCount.fast3_value
  · exact (OctCount.a_eq_fastA 4).trans OctCount.fast4_value
  · exact (OctCount.a_eq_fastA 5).trans OctCount.fast5_value
  · exact (OctCount.a_eq_fastA 6).trans OctCount.fast6_value
  · exact (OctCount.a_eq_fastA 7).trans OctCount.fast7_value
  · exact (OctCount.a_eq_fastA 8).trans OctCount.fast8_value
