import OMAStatements.S_mo_131398
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace OMA_mo_131398

open scoped BigOperators
open Polynomial
open Finset
open OMA.S_mo_131398

private lemma coeff_mul_range {R : Type*} [Semiring R] (p q : R[X]) (n : ℕ) :
    (p * q).coeff n = ∑ i ∈ range (n + 1), p.coeff i * q.coeff (n - i) := by
  rw [coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => p.coeff a * q.coeff b)]

private lemma coeff_mul_range_rev {R : Type*} [Semiring R] (p q : R[X]) (n : ℕ) :
    (p * q).coeff n = ∑ i ∈ range (n + 1), p.coeff (n - i) * q.coeff i := by
  rw [coeff_mul_range, ← sum_range_reflect (fun i => p.coeff i * q.coeff (n - i)) (n + 1)]
  refine sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have h1 : n + 1 - 1 - i = n - i := by omega
  have h2 : n - (n - i) = i := by omega
  rw [h1, h2]

private noncomputable def pNat (d : ℕ) : ℕ[X] :=
  ∑ j ∈ Icc 1 (d - 1), (X : ℕ[X]) ^ j

private noncomputable def pInt (d : ℕ) : ℤ[X] :=
  ∑ j ∈ Icc 1 (d - 1), (X : ℤ[X]) ^ j

private lemma pInt_eq_map (d : ℕ) :
    pInt d = (pNat d).map (Nat.castRingHom ℤ) := by
  simp [pInt, pNat, Polynomial.map_sum]

private lemma bmc_cast_eq (d n k : ℕ) :
    (boundedMonomialCount d n k : ℤ) = (pInt d ^ (n + 1)).coeff (k * d) := by
  unfold boundedMonomialCount
  change (((pNat d ^ (n + 1)).coeff (k * d) : ℕ) : ℤ) = _
  rw [pInt_eq_map, ← Polynomial.map_pow, coeff_map]
  rfl

private lemma pNat_coeff (d t : ℕ) :
    (pNat d).coeff t = if 1 ≤ t ∧ t ≤ d - 1 then 1 else 0 := by
  unfold pNat
  rw [finsetSum_coeff]
  simp only [coeff_X_pow]
  by_cases h : 1 ≤ t ∧ t ≤ d - 1
  · rw [if_pos h]
    rw [sum_eq_single t]
    · simp
    · intro b _ hbt; exact if_neg (Ne.symm hbt)
    · intro ht; exfalso; exact ht (mem_Icc.mpr h)
  · rw [if_neg h]
    refine sum_eq_zero fun b hb => ?_
    refine if_neg ?_
    intro hbt
    subst hbt
    exact h (mem_Icc.mp hb)

private lemma coeff_mul_palindromic (p q : ℕ[X]) (D1 D2 : ℕ)
    (hp : ∀ t, p.coeff t = if t ≤ D1 then p.coeff (D1 - t) else 0)
    (hq : ∀ t, q.coeff t = if t ≤ D2 then q.coeff (D2 - t) else 0) :
    ∀ t, (p * q).coeff t = if t ≤ D1 + D2 then (p * q).coeff (D1 + D2 - t) else 0 := by
  have coeff_eq : ∀ s, (p * q).coeff s =
      ∑ i ∈ range (D1 + 1), ∑ j ∈ range (D2 + 1),
        if i + j = s then p.coeff i * q.coeff j else 0 := by
    intro s
    rw [coeff_mul_range]
    have hsum1 :
        ∑ i ∈ range (D1 + 1), ∑ j ∈ range (D2 + 1),
          (if i + j = s then p.coeff i * q.coeff j else 0) =
        ∑ i ∈ range (D1 + 1),
          if i ≤ s ∧ s - i ≤ D2 then p.coeff i * q.coeff (s - i) else 0 := by
      refine sum_congr rfl fun i _ => ?_
      by_cases h : i ≤ s ∧ s - i ≤ D2
      · rw [if_pos h]
        rw [sum_eq_single (s - i)]
        · rw [if_pos (by omega)]
        · intro j _ hji; rw [if_neg (by omega)]
        · intro hmem; exfalso; exact hmem (mem_range.mpr (by omega))
      · rw [if_neg h]
        refine sum_eq_zero fun j hj => ?_
        rw [mem_range] at hj
        rw [if_neg (by omega)]
    rw [hsum1]
    have hsum2 :
        ∑ i ∈ range (D1 + 1),
          (if i ≤ s ∧ s - i ≤ D2 then p.coeff i * q.coeff (s - i) else 0) =
        ∑ i ∈ range (D1 + 1),
          if i ≤ s then p.coeff i * q.coeff (s - i) else 0 := by
      refine sum_congr rfl fun i _ => ?_
      by_cases his : i ≤ s
      · by_cases h2 : s - i ≤ D2
        · simp [his, h2]
        · simp only [his, h2, and_false, ↓reduceIte]
          have hq0 : q.coeff (s - i) = 0 := by rw [hq, if_neg h2]
          rw [hq0, mul_zero]
      · simp [his]
    rw [hsum2]
    by_cases hs : s ≤ D1
    · have hsub : range (s + 1) ⊆ range (D1 + 1) :=
        range_mono (by omega)
      rw [← sum_subset hsub]
      · refine sum_congr rfl fun i hi => ?_
        have hi' : i ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [if_pos hi']
      · intro i hi hni
        rw [mem_range] at hi hni
        rw [if_neg (by omega)]
    · have hsub : range (D1 + 1) ⊆ range (s + 1) :=
        range_mono (by omega)
      rw [← sum_subset hsub]
      · refine sum_congr rfl fun i hi => ?_
        have hi' : i ≤ D1 := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [if_pos (by omega)]
      · intro i hi hni
        rw [mem_range] at hi hni
        have hp0 : p.coeff i = 0 := by rw [hp, if_neg (by omega)]
        rw [hp0, zero_mul]
  intro t
  by_cases ht : t ≤ D1 + D2
  · rw [if_pos ht, coeff_eq t, coeff_eq (D1 + D2 - t)]
    rw [← sum_range_reflect (fun i => ∑ j ∈ range (D2 + 1),
      if i + j = t then p.coeff i * q.coeff j else 0) (D1 + 1)]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [← sum_range_reflect (fun j =>
      if (D1 + 1 - 1 - i) + j = t then p.coeff (D1 + 1 - 1 - i) * q.coeff j else 0) (D2 + 1)]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    have hi1 : D1 + 1 - 1 - i = D1 - i := by omega
    have hj1 : D2 + 1 - 1 - j = D2 - j := by omega
    rw [hi1, hj1]
    have hiff : (D1 - i) + (D2 - j) = t ↔ i + j = D1 + D2 - t := by omega
    by_cases hij : i + j = D1 + D2 - t
    · rw [if_pos (hiff.mpr hij), if_pos hij]
      have hpi : p.coeff (D1 - i) = p.coeff i := by
        have := hp i; rw [if_pos (by omega)] at this; exact this.symm
      have hqj : q.coeff (D2 - j) = q.coeff j := by
        have := hq j; rw [if_pos (by omega)] at this; exact this.symm
      rw [hpi, hqj]
    · rw [if_neg (fun h => hij (hiff.mp h)), if_neg hij]
  · rw [if_neg ht, coeff_eq t]
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
    rw [mem_range] at hi hj
    rw [if_neg (by omega)]

private lemma pNat_pow_palindromic (d m : ℕ) :
    ∀ t, (pNat d ^ (m + 1)).coeff t =
      if t ≤ (m + 1) * d then (pNat d ^ (m + 1)).coeff ((m + 1) * d - t) else 0 := by
  induction m with
  | zero =>
    intro t
    simp only [zero_add, pow_one, one_mul, pNat_coeff]
    by_cases ht : t ≤ d
    · rw [if_pos ht]
      by_cases h1 : 1 ≤ t ∧ t ≤ d - 1
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]
    · rw [if_neg ht, if_neg (by omega)]
  | succ m ih =>
    intro t
    have hpow : pNat d ^ (m + 1 + 1) = pNat d ^ (m + 1) * pNat d := by ring
    rw [hpow]
    have h1 : ∀ s, (pNat d).coeff s = if s ≤ d then (pNat d).coeff (d - s) else 0 := by
      intro s
      simp only [pNat_coeff]
      by_cases hs : s ≤ d
      · rw [if_pos hs]
        by_cases h : 1 ≤ s ∧ s ≤ d - 1
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]
      · rw [if_neg hs, if_neg (by omega)]
    have hmul := coeff_mul_palindromic (pNat d ^ (m + 1)) (pNat d) ((m + 1) * d) d ih h1 t
    have hD : (m + 1) * d + d = (m + 1 + 1) * d := by ring
    rwa [hD] at hmul

private lemma bmc_symm (d n k : ℕ) (hk : k ≤ n + 1) :
    boundedMonomialCount d n (n + 1 - k) = boundedMonomialCount d n k := by
  unfold boundedMonomialCount
  change (pNat d ^ (n + 1)).coeff ((n + 1 - k) * d) = (pNat d ^ (n + 1)).coeff (k * d)
  have h := pNat_pow_palindromic d n (k * d)
  have hle : k * d ≤ (n + 1) * d := Nat.mul_le_mul_right d hk
  rw [if_pos hle] at h
  have hsub : (n + 1) * d - k * d = (n + 1 - k) * d := (Nat.sub_mul (n + 1) k d).symm
  rw [hsub] at h
  exact h.symm

private lemma bmc_zero (d n : ℕ) : boundedMonomialCount d n 0 = 0 := by
  unfold boundedMonomialCount
  change (pNat d ^ (n + 1)).coeff (0 * d) = 0
  rw [zero_mul, coeff_zero_eq_eval_zero, eval_pow]
  have hp0 : (pNat d).eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero, pNat_coeff]
    simp
  rw [hp0, zero_pow (Nat.succ_ne_zero n)]

private lemma bmc_eq_zero_of_lt (d n k : ℕ) (hd : 2 ≤ d) (hkn : n < k) :
    boundedMonomialCount d n k = 0 := by
  by_cases hle : k ≤ n + 1
  · have hkeq : k = n + 1 := by omega
    subst hkeq
    have hsym := bmc_symm d n 0 (Nat.zero_le _)
    simpa [Nat.sub_zero, bmc_zero] using hsym
  · unfold boundedMonomialCount
    change (pNat d ^ (n + 1)).coeff (k * d) = 0
    have h := pNat_pow_palindromic d n (k * d)
    have hgt : ¬ (k * d ≤ (n + 1) * d) := by
      intro hle'
      have := Nat.le_of_mul_le_mul_right hle' (by omega : 0 < d)
      omega
    rw [if_neg hgt] at h
    exact h

private lemma hockey_stick (m r : ℕ) :
    ∑ i ∈ range (r + 1), (i + m).choose m = (r + m + 1).choose (m + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ih]
    have h := Nat.choose_succ_succ (r + m + 1) m
    have heq1 : r + 1 + m + 1 = r + m + 1 + 1 := by omega
    have heq2 : r + 1 + m = r + m + 1 := by omega
    rw [heq1, heq2, h]
    ring

private lemma bmc_one (d n : ℕ) (hd : 2 ≤ d) (hn : 1 ≤ n) :
    boundedMonomialCount d n 1 = (d - 1).choose n := by
  let q : ℕ[X] := ∑ j ∈ range (d - 1), (X : ℕ[X]) ^ j
  have hp : pNat d = X * q := by
    unfold pNat
    rw [mul_sum]
    have hIcc : Icc 1 (d - 1) = (range (d - 1)).image (fun j => j + 1) := by
      ext x
      simp only [mem_Icc, mem_image, mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨a, ha, rfl⟩; omega
    rw [hIcc, sum_image (fun a _ b _ h => by omega)]
    refine sum_congr rfl fun j _ => ?_
    ring
  have hq_coeff : ∀ r, r < d - 1 → q.coeff r = 1 := by
    intro r hr
    simp only [q, finsetSum_coeff, coeff_X_pow]
    rw [sum_eq_single r]
    · simp
    · intro b _ hbr; exact if_neg (Ne.symm hbr)
    · intro hmem; exfalso; exact hmem (mem_range.mpr hr)
  have hq_pow : ∀ m r, r < d - 1 → (q ^ (m + 1)).coeff r = (r + m).choose m := by
    intro m
    induction m with
    | zero =>
      intro r hr
      simp [hq_coeff r hr]
    | succ m ih =>
      intro r hr
      have hpow : q ^ (m + 1 + 1) = q ^ (m + 1) * q := by ring
      rw [hpow, coeff_mul_range]
      have hsum :
          ∑ i ∈ range (r + 1), (q ^ (m + 1)).coeff i * q.coeff (r - i) =
          ∑ i ∈ range (r + 1), (i + m).choose m := by
        refine sum_congr rfl fun i hi => ?_
        have hir : i ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [ih i (by omega), hq_coeff (r - i) (by omega), mul_one]
      rw [hsum, hockey_stick, Nat.add_assoc]
  unfold boundedMonomialCount
  change (pNat d ^ (n + 1)).coeff (1 * d) = (d - 1).choose n
  rw [one_mul, hp, mul_pow, coeff_X_pow_mul']
  by_cases hdn : n + 1 ≤ d
  · rw [if_pos hdn]
    have hsub : d - (n + 1) = d - 1 - n := by omega
    rw [hsub, hq_pow n (d - 1 - n) (by omega)]
    congr 1; omega
  · rw [if_neg hdn, Nat.choose_eq_zero_of_lt (by omega)]

-- Part B: Convolution symmetry G(d, n, k) = G(d, n, n - k) via ℤ[X][Y]
private noncomputable def G (d n k : ℕ) : ℤ :=
  ∑ m ∈ range (n + 1), (d.choose (n - m) : ℤ) * (boundedMonomialCount d m k : ℤ)

private lemma G_eq_zero_of_gt (d n k : ℕ) (hd : 2 ≤ d) (hkn : n < k) : G d n k = 0 := by
  unfold G
  refine sum_eq_zero fun m hm => ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  rw [bmc_eq_zero_of_lt d m k hd (by omega), Nat.cast_zero, mul_zero]

private noncomputable def Qpoly (d n : ℕ) : ℤ[X] :=
  ∑ m ∈ range (n + 1), C (d.choose (n - m) : ℤ) * pInt d ^ (m + 1)

private lemma Qpoly_coeff_mul (d n k : ℕ) :
    (Qpoly d n).coeff (k * d) = G d n k := by
  unfold Qpoly G
  rw [finsetSum_coeff]
  refine sum_congr rfl fun m _ => ?_
  rw [coeff_C_mul, bmc_cast_eq]

private noncomputable def gPoly (d n : ℕ) : ℤ[X] :=
  ∑ k ∈ range (n + 1), C (G d n k) * X ^ k

private lemma gPoly_coeff (d n k : ℕ) (hd : 2 ≤ d) :
    (gPoly d n).coeff k = G d n k := by
  unfold gPoly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  by_cases hkn : k ≤ n
  · rw [sum_eq_single k]
    · simp
    · intro b _ hbk; simp [if_neg (Ne.symm hbk)]
    · intro hk; exfalso; exact hk (mem_range.mpr (by omega))
  · rw [G_eq_zero_of_gt d n k hd (by omega)]
    refine sum_eq_zero fun b hb => ?_
    have hbn : b ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hb)
    simp [if_neg (show k ≠ b by omega)]

private lemma one_sub_X_mul_pInt (d : ℕ) (hd : 2 ≤ d) :
    ((1 : ℤ[X]) - X) * pInt d = X - X ^ d := by
  unfold pInt
  have hIcc : Icc 1 (d - 1) = (range (d - 1)).image (fun j => j + 1) := by
    ext x
    simp only [mem_Icc, mem_image, mem_range]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩; omega
  rw [hIcc, sum_image (fun a _ b _ h => by omega)]
  have hgeom : ∀ m : ℕ, ((1 : ℤ[X]) - X) * ∑ j ∈ range m, X ^ (j + 1) = X - X ^ (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, mul_add, ih]
      ring
  have h := hgeom (d - 1)
  have hd1 : d - 1 + 1 = d := by omega
  rwa [hd1] at h

private lemma geom_sub_pow {R : Type*} [CommRing R] (a b : R) (d : ℕ) :
    (a - b) * ∑ r ∈ range d, a ^ (d - 1 - r) * b ^ r = a ^ d - b ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ]
    have htail :
        ∑ r ∈ range d, a ^ (d + 1 - 1 - r) * b ^ r =
        a * ∑ r ∈ range d, a ^ (d - 1 - r) * b ^ r := by
      rw [mul_sum]
      refine sum_congr rfl fun r hr => ?_
      rw [mem_range] at hr
      have hexp : d + 1 - 1 - r = (d - 1 - r) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [htail, mul_add]
    have h1 : (a - b) * (a * ∑ r ∈ range d, a ^ (d - 1 - r) * b ^ r) =
        a * (a ^ d - b ^ d) := by
      calc (a - b) * (a * ∑ r ∈ range d, a ^ (d - 1 - r) * b ^ r)
          = a * ((a - b) * ∑ r ∈ range d, a ^ (d - 1 - r) * b ^ r) := by ring
        _ = a * (a ^ d - b ^ d) := by rw [ih]
    rw [h1]
    have h0 : d + 1 - 1 - d = 0 := by omega
    rw [h0, pow_zero, one_mul]
    ring

private lemma coeff_X_pow_mul_comp_X_pow (p : ℤ[X]) (d s k : ℕ) (hd : 0 < d) :
    (X ^ s * p.comp (X ^ d)).coeff (k * d) =
      if d ∣ s then (X ^ (s / d) * p).coeff k else 0 := by
  have hcomp : p.comp (X ^ d) = ∑ i ∈ p.support, C (p.coeff i) * X ^ (i * d) := by
    conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
    rw [Polynomial.sum_comp]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_comp, C_comp, pow_comp, X_comp, ← pow_mul]
    congr 2; ring
  rw [hcomp, mul_sum, finsetSum_coeff]
  have hterm : ∀ i, (X ^ s * (C (p.coeff i) * X ^ (i * d))).coeff (k * d) =
      if s + i * d = k * d then p.coeff i else 0 := by
    intro i
    have hmul : X ^ s * (C (p.coeff i) * X ^ (i * d)) = C (p.coeff i) * X ^ (s + i * d) := by
      rw [pow_add]; ring
    rw [hmul, coeff_C_mul, coeff_X_pow]
    by_cases h : s + i * d = k * d
    · rw [if_pos h.symm, if_pos h, mul_one]
    · rw [if_neg (fun h' => h h'.symm), if_neg h, mul_zero]
  simp only [hterm]
  by_cases hdiv : d ∣ s
  · rw [if_pos hdiv]
    obtain ⟨q, rfl⟩ := hdiv
    rw [Nat.mul_div_cancel_left q hd]
    by_cases hqk : q ≤ k
    · have hcoeff : (X ^ q * p).coeff k = p.coeff (k - q) := by
        rw [coeff_X_pow_mul', if_pos hqk]
      rw [hcoeff]
      by_cases hmem : k - q ∈ p.support
      · rw [sum_eq_single (k - q)]
        · rw [if_pos]
          have : q + (k - q) = k := by omega
          calc d * q + (k - q) * d = (q + (k - q)) * d := by ring
            _ = k * d := by rw [this]
        · intro i _ hik
          rw [if_neg]
          intro heq
          have : (q + i) * d = k * d := by linarith
          have := Nat.eq_of_mul_eq_mul_right hd this
          omega
        · intro h; exfalso; exact h hmem
      · rw [notMem_support_iff.mp hmem]
        refine sum_eq_zero fun i hi => ?_
        rw [if_neg]
        intro heq
        have : (q + i) * d = k * d := by linarith
        have hqi := Nat.eq_of_mul_eq_mul_right hd this
        have hieq : i = k - q := by omega
        subst hieq
        exact hmem hi
    · rw [coeff_X_pow_mul', if_neg hqk]
      refine sum_eq_zero fun i _ => ?_
      rw [if_neg]
      intro heq
      have : (q + i) * d = k * d := by linarith
      have := Nat.eq_of_mul_eq_mul_right hd this
      omega
  · rw [if_neg hdiv]
    refine sum_eq_zero fun i _ => ?_
    rw [if_neg]
    intro heq
    apply hdiv
    refine ⟨k - i, ?_⟩
    have hik : i ≤ k := by
      by_contra h
      have : k * d < i * d := Nat.mul_lt_mul_of_pos_right (by omega) hd
      omega
    have hsub : d * (k - i) = k * d - i * d := by rw [mul_comm, Nat.sub_mul]
    omega

private lemma coeff_one_add_C_mul_X_pow (a : ℤ[X]) (m s : ℕ) :
    ((1 + C a * (X : (ℤ[X])[X])) ^ m).coeff s = C (m.choose s : ℤ) * a ^ s := by
  rw [add_comm, add_pow, finsetSum_coeff]
  have hterm : ∀ i, ((C a * (X : (ℤ[X])[X])) ^ i * 1 ^ (m - i) * (m.choose i : (ℤ[X])[X])).coeff s =
      if i = s then C (m.choose i : ℤ) * a ^ i else 0 := by
    intro i
    have h1 : (C a * (X : (ℤ[X])[X])) ^ i * 1 ^ (m - i) * (m.choose i : (ℤ[X])[X]) =
        C (C (m.choose i : ℤ) * a ^ i) * X ^ i := by
      rw [mul_pow, one_pow, mul_one, ← map_pow, show (m.choose i : (ℤ[X])[X]) = C (C (m.choose i : ℤ)) by simp]
      rw [map_mul]; ring
    rw [h1, coeff_C_mul, coeff_X_pow]
    by_cases his : i = s
    · rw [if_pos his.symm, if_pos his, mul_one]
    · rw [if_neg (fun h => his h.symm), if_neg his, mul_zero]
  simp only [hterm]
  by_cases hsm : s ≤ m
  · rw [sum_eq_single s]
    · simp
    · intro i _ his; exact if_neg his
    · intro h; exfalso; exact h (mem_range.mpr (by omega))
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, map_zero, zero_mul]
    refine sum_eq_zero fun i hi => ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
    exact if_neg (by omega)

private lemma coeff_one_add_X_pow (m s : ℕ) :
    ((1 + (X : (ℤ[X])[X])) ^ m).coeff s = C (m.choose s : ℤ) := by
  have h := coeff_one_add_C_mul_X_pow (1 : ℤ[X]) m s
  simpa using h

private lemma gPoly_rhs_extract (d n k : ℕ) (hd : 2 ≤ d) :
    (((1 + (X : (ℤ[X])[X])) ^ d * C (X - X ^ d) *
        ∑ r ∈ range d, (1 + C (X ^ d) * X) ^ (d - 1 - r) * ((1 + X) * C X) ^ r).coeff n).coeff (k * d) =
    (∑ r ∈ range (n + 1),
      C ((d.choose r : ℤ) * ((d - 1).choose (n - r) : ℤ)) * (X - X ^ (n - r + 1))).coeff k := by
  let f : ℤ[X] →+* ℤ[X] := compRingHom (X ^ d)
  have hfX : f X = X ^ d := X_comp
  let V (r : ℕ) : (ℤ[X])[X] := (1 + X) ^ (d + r) * (1 + C X * X) ^ (d - 1 - r)
  have hV_map : ∀ r, (1 + (X : (ℤ[X])[X])) ^ (d + r) * (1 + C (X ^ d) * X) ^ (d - 1 - r) =
      (V r).map f := by
    intro r
    dsimp only [V]
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_add, Polynomial.map_one, map_X, Polynomial.map_mul,
      map_C, map_X, hfX]
  have hK_expand :
      (1 + (X : (ℤ[X])[X])) ^ d * C (X - X ^ d) *
        ∑ r ∈ range d, (1 + C (X ^ d) * X) ^ (d - 1 - r) * ((1 + X) * C X) ^ r =
      ∑ r ∈ range d,
        (C (X ^ (r + 1)) - C (X ^ (d + r))) * ((V r).map f) := by
    rw [mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [← hV_map r, mul_pow, ← map_pow, pow_add (1 + (X : (ℤ[X])[X])) d r]
    have hCx : C (X - X ^ d) * C (X ^ r) = C ((X : ℤ[X]) ^ (r + 1)) - C (X ^ (d + r)) := by
      rw [← map_mul, ← map_sub]
      congr 1
      rw [sub_mul, pow_succ, pow_add]
      ring
    calc (1 + (X : (ℤ[X])[X])) ^ d * C (X - X ^ d) *
          ((1 + C (X ^ d) * X) ^ (d - 1 - r) * ((1 + X) ^ r * C (X ^ r)))
        = (C (X - X ^ d) * C (X ^ r)) *
          ((1 + X) ^ d * (1 + X) ^ r * (1 + C (X ^ d) * X) ^ (d - 1 - r)) := by ring
      _ = (C (X ^ (r + 1)) - C (X ^ (d + r))) *
          ((1 + X) ^ d * (1 + X) ^ r * (1 + C (X ^ d) * X) ^ (d - 1 - r)) := by rw [hCx]
  rw [hK_expand, finsetSum_coeff, finsetSum_coeff]
  have hterm : ∀ r ∈ range d,
      (((C (X ^ (r + 1)) - C (X ^ (d + r))) * ((V r).map f)).coeff n).coeff (k * d) =
      (if r = d - 1 then (X * (V (d - 1)).coeff n).coeff k else 0) -
      (if r = 0 then (X * (V 0).coeff n).coeff k else 0) := by
    intro r hr
    rw [mem_range] at hr
    rw [sub_mul, coeff_sub, coeff_C_mul, coeff_C_mul,
      coeff_map, coeff_sub]
    change (X ^ (r + 1) * ((V r).coeff n).comp (X ^ d)).coeff (k * d) -
        (X ^ (d + r) * ((V r).coeff n).comp (X ^ d)).coeff (k * d) = _
    rw [coeff_X_pow_mul_comp_X_pow _ d (r + 1) k (by omega),
      coeff_X_pow_mul_comp_X_pow _ d (d + r) k (by omega)]
    have h1 : (if d ∣ r + 1 then (X ^ ((r + 1) / d) * (V r).coeff n).coeff k else 0) =
        if r = d - 1 then (X * (V (d - 1)).coeff n).coeff k else 0 := by
      by_cases hrm : r = d - 1
      · subst hrm
        have hd1 : d - 1 + 1 = d := by omega
        rw [if_pos ⟨1, by omega⟩, if_pos rfl, hd1, Nat.div_self (by omega), pow_one]
      · have hnd : ¬ (d ∣ r + 1) := by
          intro ⟨c, hc⟩
          rcases c with _ | _ | c
          · omega
          · omega
          · nlinarith
        rw [if_neg hnd, if_neg hrm]
    have h2 : (if d ∣ d + r then (X ^ ((d + r) / d) * (V r).coeff n).coeff k else 0) =
        if r = 0 then (X * (V 0).coeff n).coeff k else 0 := by
      by_cases hr0 : r = 0
      · subst hr0
        rw [if_pos ⟨1, by omega⟩, if_pos rfl, add_zero, Nat.div_self (by omega), pow_one]
      · have hnd : ¬ (d ∣ d + r) := by
          intro ⟨c, hc⟩
          rcases c with _ | _ | c
          · omega
          · omega
          · nlinarith
        rw [if_neg hnd, if_neg hr0]
    rw [h1, h2]
  rw [sum_congr rfl hterm, sum_sub_distrib]
  have hsum1 : ∑ r ∈ range d,
      (if r = d - 1 then (X * (V (d - 1)).coeff n).coeff k else 0) =
      (X * (V (d - 1)).coeff n).coeff k := by
    rw [sum_eq_single (d - 1)]
    · simp
    · intro r _ hr; exact if_neg hr
    · intro h; exfalso; exact h (mem_range.mpr (by omega))
  have hsum2 : ∑ r ∈ range d,
      (if r = 0 then (X * (V 0).coeff n).coeff k else 0) =
      (X * (V 0).coeff n).coeff k := by
    rw [sum_eq_single 0]
    · simp
    · intro r _ hr; exact if_neg hr
    · intro h; exfalso; exact h (mem_range.mpr (by omega))
  rw [hsum1, hsum2, ← coeff_sub]
  congr 1
  have hVd1 : V (d - 1) = (1 + X) ^ d * (1 + X) ^ (d - 1) := by
    dsimp only [V]
    rw [Nat.sub_self, pow_zero, mul_one, pow_add]
  have hV0 : V 0 = (1 + X) ^ d * (1 + C X * X) ^ (d - 1) := by
    dsimp only [V]
    rw [add_zero, Nat.sub_zero]
  have hsub : (V (d - 1)).coeff n - (V 0).coeff n =
      ((1 + X) ^ d * ((1 + X) ^ (d - 1) - (1 + C X * X) ^ (d - 1))).coeff n := by
    rw [hVd1, hV0, ← coeff_sub, ← mul_sub]
  rw [← mul_sub, hsub, coeff_mul_range, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [coeff_sub, coeff_one_add_X_pow d r, coeff_one_add_X_pow (d - 1) (n - r),
    coeff_one_add_C_mul_X_pow X (d - 1) (n - r), map_mul, pow_succ]
  ring

-- Main recurrence for gPoly d n in ℤ[X]
private lemma gPoly_recurrence (d n : ℕ) (hd : 2 ≤ d) :
    ∑ r ∈ range (n + 1), C (d.choose r : ℤ) * (X ^ r - X) * gPoly d (n - r) =
      ∑ r ∈ range (n + 1),
        C ((d.choose r : ℤ) * ((d - 1).choose (n - r) : ℤ)) * (X - X ^ (n - r + 1)) := by
  let A : (ℤ[X])[X] := 1 + C (X ^ d) * X
  let B : (ℤ[X])[X] := (1 + X) * C X
  let K : (ℤ[X])[X] := ∑ r ∈ range d, A ^ (d - 1 - r) * B ^ r
  let S : (ℤ[X])[X] := ∑ m ∈ range (n + 1), C (pInt d ^ (m + 1)) * X ^ m
  let H : (ℤ[X])[X] := (1 + X) ^ d * S
  have hAB : A - B = C (1 - X) * (1 - C (pInt d) * X) := by
    have hCp : C (1 - X) * C (pInt d) = C (X - X ^ d) := by
      rw [← map_mul, one_sub_X_mul_pInt d hd]
    calc A - B = 1 + C (X ^ d) * X - (1 + X) * C X := rfl
      _ = C (1 - X) - C (X - X ^ d) * X := by simp only [map_sub, map_one]; ring
      _ = C (1 - X) - C (1 - X) * C (pInt d) * X := by rw [hCp]
      _ = C (1 - X) * (1 - C (pInt d) * X) := by ring
  have hS : (1 - C (pInt d) * X) * S = C (pInt d) - C (pInt d ^ (n + 2)) * X ^ (n + 1) := by
    have htele : ∀ N : ℕ, (1 - C (pInt d) * X) *
        (∑ m ∈ range (N + 1), C (pInt d ^ (m + 1)) * X ^ m) =
        C (pInt d) - C (pInt d ^ (N + 2)) * X ^ (N + 1) := by
      intro N
      induction N with
      | zero =>
        simp only [range_one, sum_singleton, zero_add, pow_zero, mul_one, pow_one]
        rw [show (2 : ℕ) = 1 + 1 from rfl, pow_succ, map_mul]
        ring
      | succ N ih =>
        rw [sum_range_succ, mul_add, ih]
        rw [show N + 1 + 2 = (N + 2) + 1 by omega, pow_succ (pInt d) (N + 2), map_mul,
          show N + 1 + 1 = (N + 1) + 1 by omega, pow_succ X (N + 1)]
        ring
    exact htele n
  have hMainPoly :
      (A ^ d - B ^ d) * H =
        (1 + X) ^ d * C (X - X ^ d) * K -
        (1 + X) ^ d * C (1 - X) * K * C (pInt d ^ (n + 2)) * X ^ (n + 1) := by
    have hgeom : (A - B) * K = A ^ d - B ^ d := geom_sub_pow A B d
    have hCp : C (1 - X) * C (pInt d) = C (X - X ^ d) := by
      rw [← map_mul, one_sub_X_mul_pInt d hd]
    calc (A ^ d - B ^ d) * H
        = ((A - B) * K) * ((1 + X) ^ d * S) := by rw [hgeom]
      _ = (C (1 - X) * (1 - C (pInt d) * X)) * K * ((1 + X) ^ d * S) := by rw [hAB]
      _ = (1 + X) ^ d * C (1 - X) * K * ((1 - C (pInt d) * X) * S) := by ring
      _ = (1 + X) ^ d * C (1 - X) * K * (C (pInt d) - C (pInt d ^ (n + 2)) * X ^ (n + 1)) := by
          rw [hS]
      _ = (1 + X) ^ d * (C (1 - X) * C (pInt d)) * K -
          (1 + X) ^ d * C (1 - X) * K * C (pInt d ^ (n + 2)) * X ^ (n + 1) := by ring
      _ = (1 + X) ^ d * C (X - X ^ d) * K -
          (1 + X) ^ d * C (1 - X) * K * C (pInt d ^ (n + 2)) * X ^ (n + 1) := by rw [hCp]
  have hCoeffN :
      ((A ^ d - B ^ d) * H).coeff n = ((1 + X) ^ d * C (X - X ^ d) * K).coeff n := by
    rw [hMainPoly, coeff_sub]
    have hzero : ((1 + X) ^ d * C (1 - X) * K * C (pInt d ^ (n + 2)) * X ^ (n + 1)).coeff n = 0 := by
      rw [coeff_mul_X_pow']
      exact if_neg (by omega)
    rw [hzero, sub_zero]
  have hH_coeff : ∀ j ≤ n, H.coeff j = Qpoly d j := by
    intro j hj
    dsimp only [H, S]
    rw [coeff_mul_range_rev]
    unfold Qpoly
    refine sum_congr rfl fun m hm => ?_
    have hmj : m ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hm)
    rw [coeff_one_add_X_pow d (j - m)]
    have hS_c : (∑ i ∈ range (n + 1), C (pInt d ^ (i + 1)) * X ^ i).coeff m = pInt d ^ (m + 1) := by
      rw [finsetSum_coeff]
      rw [sum_eq_single m]
      · rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
      · intro i _ him; rw [coeff_C_mul, coeff_X_pow, if_neg (Ne.symm him), mul_zero]
      · intro hmem; exfalso; exact hmem (mem_range.mpr (by omega))
    rw [hS_c]
  have hABd_coeff : ∀ r, (A ^ d - B ^ d).coeff r = C (d.choose r : ℤ) * (X ^ (r * d) - X ^ d) := by
    intro r
    rw [coeff_sub]
    have hAd : (A ^ d).coeff r = C (d.choose r : ℤ) * X ^ (r * d) := by
      dsimp only [A]
      rw [coeff_one_add_C_mul_X_pow (X ^ d) d r, ← pow_mul, mul_comm d r]
    have hBd : (B ^ d).coeff r = C (d.choose r : ℤ) * X ^ d := by
      dsimp only [B]
      rw [mul_pow, ← map_pow, mul_comm, coeff_C_mul, coeff_one_add_X_pow d r, mul_comm]
    rw [hAd, hBd, mul_sub]
  ext k
  have hLHS :
      (∑ r ∈ range (n + 1), C (d.choose r : ℤ) * (X ^ r - X) * gPoly d (n - r)).coeff k =
      (((A ^ d - B ^ d) * H).coeff n).coeff (k * d) := by
    rw [coeff_mul_range, finsetSum_coeff, finsetSum_coeff]
    refine sum_congr rfl fun r hr => ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hr)
    rw [hABd_coeff r, hH_coeff (n - r) (by omega)]
    rw [mul_assoc, coeff_C_mul, mul_assoc, coeff_C_mul]
    congr 1
    rw [sub_mul, coeff_sub, sub_mul, coeff_sub]
    have h1 : (X ^ r * gPoly d (n - r)).coeff k = (X ^ (r * d) * Qpoly d (n - r)).coeff (k * d) := by
      rw [coeff_X_pow_mul', coeff_X_pow_mul']
      by_cases hrk : r ≤ k
      · have hrd : r * d ≤ k * d := Nat.mul_le_mul_right d hrk
        rw [if_pos hrk, if_pos hrd, gPoly_coeff d (n - r) (k - r) hd]
        have hsub : k * d - r * d = (k - r) * d := (Nat.sub_mul k r d).symm
        rw [hsub, Qpoly_coeff_mul]
      · have hrd : ¬ (r * d ≤ k * d) := by
          intro h; exact hrk (Nat.le_of_mul_le_mul_right h (by omega))
        rw [if_neg hrk, if_neg hrd]
    have h2 : (X * gPoly d (n - r)).coeff k = (X ^ d * Qpoly d (n - r)).coeff (k * d) := by
      rw [show (X : ℤ[X]) * gPoly d (n - r) = X ^ 1 * gPoly d (n - r) by rw [pow_one]]
      rw [coeff_X_pow_mul', coeff_X_pow_mul']
      by_cases h1k : 1 ≤ k
      · have hd1 : d ≤ k * d := by nlinarith
        rw [if_pos h1k, if_pos hd1, gPoly_coeff d (n - r) (k - 1) hd]
        have hsub : k * d - d = (k - 1) * d := by
          have := Nat.sub_mul k 1 d; simpa using this.symm
        rw [hsub, Qpoly_coeff_mul]
      · have hk0 : k = 0 := by omega
        subst hk0
        rw [if_neg (by omega), if_neg (by omega)]
    rw [h1, h2]
  rw [hLHS, hCoeffN]
  exact gPoly_rhs_extract d n k hd

-- Part C: Polynomial reversal and symmetry of G
private noncomputable def rev (n : ℕ) (p : ℤ[X]) : ℤ[X] :=
  ∑ k ∈ range (n + 1), C (p.coeff (n - k)) * X ^ k

private lemma rev_coeff (n : ℕ) (p : ℤ[X]) (k : ℕ) :
    (rev n p).coeff k = if k ≤ n then p.coeff (n - k) else 0 := by
  unfold rev
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  by_cases hk : k ≤ n
  · rw [if_pos hk, sum_eq_single k]
    · simp
    · intro b _ hbk; simp [if_neg (Ne.symm hbk)]
    · intro h; exfalso; exact h (mem_range.mpr (by omega))
  · rw [if_neg hk]
    refine sum_eq_zero fun b hb => ?_
    have hbn : b ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hb)
    simp [if_neg (show k ≠ b by omega)]

private lemma rev_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → ℤ[X]) :
    rev n (∑ i ∈ s, f i) = ∑ i ∈ s, rev n (f i) := by
  ext k
  rw [rev_coeff, finsetSum_coeff, finsetSum_coeff]
  simp only [rev_coeff]
  split_ifs
  · rfl
  · simp

private lemma rev_C_mul (n : ℕ) (a : ℤ) (p : ℤ[X]) :
    rev n (C a * p) = C a * rev n p := by
  ext k
  rw [rev_coeff, coeff_C_mul, coeff_C_mul, rev_coeff]
  split_ifs <;> ring

private lemma rev_X_pow_sub_X_mul (n r : ℕ) (p : ℤ[X]) (hr : r ≤ n)
    (hp : ∀ j, n - r < j → p.coeff j = 0) :
    rev (n + 1) ((X ^ r - X) * p) = -((X ^ r - X) * rev (n - r) p) := by
  ext k
  rw [rev_coeff, coeff_neg, sub_mul, coeff_sub, sub_mul, coeff_sub]
  rw [coeff_X_pow_mul', coeff_X_pow_mul']
  have hX : (X : ℤ[X]) = X ^ 1 := (pow_one X).symm
  rw [hX, coeff_X_pow_mul', coeff_X_pow_mul']
  simp only [rev_coeff]
  have h1 :
      (if k ≤ n + 1 then if r ≤ n + 1 - k then p.coeff (n + 1 - k - r) else 0 else 0) =
      (if 1 ≤ k then if k - 1 ≤ n - r then p.coeff (n - r - (k - 1)) else 0 else 0) := by
    by_cases hcond : 1 ≤ k ∧ k - 1 ≤ n - r
    · rw [if_pos (by omega), if_pos (by omega), if_pos hcond.1, if_pos hcond.2]
      congr 1; omega
    · have hR : (if 1 ≤ k then if k - 1 ≤ n - r then p.coeff (n - r - (k - 1)) else 0 else 0) = 0 := by
        split_ifs with ha hb
        · exfalso; exact hcond ⟨ha, hb⟩
        · rfl
        · rfl
      rw [hR]
      split_ifs with hc hd
      · apply hp; omega
      · rfl
      · rfl
  have h2 :
      (if k ≤ n + 1 then if 1 ≤ n + 1 - k then p.coeff (n + 1 - k - 1) else 0 else 0) =
      (if r ≤ k then if k - r ≤ n - r then p.coeff (n - r - (k - r)) else 0 else 0) := by
    by_cases hcond : r ≤ k ∧ k ≤ n
    · rw [if_pos (by omega), if_pos (by omega), if_pos hcond.1, if_pos (by omega)]
      congr 1; omega
    · have hR : (if r ≤ k then if k - r ≤ n - r then p.coeff (n - r - (k - r)) else 0 else 0) = 0 := by
        split_ifs with ha hb
        · exfalso; exact hcond ⟨ha, by omega⟩
        · rfl
        · rfl
      rw [hR]
      split_ifs with hc hd
      · apply hp; omega
      · rfl
      · rfl
  by_cases hk : k ≤ n + 1
  · rw [if_pos hk]
    rw [if_pos hk] at h1 h2
    rw [h1, h2]
    ring
  · rw [if_neg hk]
    rw [if_neg hk] at h1 h2
    rw [← h1, ← h2]
    ring

private lemma rev_X_sub_X_pow (n s : ℕ) (hs : s ≤ n) :
    rev (n + 1) (X - X ^ (s + 1)) = X ^ n - X ^ (n - s) := by
  ext k
  rw [rev_coeff, coeff_sub, coeff_sub,
    coeff_X, coeff_X_pow, coeff_X_pow, coeff_X_pow]
  by_cases hk : k ≤ n + 1
  · rw [if_pos hk]
    have ha : (if 1 = n + 1 - k then (1 : ℤ) else 0) = if k = n then 1 else 0 := by
      split_ifs <;> omega
    have hb : (if n + 1 - k = s + 1 then (1 : ℤ) else 0) = if k = n - s then 1 else 0 := by
      split_ifs <;> omega
    rw [ha, hb]
  · rw [if_neg hk, if_neg (by omega), if_neg (by omega), sub_self]

private lemma gPoly_rev_diff (d : ℕ) (hd : 2 ≤ d) :
    ∀ n : ℕ, gPoly d n - rev n (gPoly d n) = C ((d - 1).choose n : ℤ) * (X ^ n - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    let err (m : ℕ) : ℤ[X] := gPoly d m - rev m (gPoly d m) - C ((d - 1).choose m : ℤ) * (X ^ m - 1)
    have hrec1 := gPoly_recurrence d n hd
    have hrec2 := congrArg (rev (n + 1)) hrec1
    rw [rev_sum, rev_sum] at hrec2
    have hlhs2 :
        ∑ r ∈ range (n + 1), rev (n + 1) (C (d.choose r : ℤ) * (X ^ r - X) * gPoly d (n - r)) =
        - ∑ r ∈ range (n + 1), C (d.choose r : ℤ) * (X ^ r - X) * rev (n - r) (gPoly d (n - r)) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun r hr => ?_
      have hrn : r ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hr)
      rw [mul_assoc, rev_C_mul, rev_X_pow_sub_X_mul n r (gPoly d (n - r)) hrn
        (fun j hj => by rw [gPoly_coeff d (n - r) j hd, G_eq_zero_of_gt d (n - r) j hd hj])]
      ring
    have hrhs2 :
        ∑ r ∈ range (n + 1),
          rev (n + 1) (C ((d.choose r : ℤ) * ((d - 1).choose (n - r) : ℤ)) * (X - X ^ (n - r + 1))) =
        ∑ r ∈ range (n + 1),
          C ((d.choose r : ℤ) * ((d - 1).choose (n - r) : ℤ)) * (X ^ n - X ^ r) := by
      refine sum_congr rfl fun r hr => ?_
      have hrn : r ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hr)
      rw [rev_C_mul, rev_X_sub_X_pow n (n - r) (by omega)]
      have hsub : n - (n - r) = r := by omega
      rw [hsub]
    rw [hlhs2, hrhs2] at hrec2
    have hsum_err :
        ∑ r ∈ range (n + 1), C (d.choose r : ℤ) * (X ^ r - X) * err (n - r) = 0 := by
      have hexp :
          ∑ r ∈ range (n + 1), C (d.choose r : ℤ) * (X ^ r - X) * err (n - r) =
          (∑ r ∈ range (n + 1), C (d.choose r : ℤ) * (X ^ r - X) * gPoly d (n - r)) +
          (- ∑ r ∈ range (n + 1), C (d.choose r : ℤ) * (X ^ r - X) * rev (n - r) (gPoly d (n - r))) -
          ∑ r ∈ range (n + 1),
            C (d.choose r : ℤ) * (X ^ r - X) * (C ((d - 1).choose (n - r) : ℤ) * (X ^ (n - r) - 1)) := by
        rw [← sum_neg_distrib, ← sum_add_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun r _ => ?_
        dsimp only [err]; ring
      rw [hexp, hrec1, hrec2, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_eq_zero fun r hr => ?_
      have hrn : r ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hr)
      have hpow1 : X ^ r * X ^ (n - r) = (X : ℤ[X]) ^ n := by
        rw [← pow_add]; congr 1; omega
      have hpow2 : X * X ^ (n - r) = (X : ℤ[X]) ^ (n - r + 1) := by
        rw [pow_succ]; ring
      rw [map_mul]
      calc C (d.choose r : ℤ) * C ((d - 1).choose (n - r) : ℤ) * (X - X ^ (n - r + 1)) +
            C (d.choose r : ℤ) * C ((d - 1).choose (n - r) : ℤ) * (X ^ n - X ^ r) -
            C (d.choose r : ℤ) * (X ^ r - X) * (C ((d - 1).choose (n - r) : ℤ) * (X ^ (n - r) - 1))
          = C (d.choose r : ℤ) * C ((d - 1).choose (n - r) : ℤ) *
            ((X - X ^ (n - r + 1)) + (X ^ n - X ^ r) - (X ^ r * X ^ (n - r) - X ^ r - X * X ^ (n - r) + X)) := by
              ring
        _ = C (d.choose r : ℤ) * C ((d - 1).choose (n - r) : ℤ) *
            ((X - X ^ (n - r + 1)) + (X ^ n - X ^ r) - (X ^ n - X ^ r - X ^ (n - r + 1) + X)) := by
              rw [hpow1, hpow2]
        _ = 0 := by ring
    rw [sum_range_succ'] at hsum_err
    have htail :
        ∑ r ∈ range n,
          C (d.choose (r + 1) : ℤ) * (X ^ (r + 1) - X) * err (n - (r + 1)) = 0 := by
      refine sum_eq_zero fun r hr => ?_
      have hrn : r < n := mem_range.mp hr
      have herr0 : err (n - (r + 1)) = 0 := by
        dsimp only [err]
        rw [ih (n - (r + 1)) (by omega), sub_self]
      rw [herr0, mul_zero]
    rw [htail, zero_add] at hsum_err
    simp only [Nat.choose_zero_right, Nat.cast_one, map_one, one_mul, pow_zero, Nat.sub_zero] at hsum_err
    have h1X : ((1 : ℤ[X]) - X) ≠ 0 := by
      intro h
      have h0 := congrArg (fun p : ℤ[X] => p.coeff 0) h
      simp at h0
    have herr0 : err n = 0 := (mul_eq_zero.mp hsum_err).resolve_left h1X
    exact sub_eq_zero.mp herr0

private lemma G_symm (d n k : ℕ) (hd : 2 ≤ d) (hk1 : 1 ≤ k) (hkn : k < n) :
    G d n k = G d n (n - k) := by
  have h := congrArg (fun p : ℤ[X] => p.coeff k) (gPoly_rev_diff d hd n)
  rw [coeff_sub, gPoly_coeff d n k hd, rev_coeff, if_pos (by omega),
    gPoly_coeff d n (n - k) hd] at h
  rw [coeff_C_mul, coeff_sub, coeff_X_pow, coeff_one] at h
  rw [if_neg (by omega), if_neg (by omega), sub_self, mul_zero] at h
  exact sub_eq_zero.mp h

private lemma G_symm_nat (d n k : ℕ) (hd : 2 ≤ d) (hk1 : 1 ≤ k) (hkn : k < n) :
    ∑ m ∈ range (n + 1), boundedMonomialCount d m k * d.choose (n - m) =
      ∑ m ∈ range (n + 1), boundedMonomialCount d m (n - k) * d.choose (n - m) := by
  have h := G_symm d n k hd hk1 hkn
  unfold G at h
  have h1 :
      ∑ m ∈ range (n + 1), (d.choose (n - m) : ℤ) * (boundedMonomialCount d m k : ℤ) =
      ((∑ m ∈ range (n + 1), boundedMonomialCount d m k * d.choose (n - m) : ℕ) : ℤ) := by
    push_cast
    refine sum_congr rfl fun m _ => mul_comm _ _
  have h2 :
      ∑ m ∈ range (n + 1), (d.choose (n - m) : ℤ) * (boundedMonomialCount d m (n - k) : ℤ) =
      ((∑ m ∈ range (n + 1), boundedMonomialCount d m (n - k) * d.choose (n - m) : ℕ) : ℤ) := by
    push_cast
    refine sum_congr rfl fun m _ => mul_comm _ _
  rw [h1, h2] at h
  exact_mod_cast h

-- Part D: Final induction on k
private lemma sum_range_split (d n a : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) :
    ∑ m ∈ range (n + 1), boundedMonomialCount d m a * d.choose (n - m) =
      (∑ m ∈ Icc a (n - 2), boundedMonomialCount d m a * d.choose (n - m)) +
        boundedMonomialCount d (n - 1) a * d +
        boundedMonomialCount d n a := by
  have hsplit : n + 1 = (n - 1) + 1 + 1 := by omega
  rw [hsplit, sum_range_succ, sum_range_succ]
  have hn1 : n - 1 + 1 = n := by omega
  have hsub1 : n - (n - 1) = 1 := by omega
  rw [hn1, hsub1, Nat.sub_self, Nat.choose_one_right, Nat.choose_zero_right, mul_one]
  congr 2
  have hsub : Icc a (n - 2) ⊆ range (n - 1) := by
    intro m hm
    rw [mem_Icc] at hm
    rw [mem_range]
    omega
  rw [← sum_subset hsub]
  intro m hm hnm
  rw [mem_range] at hm
  rw [mem_Icc] at hnm
  have hlt : m < a := by omega
  rw [bmc_eq_zero_of_lt d m a hd hlt, zero_mul]

private lemma bmc_step (d n k : ℕ) (hd : 2 ≤ d) (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) :
    (∑ m ∈ Icc k (n - 2), boundedMonomialCount d m k * d.choose (n - m)) +
      boundedMonomialCount d n k =
    (∑ m ∈ Icc (n - k) (n - 2), boundedMonomialCount d m (n - k) * d.choose (n - m)) +
      boundedMonomialCount d n (k + 1) := by
  have hn : 2 ≤ n := by omega
  have hG := G_symm_nat d n k hd hk1 (by omega)
  rw [sum_range_split d n k hd hn,
    sum_range_split d n (n - k) hd hn] at hG
  have hmid : boundedMonomialCount d (n - 1) (n - k) = boundedMonomialCount d (n - 1) k := by
    have hs := bmc_symm d (n - 1) k (by omega)
    have heq : n - 1 + 1 - k = n - k := by omega
    rwa [heq] at hs
  have htop : boundedMonomialCount d n (n - k) = boundedMonomialCount d n (k + 1) := by
    have hs := bmc_symm d n (k + 1) (by omega)
    have heq : n + 1 - (k + 1) = n - k := by omega
    rwa [heq] at hs
  rw [hmid, htop] at hG
  omega

private noncomputable def rhsSum (d n k : ℕ) : ℕ :=
  (d - 1).choose n +
    ∑ j ∈ Icc 1 (n - k),
      ∑ m ∈ Icc j (j + k - 2),
        boundedMonomialCount d m j * d.choose (n - m)

private lemma rhsSum_step (d n k : ℕ) (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) :
    rhsSum d n (k + 1) +
      ∑ m ∈ Icc (n - k) (n - 2), boundedMonomialCount d m (n - k) * d.choose (n - m) =
    rhsSum d n k +
      ∑ m ∈ Icc k (n - 2), boundedMonomialCount d m k * d.choose (n - m) := by
  unfold rhsSum
  have hIcc_outer : Icc 1 (n - k) = insert (n - k) (Icc 1 (n - (k + 1))) := by
    ext j
    simp only [mem_Icc, mem_insert]
    omega
  have hnotmem : n - k ∉ Icc 1 (n - (k + 1)) := by
    simp only [mem_Icc]
    omega
  have houter :
      ∑ j ∈ Icc 1 (n - k),
        ∑ m ∈ Icc j (j + k - 2), boundedMonomialCount d m j * d.choose (n - m) =
      (∑ m ∈ Icc (n - k) (n - 2), boundedMonomialCount d m (n - k) * d.choose (n - m)) +
      ∑ j ∈ Icc 1 (n - (k + 1)),
        ∑ m ∈ Icc j (j + k - 2), boundedMonomialCount d m j * d.choose (n - m) := by
    rw [hIcc_outer, sum_insert hnotmem]
    have heq : n - k + k - 2 = n - 2 := by omega
    rw [heq]
  have hinner :
      ∑ j ∈ Icc 1 (n - (k + 1)),
        ∑ m ∈ Icc j (j + (k + 1) - 2), boundedMonomialCount d m j * d.choose (n - m) =
      (∑ j ∈ Icc 1 (n - (k + 1)),
        ∑ m ∈ Icc j (j + k - 2), boundedMonomialCount d m j * d.choose (n - m)) +
      ∑ j ∈ Icc 1 (n - (k + 1)),
        boundedMonomialCount d (j + k - 1) j * d.choose (n - (j + k - 1)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    have hIcc_in : Icc j (j + (k + 1) - 2) =
        insert (j + k - 1) (Icc j (j + k - 2)) := by
      ext m
      simp only [mem_Icc, mem_insert]
      omega
    have hnm_in : j + k - 1 ∉ Icc j (j + k - 2) := by
      simp only [mem_Icc]
      omega
    rw [hIcc_in, sum_insert hnm_in, add_comm]
  have hreindex :
      ∑ j ∈ Icc 1 (n - (k + 1)),
        boundedMonomialCount d (j + k - 1) j * d.choose (n - (j + k - 1)) =
      ∑ m ∈ Icc k (n - 2), boundedMonomialCount d m k * d.choose (n - m) := by
    have hIm : Icc k (n - 2) =
        (Icc 1 (n - (k + 1))).image (fun j => j + k - 1) := by
      ext m
      simp only [mem_Icc, mem_image]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨m + 1 - k, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩; omega
    rw [hIm, sum_image (fun a ha b hb h => by
      have := (mem_Icc.mp ha).1
      have := (mem_Icc.mp hb).1
      omega)]
    refine sum_congr rfl fun j hj => ?_
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    have hsym := bmc_symm d (j + k - 1) k (by omega)
    have heq : j + k - 1 + 1 - k = j := by omega
    rw [heq] at hsym
    rw [hsym]
  rw [houter, hinner, hreindex]
  omega

theorem main_proof : ∀ d n k : ℕ, 2 ≤ d → 1 ≤ k → k ≤ n →
    boundedMonomialCount d n k =
      (d - 1).choose n +
        ∑ j ∈ Icc 1 (n - k),
          ∑ m ∈ Icc j (j + k - 2),
            boundedMonomialCount d m j * d.choose (n - m) := by
  intro d n k hd hk1 hkn
  change OMA.S_mo_131398.boundedMonomialCount d n k = rhsSum d n k
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      unfold rhsSum
      have hempty : ∀ j ∈ Icc 1 (n - 1),
          Icc j (j + 1 - 2) = ∅ := by
        intro j hj
        have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
        ext m; simp only [mem_Icc, notMem_empty, iff_false]; omega
      have hzero :
          ∑ j ∈ Icc 1 (n - 1),
            ∑ m ∈ Icc j (j + 1 - 2),
              OMA.S_mo_131398.boundedMonomialCount d m j * d.choose (n - m) = 0 := by
        refine sum_eq_zero fun j hj => ?_
        rw [hempty j hj, sum_empty]
      rw [hzero, add_zero, bmc_one d n hd (by omega)]
    · have hprev := ih (by omega) (by omega)
      have h1 := bmc_step d n k hd (by omega) hkn
      have h2 := rhsSum_step d n k (by omega) hkn
      omega

end OMA_mo_131398

theorem OMA.solution : type_of% @OMA.S_mo_131398.main := OMA_mo_131398.main_proof
