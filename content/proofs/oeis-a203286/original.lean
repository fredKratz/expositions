import OMAStatements.S_oeis_a203286

/-!
Proves Hardin's empirical recurrence and Barker's three conjectured formulas
for OEIS A203286. The exact canonical sorted-array count is unchanged.

Sorted arrays correspond to their seven multiplicities. The balanced-count
and balanced-sum equations imply an oriented difference (r,-2r,r) between
the positive and negative multiplicity triples. Four remaining nonnegative
parameters sum to n-2r, giving
  a(n) = choose(n+3,3) + 2 * sum_{1 <= r <= n/2} choose(n-2r+3,3).
The two-step recurrence of this binomial sum proves both parity formulas;
the registered recurrence and generating function follow exactly.

Sources and credits: https://oeis.org/A203286
R. H. Hardin's sequence and empirical recurrence; Colin Barker's conjectured
generating function and quartics; canonical statement by @goncalomsdias.
The multiplicity parametrization and complete proof are supplied here.
-/

/- A203286Defs -/
section

open scoped BigOperators

namespace A203286

def HistPred (n : ℕ) (c : Fin 7 → ℕ) : Prop :=
  (∑ i, c i) = 2 * n ∧
    c 4 + c 5 + c 6 = c 0 + c 1 + c 2 ∧
    3 * c 0 + 2 * c 1 + c 2 = c 4 + 2 * c 5 + 3 * c 6

abbrev Histogram (n : ℕ) := {c : Fin 7 → ℕ // HistPred n c}

def countC (n : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (n / 2 + 1), (if r = 0 then 1 else 2) * (n - 2 * r + 3).choose 3

end A203286

end

/- A203286Count -/
section

namespace A203286Count

open scoped BigOperators
open A203286

lemma count_plus (n : ℕ) : countC n + (n + 3).choose 3 =
    2 * ∑ r ∈ Finset.range (n / 2 + 1), (n - 2*r + 3).choose 3 := by
  unfold countC
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.add_one_ne_zero, if_false, if_true, mul_zero, Nat.sub_zero, one_mul]
  rw [← Finset.mul_sum]
  ring

lemma count_step (n : ℕ) : countC (n + 2) =
    countC n + (n + 5).choose 3 + (n + 3).choose 3 := by
  have hs : countC (n + 2) =
      2 * (∑ r ∈ Finset.range (n / 2 + 1), (n - 2*r + 3).choose 3) +
        (n + 5).choose 3 := by
    unfold countC
    rw [show (n + 2) / 2 + 1 = (n / 2 + 1) + 1 by omega,
      Finset.sum_range_succ']
    simp only [Nat.add_one_ne_zero, if_false, if_true, mul_zero, Nat.sub_zero, one_mul]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro r hr
    congr 2
    omega
  have hc := count_plus n
  omega

lemma choose_three (n : ℕ) :
    6 * (n + 3).choose 3 = (n + 1) * (n + 2) * (n + 3) := by
  have h2 := Nat.add_one_mul_choose_eq (n + 1) 1
  have h3 := Nat.add_one_mul_choose_eq (n + 2) 2
  simp only [Nat.choose_one_right] at h2
  have h2' := congrArg (fun k : ℕ => k * (n + 3)) h2
  nlinarith

lemma even_count (r : ℕ) : 3 * countC (2 * r) =
    (r + 1)^2 * (2*r^2 + 4*r + 3) := by
  induction r with
  | zero => norm_num [countC]
  | succ r ih =>
      rw [show 2 * (r + 1) = 2*r + 2 by omega, count_step]
      have h0 := choose_three (2*r)
      have h2 := choose_three (2*r + 2)
      nlinarith

lemma odd_count (r : ℕ) : 3 * countC (2 * r + 1) =
    2*(r + 1)*(r + 2)*(r^2 + 3*r + 3) := by
  induction r with
  | zero => norm_num [countC]
  | succ r ih =>
      rw [show 2 * (r + 1) + 1 = (2*r + 1) + 2 by omega, count_step]
      have h0 := choose_three (2*r + 1)
      have h2 := choose_three ((2*r + 1) + 2)
      nlinarith

lemma closed_even (n : ℕ) (hn : Even n) :
    (countC n : ℚ) = (48 + 80*n + 52*n^2 + 16*n^3 + 2*n^4) / 48 := by
  obtain ⟨r, hr⟩ := hn
  have hn' : n = 2*r := by omega
  rw [hn']
  have hc := even_count r
  have hq : 3 * (countC (2*r) : ℚ) = (r+1)^2 * (2*r^2+4*r+3) := by
    exact_mod_cast hc
  push_cast
  nlinarith

lemma closed_odd (n : ℕ) (hn : Odd n) :
    (countC n : ℚ) = (42 + 80*n + 52*n^2 + 16*n^3 + 2*n^4) / 48 := by
  obtain ⟨r, hr⟩ := hn
  have hn' : n = 2*r + 1 := by omega
  rw [hn']
  have hc := odd_count r
  have hq : 3 * (countC (2*r+1) : ℚ) =
      2*(r+1)*(r+2)*(r^2+3*r+3) := by exact_mod_cast hc
  push_cast
  nlinarith

end A203286Count

end

/- A203286GF -/
section

open PowerSeries

namespace A203286GF

theorem scaled (f : ℕ → ℕ)
    (he : ∀ n, 1 ≤  n → Even n →
      (f n : ℚ) = (48 + 80 * n + 52 * n ^ 2 + 16 * n ^ 3 + 2 * n ^ 4) / 48)
    (ho : ∀ n, 1 ≤  n → Odd n →
      (f n : ℚ) = (42 + 80 * n + 52 * n ^ 2 + 16 * n ^ 3 + 2 * n ^ 4) / 48)
    (n : ℕ) (hn : 1 ≤  n) :
    48 * (f n : ℚ) = 48 + 80 * n + 52 * n ^ 2 + 16 * n ^ 3 + 2 * n ^ 4 -
      if n % 2 = 0 then 0 else 6 := by
  by_cases hm : n % 2 = 0
  · rw [if_pos hm, he n hn (Nat.even_iff.mpr hm)]
    ring
  · have hmod : n % 2 = 1 := by omega
    rw [if_neg hm, ho n hn (Nat.odd_iff.mpr hmod)]
    ring

theorem recurrence (f : ℕ → ℕ)
    (hs : ∀ n, 1 ≤  n →
      48 * (f n : ℚ) = 48 + 80 * n + 52 * n ^ 2 + 16 * n ^ 3 + 2 * n ^ 4 -
        if n % 2 = 0 then 0 else 6)
    (n : ℕ) (hn : 7 ≤  n) :
    (f n : ℤ) = 4 * f (n - 1) - 5 * f (n - 2) + 5 * f (n - 4) -
      4 * f (n - 5) + f (n - 6) := by
  have h0 := hs n (by omega)
  have h1 := hs (n - 1) (by omega)
  have h2 := hs (n - 2) (by omega)
  have h4 := hs (n - 4) (by omega)
  have h5 := hs (n - 5) (by omega)
  have h6 := hs (n - 6) (by omega)
  have hm2 : (n - 2) % 2 = n % 2 := by omega
  have hm4 : (n - 4) % 2 = n % 2 := by omega
  have hm6 : (n - 6) % 2 = n % 2 := by omega
  have hm5 : (n - 5) % 2 = (n - 1) % 2 := by omega
  rw [hm2] at h2
  rw [hm4] at h4
  rw [hm6] at h6
  rw [hm5] at h5
  simp only [Nat.cast_sub (by omega : 1 ≤  n),
    Nat.cast_sub (by omega : 2 ≤  n), Nat.cast_sub (by omega : 4 ≤  n),
    Nat.cast_sub (by omega : 5 ≤  n), Nat.cast_sub (by omega : 6 ≤  n),
    Nat.cast_ofNat, Nat.cast_one] at h1 h2 h4 h5 h6
  have hrec : (f n : ℚ) = 4 * f (n - 1) - 5 * f (n - 2) + 5 * f (n - 4) -
      4 * f (n - 5) + f (n - 6) := by
    nlinarith
  exact_mod_cast hrec

theorem coeff_X_mul' (F : PowerSeries ℤ) (n : ℕ) :
    coeff n (X * F) = if 1 ≤  n then coeff (n - 1) F else 0 := by
  simpa using coeff_X_pow_mul' F 1 n

theorem generating_function (f : ℕ → ℕ)
    (hs : ∀ n, 1 ≤  n →
      48 * (f n : ℚ) = 48 + 80 * n + 52 * n ^ 2 + 16 * n ^ 3 + 2 * n ^ 4 -
        if n % 2 = 0 then 0 else 6) :
    (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (f n : ℤ)) *
      ((1 - X) ^ 5 * (1 + X)) =
        X * (4 - 4 * X + 5 * X ^ 3 - 4 * X ^ 4 + X ^ 5) := by
  have hd (F : PowerSeries ℤ) :
      F * ((1 - X) ^ 5 * (1 + X)) =
      F - C 4 * (X * F) + C 5 * (X ^ 2 * F) -
        C 5 * (X ^ 4 * F) + C 4 * (X ^ 5 * F) - X ^ 6 * F := by
    simp only [map_ofNat]
    ring
  have hp :
      (X * (4 - 4 * X + 5 * X ^ 3 - 4 * X ^ 4 + X ^ 5) : PowerSeries ℤ) =
      C 4 * X - C 4 * X ^ 2 + C 5 * X ^ 4 - C 4 * X ^ 5 + X ^ 6 := by
    simp only [map_ofNat]
    ring
  have initial : ∀ n, 1 ≤  n → n ≤  6 →
      f n = (![0, 4, 12, 28, 57, 104, 176] : Fin 7 → ℕ)
        ⟨n % 7, Nat.mod_lt _ (by decide)⟩ := by
    intro n hn hle
    have hh := hs n hn
    interval_cases n <;> norm_num at hh ⊢ <;> norm_cast at hh <;> omega
  have h1 := initial 1 (by decide) (by decide)
  have h2 := initial 2 (by decide) (by decide)
  have h3 := initial 3 (by decide) (by decide)
  have h4 := initial 4 (by decide) (by decide)
  have h5 := initial 5 (by decide) (by decide)
  have h6 := initial 6 (by decide) (by decide)
  norm_num at h1 h2 h3 h4 h5 h6
  rw [hd, hp]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_mul', coeff_X_pow_mul',
    coeff_mk, coeff_X, coeff_X_pow]
  by_cases hn : n < 7
  · interval_cases n <;> norm_num [h1, h2, h3, h4, h5, h6]
  · simp (disch := omega) only [if_pos, if_neg]
    have hrec := recurrence f hs n (by omega)
    linarith

end A203286GF

end

/- A203286Final -/
section

open PowerSeries
open OMA.S_oeis_a203286

namespace A203286Complete

theorem result (hcount : ∀ n, a n = A203286.countC n) :
    (∀ n : ℕ, 7 ≤  n →
      (a n : ℤ) = 4 * a (n - 1) - 5 * a (n - 2) + 5 * a (n - 4) - 4 * a (n - 5) + a (n - 6)) ∧
    (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) * ((1 - X) ^ 5 * (1 + X)) =
      X * (4 - 4 * X + 5 * X ^ 3 - 4 * X ^ 4 + X ^ 5) ∧
    (∀ n : ℕ, 1 ≤  n → Even n →
      (a n : ℚ) = (48 + 80 * n + 52 * n ^ 2 + 16 * n ^ 3 + 2 * n ^ 4) / 48) ∧
    (∀ n : ℕ, 1 ≤  n → Odd n →
      (a n : ℚ) = (42 + 80 * n + 52 * n ^ 2 + 16 * n ^ 3 + 2 * n ^ 4) / 48) := by
  have he : ∀ n : ℕ, 1 ≤  n → Even n →
      (a n : ℚ) = (48 + 80 * n + 52 * n ^ 2 + 16 * n ^ 3 + 2 * n ^ 4) / 48 := by
    intro n _ hn
    rw [hcount n]
    exact A203286Count.closed_even n hn
  have ho : ∀ n : ℕ, 1 ≤  n → Odd n →
      (a n : ℚ) = (42 + 80 * n + 52 * n ^ 2 + 16 * n ^ 3 + 2 * n ^ 4) / 48 := by
    intro n _ hn
    rw [hcount n]
    exact A203286Count.closed_odd n hn
  refine ⟨?_, ?_, he, ho⟩
  · exact A203286GF.recurrence a (A203286GF.scaled a he ho)
  · exact A203286GF.generating_function a (A203286GF.scaled a he ho)

end A203286Complete

end

/- A203286Array -/
section

open scoped BigOperators

namespace A203286Array

open A203286

def histogram {N : ℕ} (f : Fin N → Fin 7) (j : Fin 7) : ℕ :=
  (List.ofFn f).count j

theorem histogram_sum {N : ℕ} (f : Fin N → Fin 7) (j : Fin 7) :
    histogram f j = ∑ i, if f i = j then 1 else 0 := by
  induction N with
  | zero => simp [histogram]
  | succ N ih =>
      simp only [histogram, List.ofFn_succ, List.count_cons, Fin.sum_univ_succ]
      rw [← ih (fun i => f i.succ)]
      simp only [beq_iff_eq]
      exact Nat.add_comm _ _

theorem histogram_total {N : ℕ} (f : Fin N → Fin 7) :
    ∑ j, histogram f j = N := by
  simp_rw [histogram_sum]
  rw [Finset.sum_comm]
  simp

theorem sum_histogram {N : ℕ} (f : Fin N → Fin 7) (v : Fin 7 → ℤ) :
    ∑ i, v (f i) = ∑ j, (histogram f j : ℤ) * v j := by
  simp_rw [histogram_sum, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

theorem histogram_injective {N : ℕ} {f g : Fin N → Fin 7}
    (hf : Monotone f) (hg : Monotone g) (h : histogram f = histogram g) : f = g := by
  apply List.ofFn_injective
  apply List.Perm.eq_of_pairwise' (r := (· ≤  ·))
  · exact List.pairwise_ofFn.mpr (fun _ _ hij => hf hij.le)
  · exact List.pairwise_ofFn.mpr (fun _ _ hij => hg hij.le)
  · apply List.perm_iff_count.mpr
    intro j
    exact congrFun h j

theorem histogram_surjective {N : ℕ} (c : Fin 7 → ℕ) (hc : ∑ j, c j = N) :
    ∃ f : Fin N → Fin 7, Monotone f ∧ histogram f = c := by
  let s : Sym (Fin 7) N := (Sym.equivNatSumOfFintype (Fin 7) N).symm ⟨c, hc⟩
  let l := (s : Multiset (Fin 7)).sort (· ≤  ·)
  have hl : l.length = N := by simp [l]
  let f : Fin N → Fin 7 := fun i => l.get (Fin.cast hl.symm i)
  have hfl : List.ofFn f = l := by
    apply List.ext_getElem
    · simpa using hl.symm
    · intro i hi hj
      simp [f]
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    exact (Multiset.pairwise_sort (s : Multiset (Fin 7)) (· ≤  ·)).sortedLE.monotone_get
      (by simpa using hij)
  · funext j
    change (List.ofFn f).count j = c j
    rw [hfl]
    have he := congrArg (fun z : {p : Fin 7 → ℕ // ∑ i, p i = N} => z.1 j)
      ((Sym.equivNatSumOfFintype (Fin 7) N).apply_symm_apply ⟨c, hc⟩)
    have hcnt : (s : Multiset (Fin 7)).count j = c j := by
      simpa only [Sym.coe_equivNatSumOfFintype_apply_apply] using he
    simpa only [l, ← Multiset.coe_count, Multiset.sort_eq] using hcnt

end A203286Array

end

/- A203286ArrayFinal -/
section

open scoped BigOperators

namespace A203286Array

open A203286

def encode (j : Fin 7) : ℤ := (j.val : ℤ) - 3

theorem sum_histogram_nat {N : ℕ} (g : Fin N → Fin 7) (v : Fin 7 → ℕ) :
    ∑ i, v (g i) = ∑ j, histogram g j * v j := by
  exact_mod_cast sum_histogram g (fun j => (v j : ℤ))

theorem positive_histogram {N : ℕ} (g : Fin N → Fin 7) :
    (Finset.univ.filter fun i => 0 < encode (g i)).card =
      histogram g 4 + histogram g 5 + histogram g 6 := by
  have h := sum_histogram_nat g (fun j => if 0 < encode j then 1 else 0)
  norm_num [encode, Fin.sum_univ_succ, Fin.succ] at h
  simpa [encode, sub_pos, Nat.add_assoc] using h

theorem negative_histogram {N : ℕ} (g : Fin N → Fin 7) :
    (Finset.univ.filter fun i => encode (g i) < 0).card =
      histogram g 0 + histogram g 1 + histogram g 2 := by
  have h := sum_histogram_nat g (fun j => if encode j < 0 then 1 else 0)
  norm_num [encode, Fin.sum_univ_succ, Fin.succ] at h
  simpa [encode, sub_neg, Nat.add_assoc] using h

theorem histPred_iff {n : ℕ} (g : Fin (2 * n) → Fin 7) :
    HistPred n (histogram g) ↔
      (∑ i, encode (g i) = 0 ∧
      (Finset.univ.filter fun i => 0 < encode (g i)).card =
        (Finset.univ.filter fun i => encode (g i) < 0).card) := by
  have hs := sum_histogram g encode
  norm_num [encode, Fin.sum_univ_succ, Fin.succ, Fin.reduceFinMk] at hs
  have hs' : (∑ i, encode (g i)) =
      (histogram g 0 : ℤ) * (-3) + ((histogram g 1 : ℤ) * (-2) +
        (-(histogram g 2 : ℤ) + ((histogram g 4 : ℤ) +
          ((histogram g 5 : ℤ) * 2 + (histogram g 6 : ℤ) * 3)))) := by
    convert hs using 1 <;> simp [encode, Finset.sum_sub_distrib]
  clear hs
  rw [positive_histogram, negative_histogram]
  unfold HistPred
  rw [histogram_total]
  constructor
  · rintro ⟨_, hb, hw⟩
    refine ⟨?_, hb⟩
    omega
  · rintro ⟨hw, hb⟩
    refine ⟨rfl, hb, ?_⟩
    omega

abbrev Good (n : ℕ) := {f : Fin (2 * n) → ℤ //
  Monotone f ∧ (∀ i, -3 ≤  f i ∧ f i ≤  3) ∧ ∑ i, f i = 0 ∧
    (Finset.univ.filter fun i => 0 < f i).card = (Finset.univ.filter fun i => f i < 0).card}

def toNatArray {n : ℕ} (f : Good n) : Fin (2 * n) → Fin 7 := fun i =>
  ⟨(f.1 i + 3).toNat, by have h := f.2.2.1 i; omega⟩

theorem encode_toNat {n : ℕ} (f : Good n) (i : Fin (2 * n)) :
    encode (toNatArray f i) = f.1 i := by
  have h := f.2.2.1 i
  simp only [encode, toNatArray]
  omega

theorem toNat_monotone {n : ℕ} (f : Good n) : Monotone (toNatArray f) := by
  intro i j hij
  have h := f.2.1 hij
  change (f.1 i + 3).toNat ≤  (f.1 j + 3).toNat
  omega

def arrayHistogram {n : ℕ} (f : Good n) : Histogram n :=
  ⟨histogram (toNatArray f), (histPred_iff _).mpr (by
    simpa only [encode_toNat] using f.2.2.2)⟩

theorem arrayHistogram_injective (n : ℕ) : Function.Injective (@arrayHistogram n) := by
  intro f g h
  have hh : histogram (toNatArray f) = histogram (toNatArray g) := congrArg Subtype.val h
  have he := histogram_injective (toNat_monotone f) (toNat_monotone g) hh
  apply Subtype.ext
  funext i
  have hi := congrArg encode (congrFun he i)
  simpa only [encode_toNat] using hi

theorem arrayHistogram_surjective (n : ℕ) : Function.Surjective (@arrayHistogram n) := by
  intro c
  obtain ⟨g, hg, hgc⟩ := histogram_surjective c.1 c.2.1
  have hc : HistPred n (histogram g) := by simpa only [hgc] using c.2
  have hp := (histPred_iff g).mp hc
  let f : Good n := ⟨fun i => encode (g i), by
    refine ⟨?_, ?_, hp⟩
    · intro i j hij
      have h := hg hij
      dsimp [encode]
      omega
    · intro i
      have h := (g i).isLt
      dsimp [encode]
      omega⟩
  refine ⟨f, ?_⟩
  have hgf : toNatArray f = g := by
    funext i
    apply Fin.ext
    dsimp [toNatArray, f, encode]
    omega
  apply Subtype.ext
  change histogram (toNatArray f) = c.1
  rw [hgf, hgc]

theorem array_card (n : ℕ) : OMA.S_oeis_a203286.a n = Nat.card (Histogram n) := by
  change Nat.card (Good n) = Nat.card (Histogram n)
  exact Nat.card_congr (Equiv.ofBijective (@arrayHistogram n)
    ⟨arrayHistogram_injective n, arrayHistogram_surjective n⟩)

end A203286Array

end

/- A203286Hist -/
section

open scoped BigOperators

namespace A203286

abbrev Comp (N : ℕ) := {c : Fin 4 → ℕ // ∑ i, c i = N}

noncomputable instance compFinite (N : ℕ) : Finite (Comp N) :=
  Finite.of_equiv (Sym (Fin 4) N) (Sym.equivNatSumOfFintype (Fin 4) N)

theorem comp_card (N : ℕ) : Nat.card (Comp N) = (N + 3).choose 3 := by
  rw [← Nat.card_congr (Sym.equivNatSumOfFintype (Fin 4) N), Sym.natCard_sym_eq_choose]
  simp only [Nat.card_fin]
  have he : 4 + N - 1 = N + 3 := by omega
  rw [he, ← Nat.choose_symm (by omega : N ≤  N + 3)]
  congr 1
  omega

abbrev Params (n : ℕ) :=
  Σ r : Fin (n / 2 + 1), Fin (if (r : ℕ) = 0 then 1 else 2) × Comp (n - 2 * r)

def paramCounts (r sign : ℕ) (c : Fin 4 → ℕ) : Fin 7 → ℕ :=
  if sign = 0 then
    ![c 2 + r, c 1, c 0 + r, 2 * c 3, c 0, c 1 + 2 * r, c 2]
  else
    ![c 2, c 1 + 2 * r, c 0, 2 * c 3, c 0 + r, c 1, c 2 + r]

theorem paramCounts_valid {n r : ℕ} (hr : r ≤  n / 2)
    (sign : ℕ) (c : Comp (n - 2 * r)) : HistPred n (paramCounts r sign c) := by
  rcases c with ⟨c, hc⟩
  simp only [Fin.sum_univ_four] at hc
  have hb : 2 * r ≤  n := by omega
  unfold HistPred paramCounts
  split
  · constructor
    · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      change (c 2+r) + (c 1 + ((c 0+r) + (2*c 3 + (c 0 + ((c 1+2*r) + c 2))))) = 2*n
      omega
    · change c 0 + (c 1+2*r) + c 2 = (c 2+r) + c 1 + (c 0+r) ∧
        3*(c 2+r) + 2*c 1 + (c 0+r) = c 0 + 2*(c 1+2*r) + 3*c 2
      omega
  · constructor
    · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      change c 2 + ((c 1+2*r) + (c 0 + (2*c 3 + ((c 0+r) + (c 1 + (c 2+r)))))) = 2*n
      omega
    · change (c 0+r) + c 1 + (c 2+r) = c 2 + (c 1+2*r) + c 0 ∧
        3*c 2 + 2*(c 1+2*r) + c 0 = (c 0+r) + 2*c 1 + 3*(c 2+r)
      omega

def toHist {n : ℕ} (p : Params n) : Histogram n :=
  ⟨paramCounts p.1 p.2.1 p.2.2, paramCounts_valid (by omega) _ _⟩

theorem toHist_injective (n : ℕ) : Function.Injective (@toHist n) := by
  rintro ⟨⟨r, hr⟩, ⟨⟨s, hs⟩, ⟨c, hc⟩⟩⟩ ⟨⟨r', hr'⟩, ⟨⟨s', hs'⟩, ⟨c', hc'⟩⟩⟩ he
  have h : paramCounts r s c = paramCounts r' s' c' := congrArg Subtype.val he
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  have h5 := congrFun h 5
  have h6 := congrFun h 6
  have hsle : s ≤  1 := by split_ifs at hs <;> omega
  have hsle' : s' ≤  1 := by split_ifs at hs' <;> omega
  have hsr : r = 0 → s = 0 := by intro hz; simp [hz] at hs; omega
  have hsr' : r' = 0 → s' = 0 := by intro hz; simp [hz] at hs'; omega
  have heqs : r = r' ∧ s = s' ∧ c = c' := by
    by_cases hz : s = 0 <;> by_cases hz' : s' = 0 <;>
      simp [paramCounts, hz, hz'] at h0 h1 h2 h3 h4 h5 h6
    all_goals
      have hrr : r = r' := by omega
      have hss : s = s' := by omega
      refine ⟨hrr, hss, ?_⟩
      funext i
      fin_cases i <;> dsimp <;> omega
  rcases heqs with ⟨rfl, rfl, rfl⟩
  rfl

theorem toHist_surjective (n : ℕ) : Function.Surjective (@toHist n) := by
  rintro ⟨c, hsum, hbal, hweight⟩
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hsum
  change c 0 + (c 1 + (c 2 + (c 3 + (c 4 + (c 5 + c 6))))) = 2*n at hsum
  by_cases hge : c 6 ≤  c 0
  · let r := c 0 - c 6
    have hr : r ≤  n / 2 := by dsimp [r]; omega
    have hc : c 4 + c 1 + c 6 + c 3 / 2 = n - 2 * r := by dsimp [r]; omega
    let q : Comp (n - 2 * r) := ⟨![c 4, c 1, c 6, c 3 / 2], by
      simpa [Fin.sum_univ_four] using hc⟩
    refine ⟨⟨⟨r, by omega⟩, ⟨⟨0, by split_ifs <;> decide⟩, q⟩⟩, ?_⟩
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [toHist, paramCounts, q, r] <;> omega
  · let r := c 6 - c 0
    have hrpos : 0 < r := by dsimp [r]; omega
    have hr : r ≤  n / 2 := by dsimp [r]; omega
    have hc : c 2 + c 5 + c 0 + c 3 / 2 = n - 2 * r := by dsimp [r]; omega
    let q : Comp (n - 2 * r) := ⟨![c 2, c 5, c 0, c 3 / 2], by
      simpa [Fin.sum_univ_four] using hc⟩
    refine ⟨⟨⟨r, by omega⟩, ⟨⟨1, by simp [Nat.ne_of_gt hrpos]⟩, q⟩⟩, ?_⟩
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [toHist, paramCounts, q, r] <;> omega

noncomputable def paramEquiv (n : ℕ) : Params n ≃ Histogram n :=
  Equiv.ofBijective toHist ⟨toHist_injective n, toHist_surjective n⟩

theorem histogram_card (n : ℕ) : Nat.card (Histogram n) = countC n := by
  rw [← Nat.card_congr (paramEquiv n), Nat.card_sigma]
  simp only [Nat.card_prod, Nat.card_fin, comp_card]
  exact Fin.sum_univ_eq_sum_range
    (fun r : ℕ => (if r = 0 then 1 else 2) * (n - 2*r + 3).choose 3) _

end A203286

end

/- A203286Verified -/
section

open PowerSeries OMA.S_oeis_a203286

namespace A203286Verified

theorem result :
    (∀ n : ℕ, 7 ≤  n →
      (a n : ℤ) = 4 * a (n - 1) - 5 * a (n - 2) + 5 * a (n - 4) - 4 * a (n - 5) + a (n - 6)) ∧
    (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) * ((1 - X) ^ 5 * (1 + X)) =
      X * (4 - 4 * X + 5 * X ^ 3 - 4 * X ^ 4 + X ^ 5) ∧
    (∀ n : ℕ, 1 ≤  n → Even n →
      (a n : ℚ) = (48 + 80 * n + 52 * n ^ 2 + 16 * n ^ 3 + 2 * n ^ 4) / 48) ∧
    (∀ n : ℕ, 1 ≤  n → Odd n →
      (a n : ℚ) = (42 + 80 * n + 52 * n ^ 2 + 16 * n ^ 3 + 2 * n ^ 4) / 48) :=
  A203286Complete.result fun n =>
    (A203286Array.array_card n).trans (A203286.histogram_card n)

end A203286Verified

end

theorem OMA.solution : type_of% @OMA.S_oeis_a203286.main :=
  A203286Verified.result
