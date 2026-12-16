import OMAStatements.S_oeis_a276102
import Mathlib

/-!
Proof of the fractional-index integrality claim for OEIS A276102.

Method. For n divisible by 5, a(n) is an integral factorial ratio of integer arguments, and
its integrality follows from Legendre's formula once Landau's step-function inequality holds;
reducing n modulo Q puts this on a finite grid that the kernel checks by `decide`.

For n prime to 5, each fractional factorial of the numerator is paired with one of the
denominator with the same fractional part; their quotient is a power of 5 times a product of an
arithmetic progression with difference 5 (`ffact_prog`). For a prime p other than 5, the p-adic
valuation of such a progression counts the multiples of p^k in a residue class of an interval
(`cnt_closed`); the resulting local inequality is reduced modulo 5*p^k to a finite grid checked by
`decide +kernel` (`core`, `local_ineq`). For p = 5 the progressions are prime to 5 and the integer
factorials satisfy Landau's inequality.

Attribution. The lemmas factorial_prod_ne_zero, padic_prod_factorial, factorial_prod_dvd_of_floor,
quotient_cast_integral, mul_div_reduce and grid_floor, and the proof of ffact_half_odd, are adapted
from the-omega-institute/trureturing, file
D5/S3/Arith/FactorialRatio/OeisA347854BalaHalfIndexIntegral.lean, and
padic_eq_card, padic_finset_prod and the bijection in cnt_closed from
D5/S3/Arith/FactorialRatio/OeisA347855BalaThirdIndexIntegral.lean (commit
ff444aeb6b57ff09b8e46cfa5b8e62baf80d7efa), Copyright the-omega-institute contributors, used under the
Apache License, Version 2.0. The remaining lemmas and the assembly for this entry are new.
-/

namespace A276102P

open OMA.S_oeis_a276102

lemma factorial_prod_ne_zero (L : List ℕ) : (L.map Nat.factorial).prod ≠ 0 := by
  simp [Nat.factorial_ne_zero]

lemma padic_prod_factorial (p : ℕ) [hp : Fact p.Prime] (L : List ℕ) :
    padicValNat p (L.map Nat.factorial).prod = (L.map (fun n => padicValNat p n.factorial)).sum := by
  rw [← Fin.prod_univ_fun_getElem L Nat.factorial, ← Fin.sum_univ_fun_getElem L (fun n => padicValNat p n.factorial)]
  have hf (i : Fin L.length) (_hi : i ∈ Finset.univ) : (L[i.val]).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hh : (padicValNat p (∏ i : Fin L.length, (L[i.val]).factorial) : ℕ∞) =
      ((∑ i : Fin L.length, padicValNat p (L[i.val]).factorial : ℕ) : ℕ∞) := by
    rw [padicValNat_eq_emultiplicity (Finset.prod_ne_zero_iff.mpr hf), Nat.cast_sum]
    exact (Finset.emultiplicity_prod (Nat.prime_iff.mp hp.out) Finset.univ (fun i : Fin L.length => (L[i.val]).factorial)).trans
      (Finset.sum_congr rfl (fun i hi => (padicValNat_eq_emultiplicity (hf i hi)).symm))
  exact_mod_cast hh

lemma factorial_prod_dvd_of_floor (A B : List ℕ)
    (h : ∀ q : ℕ, 0 < q →
      (B.map (fun n => n / q)).sum ≤ (A.map (fun n => n / q)).sum) :
    (B.map Nat.factorial).prod ∣ (A.map Nat.factorial).prod := by
  classical
  apply (Nat.factorization_prime_le_iff_dvd (factorial_prod_ne_zero B)
    (factorial_prod_ne_zero A)).mp
  intro p hp
  letI : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp,
    padic_prod_factorial, padic_prod_factorial]
  let bound := (A ++ B).sum + 1
  have vf (m : ℕ) (hm : m ∈ A ++ B) :
      padicValNat p m.factorial = ∑ j ∈ Finset.Ico 1 bound, m / p^j := by
    apply padicValNat_factorial
    have hh : m ≤ (A ++ B).sum := List.le_sum_of_mem hm
    exact lt_of_le_of_lt (p.log_le_self m) (by dsimp [bound]; omega)
  have swap (L : List ℕ) (hL : ∀ x ∈ L, x ∈ A ++ B) :
      (L.map (fun n => padicValNat p n.factorial)).sum =
        ∑ j ∈ Finset.Ico 1 bound, (L.map (fun n => n / p^j)).sum := by
    calc
      _ = (L.map (fun n => ∑ j ∈ Finset.Ico 1 bound, n / p^j)).sum := by
        congr 1
        apply List.map_congr_left
        intro n hn
        exact vf n (hL n hn)
      _ = _ := by
        simpa only [Multiset.map_coe, Multiset.sum_coe] using
          (Multiset.sum_map_sum (m := (L : Multiset ℕ)) (s := Finset.Ico 1 bound) (f := fun n j => n / p^j))
  rw [swap B (by intro x hx; exact List.mem_append_right A hx),
    swap A (by intro x hx; exact List.mem_append_left B hx)]
  exact Finset.sum_le_sum (fun j _ => h (p^j) (pow_pos hp.pos j))

lemma quotient_cast_integral {A B : ℕ} (h : B ∣ A) (hB : B ≠ 0) :
    ∃ z : ℤ, (z : ℝ) = (A : ℝ) / (B : ℝ) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨(k : ℤ), ?_⟩
  rw [hk]
  push_cast
  field_simp

lemma mul_div_reduce (c n q : ℕ) (hq : 0 < q) :
    c*n/q = c*(n/q)+c*(n%q)/q := by
  calc
    c*n/q = (q*(c*(n/q))+c*(n%q))/q := by
      congr 1
      have := Nat.div_add_mod n q
      nlinarith
    _ = c*(n/q)+c*(n%q)/q := by rw [Nat.mul_add_div hq]

lemma grid_floor (L c d r q : ℕ) (hd : 0 < d) (hcd : L = c*d) :
    c*r/q = (L*r/q)/d := by
  rw [Nat.div_div_eq_div_mul, hcd,
    show c*d*r = d*(c*r) by ring,
    show q*d = d*q by ring, Nat.mul_div_mul_left _ _ hd]

lemma sum_split (L Q n : ℕ) (hL : 0 < L) (hQ : 0 < Q) (cs : List ℕ) (hc : ∀ c ∈ cs, c ∣ L) :
    (cs.map (fun c => c * n / Q)).sum =
      cs.sum * (n / Q) + (cs.map (fun c => (L * (n % Q) / Q) / (L / c))).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hcL : c ∣ L := hc c (by simp)
    have ih' := ih (fun x hx => hc x (by simp [hx]))
    have hpos : 0 < L / c := Nat.div_pos (Nat.le_of_dvd hL hcL) (Nat.pos_of_dvd_of_pos hcL hL)
    have h1 : c * n / Q = c * (n / Q) + (L * (n % Q) / Q) / (L / c) := by
      rw [mul_div_reduce c n Q hQ, grid_floor L c (L / c) (n % Q) Q hpos (Nat.mul_div_cancel' hcL).symm]
    simp only [List.map_cons, List.sum_cons]
    rw [ih', h1]
    ring

lemma grid_landau (L : ℕ) (hL : 0 < L) (cs ds : List ℕ) (hc : ∀ c ∈ cs ++ ds, c ∣ L)
    (hs : ds.sum ≤ cs.sum)
    (hg : ∀ v < L, (ds.map (fun d => v / (L / d))).sum ≤ (cs.map (fun c => v / (L / c))).sum)
    (n Q : ℕ) (hQ : 0 < Q) :
    (ds.map (fun d => d * n / Q)).sum ≤ (cs.map (fun c => c * n / Q)).sum := by
  rw [sum_split L Q n hL hQ cs (fun c h => hc c (List.mem_append_left _ h)),
    sum_split L Q n hL hQ ds (fun c h => hc c (List.mem_append_right _ h))]
  have hv : L * (n % Q) / Q < L := by
    apply (Nat.div_lt_iff_lt_mul hQ).mpr
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt n hQ) hL
  have := hg _ hv
  have := Nat.mul_le_mul_right (n / Q) hs
  omega

/-- Landau-type divisibility for factorials of `k * n / 2`. -/
lemma half_dvd (L : ℕ) (hL : 0 < L) (cs ds : List ℕ) (hc : ∀ c ∈ cs ++ ds, c ∣ L)
    (hs : ds.sum ≤ cs.sum)
    (hg : ∀ v < L, (ds.map (fun d => v / (L / d))).sum ≤ (cs.map (fun c => v / (L / c))).sum)
    (n : ℕ) :
    ((ds.map (fun k => k * n / 2)).map Nat.factorial).prod ∣
      ((cs.map (fun k => k * n / 2)).map Nat.factorial).prod := by
  apply factorial_prod_dvd_of_floor
  intro q hq
  simp only [List.map_map, Function.comp_def, Nat.div_div_eq_div_mul]
  exact grid_landau L hL cs ds hc hs hg n (2 * q) (by omega)

lemma ffact_nat (n : ℕ) : ffact (n : ℝ) = (n.factorial : ℝ) := by
  simp [ffact, Real.Gamma_nat_eq_factorial]

lemma ffact_half_even (t : ℕ) (ht : t % 2 = 0) : ffact ((t : ℝ) / 2) = ((t / 2).factorial : ℝ) := by
  have he : (t : ℝ) / 2 = ((t / 2 : ℕ) : ℝ) := by
    rw [Nat.cast_div (Nat.dvd_of_mod_eq_zero ht) (by norm_num)]; norm_num
  rw [he, ffact_nat]

lemma ffact_half_odd (t : ℕ) (ht : t % 2 = 1) :
    ffact ((t : ℝ) / 2) = (t.factorial : ℝ) * Real.Gamma (1/2) / (2^t * ((t/2).factorial : ℝ)) := by
  obtain ⟨h, rfl⟩ : ∃ h, t = 2*h+1 := ⟨t/2, by omega⟩
  rw [show (2*h+1)/2 = h by omega]
  rw [ffact, show ((2 * h + 1 : ℕ) : ℝ) / 2 + 1 = (h : ℝ) + 1 + 1/2 by push_cast; ring,
    Real.Gamma_nat_add_one_add_half, Real.Gamma_one_half_eq,
    Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul]
  push_cast
  rw [show 2*h+1 = h+h+1 by omega]
  simp only [pow_add, pow_one]
  field_simp


/-! Progression products for the fractional arguments with denominator 5. -/

/-- The inverse of q modulo 5 (for q prime to 5): q^3 mod 5. -/
def inv5 (q : ℕ) : ℕ := (q % 5) ^ 3 % 5

def prog (a m : ℕ) : ℕ := ∏ k ∈ Finset.range m, (a + 5 * (k + 1))

lemma prog_ne_zero (a m : ℕ) : prog a m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun k _ => by omega)

lemma ffact_pos (x : ℝ) (hx : 0 ≤ x) : 0 < ffact x := Real.Gamma_pos_of_pos (by linarith)

lemma ffact_prog (a m : ℕ) :
    ffact (((a + 5 * m : ℕ) : ℝ) / 5) = ffact ((a : ℝ) / 5) * (prog a m : ℝ) / (5 : ℝ) ^ m := by
  induction m with
  | zero => simp [prog]
  | succ m ih =>
    have h1 : ((a + 5 * (m + 1) : ℕ) : ℝ) / 5 = ((a + 5 * m : ℕ) : ℝ) / 5 + 1 := by
      push_cast; field_simp; ring
    have hy : (0 : ℝ) ≤ ((a + 5 * m : ℕ) : ℝ) / 5 := by positivity
    rw [h1, ffact, Real.Gamma_add_one (by positivity), ← ffact, ih]
    simp only [prog, Finset.prod_range_succ]
    push_cast
    field_simp
    ring

def cntp (a m q : ℕ) : ℕ := ((Finset.range m).filter (fun j => q ∣ a + 5 * (j + 1))).card

lemma padic_eq_card (p n b : ℕ) [hp : Fact p.Prime] (hn : 0 < n) (hb : p.log n < b) :
    padicValNat p n = ((Finset.Ico 1 b).filter (fun k => p ^ k ∣ n)).card := by
  exact_mod_cast ((padicValNat_eq_emultiplicity (p := p) hn.ne') ▸
    Nat.emultiplicity_eq_card_pow_dvd hp.out.ne_one hn hb)

lemma padic_finset_prod {ι : Type*} (p : ℕ) [hp : Fact p.Prime] (S : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ S, f i ≠ 0) :
    padicValNat p (∏ i ∈ S, f i) = ∑ i ∈ S, padicValNat p (f i) := by
  have hh : (padicValNat p (∏ i ∈ S, f i) : ℕ∞) =
      ((∑ i ∈ S, padicValNat p (f i) : ℕ) : ℕ∞) := by
    rw [padicValNat_eq_emultiplicity (Finset.prod_ne_zero_iff.mpr hf), Nat.cast_sum]
    exact (Finset.emultiplicity_prod (Nat.prime_iff.mp hp.out) S f).trans
      (Finset.sum_congr rfl (fun i hi => (padicValNat_eq_emultiplicity (hf i hi)).symm))
  exact_mod_cast hh

lemma padic_prog (p a m K : ℕ) [hp : Fact p.Prime] (hK : a + 5 * m < K) :
    padicValNat p (prog a m) = ∑ k ∈ Finset.Ico 1 K, cntp a m (p ^ k) := by
  classical
  rw [prog, padic_finset_prod p _ _ (by intro i _; omega)]
  have one (j : ℕ) (hj : j ∈ Finset.range m) :
      padicValNat p (a + 5 * (j + 1)) =
        ∑ k ∈ Finset.Ico 1 K, if p ^ k ∣ a + 5 * (j + 1) then 1 else 0 := by
    simp only [Finset.mem_range] at hj
    rw [padic_eq_card p _ K (by omega) (lt_of_le_of_lt (p.log_le_self _) (by nlinarith))]
    exact (Finset.sum_boole (fun k : ℕ => p ^ k ∣ a + 5 * (j + 1)) (Finset.Ico 1 K)).symm
  rw [Finset.sum_congr rfl one, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [cntp, Finset.card_filter]

lemma list_sum_swap {α : Type*} (L : List α) (s : Finset ℕ) (g : α → ℕ → ℕ) :
    (L.map (fun x => ∑ k ∈ s, g x k)).sum = ∑ k ∈ s, (L.map (fun x => g x k)).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

lemma padic_list_prod {α : Type*} (p : ℕ) [hp : Fact p.Prime] (L : List α) (f : α → ℕ)
    (hf : ∀ x, f x ≠ 0) :
    padicValNat p (L.map f).prod = (L.map (fun x => padicValNat p (f x))).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [padicValNat.mul (hf x) (by simp [List.prod_eq_zero_iff, hf]), ih]

lemma mixed_dvd (A B : List ℕ) (PN PD : List (ℕ × ℕ))
    (h : ∀ p k : ℕ, p.Prime → 1 ≤ k →
      (B.map (fun x => x / p ^ k)).sum + (PD.map (fun x => cntp x.1 x.2 (p ^ k))).sum ≤
        (A.map (fun x => x / p ^ k)).sum + (PN.map (fun x => cntp x.1 x.2 (p ^ k))).sum) :
    (B.map Nat.factorial).prod * (PD.map (fun x => prog x.1 x.2)).prod ∣
      (A.map Nat.factorial).prod * (PN.map (fun x => prog x.1 x.2)).prod := by
  classical
  have nzF : ∀ L : List ℕ, (L.map Nat.factorial).prod ≠ 0 := fun L => by
    simp [List.prod_eq_zero_iff, Nat.factorial_ne_zero]
  have nzP : ∀ L : List (ℕ × ℕ), (L.map (fun x => prog x.1 x.2)).prod ≠ 0 := fun L => by
    simp [List.prod_eq_zero_iff, prog_ne_zero]
  apply (Nat.factorization_prime_le_iff_dvd (mul_ne_zero (nzF B) (nzP PD))
    (mul_ne_zero (nzF A) (nzP PN))).mp
  intro p hp
  letI : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp,
    padicValNat.mul (nzF B) (nzP PD), padicValNat.mul (nzF A) (nzP PN),
    padic_list_prod p B _ Nat.factorial_ne_zero, padic_list_prod p PD _ (fun x => prog_ne_zero _ _),
    padic_list_prod p A _ Nat.factorial_ne_zero, padic_list_prod p PN _ (fun x => prog_ne_zero _ _)]
  set K := (A ++ B).sum + ((PN ++ PD).map (fun x => x.1 + 5 * x.2)).sum + 1 with hK
  have vf (L : List ℕ) (hL : ∀ x ∈ L, x ∈ A ++ B) :
      (L.map (fun x => padicValNat p x.factorial)).sum =
        ∑ k ∈ Finset.Ico 1 K, (L.map (fun x => x / p ^ k)).sum := by
    rw [← list_sum_swap]
    congr 1
    apply List.map_congr_left
    intro x hx
    apply padicValNat_factorial
    have := List.le_sum_of_mem (hL x hx)
    exact lt_of_le_of_lt (p.log_le_self x) (by omega)
  have vp (L : List (ℕ × ℕ)) (hL : ∀ x ∈ L, x ∈ PN ++ PD) :
      (L.map (fun x => padicValNat p (prog x.1 x.2))).sum =
        ∑ k ∈ Finset.Ico 1 K, (L.map (fun x => cntp x.1 x.2 (p ^ k))).sum := by
    rw [← list_sum_swap]
    congr 1
    apply List.map_congr_left
    intro x hx
    apply padic_prog
    have : x.1 + 5 * x.2 ≤ ((PN ++ PD).map (fun x => x.1 + 5 * x.2)).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨x, hL x hx, rfl⟩)
    omega
  rw [vf B (fun x hx => List.mem_append_right A hx), vf A (fun x hx => List.mem_append_left B hx),
    vp PD (fun x hx => List.mem_append_right PN hx), vp PN (fun x hx => List.mem_append_left PD hx),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k hk
  exact h p k hp (Finset.mem_Ico.mp hk).1

lemma rcount (lo r : ℕ) (hr : r < 5) (k : ℕ) :
    ((Finset.Ioc lo (lo + k)).filter (fun l => l % 5 = r)).card =
      (lo + k + 5 - r) / 5 - (lo + 5 - r) / 5 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.card_filter] at ih ⊢
    rw [show lo + (k + 1) = (lo + k) + 1 by ring, Finset.sum_Ioc_succ_top (by omega), ih]
    split_ifs with hh <;> omega

lemma cnt_closed (al c be n q : ℕ) (hq : 0 < q) (hqD : q % 5 = 1 ∨ q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4)
    (hab : al * n + 5 * (c * n) = be * n) :
    cntp (al * n) (c * n) q =
      (be * n / q + 5 - al * n % 5 * inv5 q % 5) / 5 - (al * n / q + 5 - al * n % 5 * inv5 q % 5) / 5 := by
  classical
  have key : cntp (al * n) (c * n) q =
      ((Finset.Ioc (al * n / q) (be * n / q)).filter (fun l => l % 5 = al * n % 5 * inv5 q % 5)).card := by
    apply Finset.card_bij (fun j _ => (al * n + 5 * (j + 1)) / q)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      have he : q * ((al * n + 5 * (j + 1)) / q) = al * n + 5 * (j + 1) := Nat.mul_div_cancel' hj.2
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨(Nat.div_lt_iff_lt_mul hq).mpr (by nlinarith),
        (Nat.le_div_iff_mul_le hq).mpr (by nlinarith)⟩, ?_⟩
      set l := (al * n + 5 * (j + 1)) / q
      have hm : q * l % 5 = al * n % 5 := by rw [he]; omega
      rw [Nat.mul_mod] at hm
      rcases hqD with h | h | h | h <;> simp only [inv5, h, Nat.reducePow, Nat.reduceMod] at hm ⊢ <;> omega
    · intro j hj k hk heq
      simp only [Finset.mem_filter, Finset.mem_range] at hj hk
      have hej := Nat.mul_div_cancel' hj.2
      have hek := Nat.mul_div_cancel' hk.2
      rw [heq] at hej
      omega
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hl
      have hlo : al * n < q * l := by
        have := (Nat.div_lt_iff_lt_mul hq).mp hl.1.1
        nlinarith
      have hhi : q * l ≤ be * n := by
        have := (Nat.le_div_iff_mul_le hq).mp hl.1.2
        nlinarith
      have hm : q * l % 5 = al * n % 5 := by
        have h2 := hl.2
        rw [Nat.mul_mod]
        rcases hqD with h | h | h | h <;> simp only [inv5, h, Nat.reducePow, Nat.reduceMod] at h2 ⊢ <;> omega
      set w := q * l
      set t := (w - al * n) / 5
      have ht : w = al * n + 5 * t := by omega
      have htpos : 0 < t := by omega
      have htmax : t ≤ c * n := by omega
      refine ⟨t - 1, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        rw [show al * n + 5 * (t - 1 + 1) = w by omega]
        exact dvd_mul_right q l
      · rw [show al * n + 5 * (t - 1 + 1) = q * l by omega, Nat.mul_div_right _ hq]
  have hle : al * n / q ≤ be * n / q := Nat.div_le_div_right (by omega)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [key, hk, rcount _ _ (Nat.mod_lt _ (by norm_num)) k]

lemma cnt_zero (a m k : ℕ) (hk : 1 ≤ k) (ha : a % 5 ≠ 0) : cntp a m (5 ^ k) = 0 := by
  rw [cntp, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ hj
  have : 5 ∣ a + 5 * (j + 1) := (dvd_pow_self 5 (by omega)).trans hj
  omega

lemma pow_mod_D (p k : ℕ) (hp : p.Prime) (hp0 : p ≠ 5) : (p ^ k) % 5 = 1 ∨ (p ^ k) % 5 = 2 ∨ (p ^ k) % 5 = 3 ∨ (p ^ k) % 5 = 4 := by
  have h : ¬ 5 ∣ p ^ k := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp (Nat.Prime.dvd_of_dvd_pow (by norm_num) h)
    exact hp0 this.symm
  omega

set_option maxRecDepth 20000 in
lemma base_case (n : ℕ) (hn : n % 2 = 0) : ∃ z : ℤ, ffact (15 * (n : ℝ)) * ffact ((n : ℝ) / 2) / (ffact (15 * (n : ℝ) / 2) * ffact (5 * (n : ℝ)) * ffact (3 * (n : ℝ))) = z := by
  rw [show (3 : ℝ) * n = ((3 * n : ℕ) : ℝ) by push_cast; ring, show (5 : ℝ) * n = ((5 * n : ℕ) : ℝ) by push_cast; ring, show (15 : ℝ) * n = ((15 * n : ℕ) : ℝ) by push_cast; ring]
  simp only [ffact_nat]
  rw [ffact_half_even n (by omega), ffact_half_even (15 * n) (by omega)]
  have hd := half_dvd 30 (by norm_num) [30, 1] [15, 10, 6] (by decide) (by decide) (by decide) n
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hd
  rw [show 1 * n / 2 = n / 2 by omega, show 6 * n / 2 = 3 * n by omega, show 10 * n / 2 = 5 * n by omega, show 30 * n / 2 = 15 * n by omega] at hd
  obtain ⟨z, hz⟩ := quotient_cast_integral hd (by positivity)
  refine ⟨z, ?_⟩
  rw [hz]
  push_cast
  field_simp

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
lemma core0 (t v : ℕ) (hv : v < 30) :
    ((15 * t + v / 2) + (10 * t + v / 3)) + (((30 * t + v + 5 - 1) / 5 - (5 * t + v / 6 + 5 - 1) / 5)) ≤ (30 * t + v) := by
  have key : ∀ w < 30, (w / 2 + w / 3) + (((w + 5 - 1) / 5 - (w / 6 + 5 - 1) / 5)) ≤ w ∧ (w / 6 + 5 - 1) / 5 ≤ (w + 5 - 1) / 5 := by decide +kernel
  have k := key v hv
  have s0_1 : (5 * t + v / 6 + 5 - 1) / 5 = 1 * t + (v / 6 + 5 - 1) / 5 := by omega
  have s0_6 : (30 * t + v + 5 - 1) / 5 = 6 * t + (v + 5 - 1) / 5 := by omega
  rw [s0_1, s0_6]
  generalize (v / 6 + 5 - 1) / 5 = y0 at k ⊢
  generalize (v + 5 - 1) / 5 = y1 at k ⊢
  generalize v / 2 = x2 at k ⊢
  generalize v / 3 = x3 at k ⊢
  generalize v / 6 = x6 at k ⊢
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
lemma core1 (t v : ℕ) (hv : v < 30) :
    ((15 * t + v / 2) + (10 * t + v / 3)) + (((30 * t + v + 5 - 2) / 5 - (5 * t + v / 6 + 5 - 2) / 5)) ≤ (30 * t + v) := by
  have key : ∀ w < 30, (w / 2 + w / 3) + (((w + 5 - 2) / 5 - (w / 6 + 5 - 2) / 5)) ≤ w ∧ (w / 6 + 5 - 2) / 5 ≤ (w + 5 - 2) / 5 := by decide +kernel
  have k := key v hv
  have s0_1 : (5 * t + v / 6 + 5 - 2) / 5 = 1 * t + (v / 6 + 5 - 2) / 5 := by omega
  have s0_6 : (30 * t + v + 5 - 2) / 5 = 6 * t + (v + 5 - 2) / 5 := by omega
  rw [s0_1, s0_6]
  generalize (v / 6 + 5 - 2) / 5 = y0 at k ⊢
  generalize (v + 5 - 2) / 5 = y1 at k ⊢
  generalize v / 2 = x2 at k ⊢
  generalize v / 3 = x3 at k ⊢
  generalize v / 6 = x6 at k ⊢
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
lemma core2 (t v : ℕ) (hv : v < 30) :
    ((15 * t + v / 2) + (10 * t + v / 3)) + (((30 * t + v + 5 - 3) / 5 - (5 * t + v / 6 + 5 - 3) / 5)) ≤ (30 * t + v) := by
  have key : ∀ w < 30, (w / 2 + w / 3) + (((w + 5 - 3) / 5 - (w / 6 + 5 - 3) / 5)) ≤ w ∧ (w / 6 + 5 - 3) / 5 ≤ (w + 5 - 3) / 5 := by decide +kernel
  have k := key v hv
  have s0_1 : (5 * t + v / 6 + 5 - 3) / 5 = 1 * t + (v / 6 + 5 - 3) / 5 := by omega
  have s0_6 : (30 * t + v + 5 - 3) / 5 = 6 * t + (v + 5 - 3) / 5 := by omega
  rw [s0_1, s0_6]
  generalize (v / 6 + 5 - 3) / 5 = y0 at k ⊢
  generalize (v + 5 - 3) / 5 = y1 at k ⊢
  generalize v / 2 = x2 at k ⊢
  generalize v / 3 = x3 at k ⊢
  generalize v / 6 = x6 at k ⊢
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
lemma core3 (t v : ℕ) (hv : v < 30) :
    ((15 * t + v / 2) + (10 * t + v / 3)) + (((30 * t + v + 5 - 4) / 5 - (5 * t + v / 6 + 5 - 4) / 5)) ≤ (30 * t + v) := by
  have key : ∀ w < 30, (w / 2 + w / 3) + (((w + 5 - 4) / 5 - (w / 6 + 5 - 4) / 5)) ≤ w ∧ (w / 6 + 5 - 4) / 5 ≤ (w + 5 - 4) / 5 := by decide +kernel
  have k := key v hv
  have s0_1 : (5 * t + v / 6 + 5 - 4) / 5 = 1 * t + (v / 6 + 5 - 4) / 5 := by omega
  have s0_6 : (30 * t + v + 5 - 4) / 5 = 6 * t + (v + 5 - 4) / 5 := by omega
  rw [s0_1, s0_6]
  generalize (v / 6 + 5 - 4) / 5 = y0 at k ⊢
  generalize (v + 5 - 4) / 5 = y1 at k ⊢
  generalize v / 2 = x2 at k ⊢
  generalize v / 3 = x3 at k ⊢
  generalize v / 6 = x6 at k ⊢
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
lemma local_aux (n q r : ℕ) (hq : 0 < q) (hr : 1 * n % 5 * inv5 q % 5 = r)
    (hcore : ∀ t v : ℕ, v < 30 → ((15 * t + v / 2) + (10 * t + v / 3)) +
      (((30 * t + v + 5 - r) / 5 - (5 * t + v / 6 + 5 - r) / 5)) ≤ (30 * t + v)) :
    (3 * n / q + 2 * n / q) + (((6 * n / q + 5 - 1 * n % 5 * inv5 q % 5) / 5 - (1 * n / q + 5 - 1 * n % 5 * inv5 q % 5) / 5)) ≤ 6 * n / q := by
  rw [hr]
  obtain ⟨t, s, hs, rfl⟩ : ∃ t s, s < 5 * q ∧ n = 5 * q * t + s :=
    ⟨n / (5 * q), n % (5 * q), Nat.mod_lt _ (by omega), (Nat.div_add_mod n (5 * q)).symm⟩
  have e1 : (5 * q * t + s) / q = 5 * t + 6 * s / q / 6 := by
    rw [show (5 * q * t + s) = 1 * s + q * (5 * t) by ring, Nat.add_mul_div_left _ _ hq,
      grid_floor 6 1 6 s q (by norm_num) (by norm_num)]
    ring
  have e2 : 2 * (5 * q * t + s) / q = 10 * t + 6 * s / q / 3 := by
    rw [show 2 * (5 * q * t + s) = 2 * s + q * (10 * t) by ring, Nat.add_mul_div_left _ _ hq,
      grid_floor 6 2 3 s q (by norm_num) (by norm_num)]
    ring
  have e3 : 3 * (5 * q * t + s) / q = 15 * t + 6 * s / q / 2 := by
    rw [show 3 * (5 * q * t + s) = 3 * s + q * (15 * t) by ring, Nat.add_mul_div_left _ _ hq,
      grid_floor 6 3 2 s q (by norm_num) (by norm_num)]
    ring
  have e6 : 6 * (5 * q * t + s) / q = 30 * t + 6 * s / q := by
    rw [show 6 * (5 * q * t + s) = 6 * s + q * (30 * t) by ring, Nat.add_mul_div_left _ _ hq]
    ring
  try simp only [Nat.one_mul] at *
  rw [e1, e2, e3, e6]
  have hv : 6 * s / q < 30 := (Nat.div_lt_iff_lt_mul hq).mpr (by nlinarith)
  generalize 6 * s / q = v at hv ⊢
  exact hcore t v hv

lemma local_ineq (n q : ℕ) (hq : 0 < q) (hqD : q % 5 = 1 ∨ q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4)
    (hnD : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4) :
    (3 * n / q + 2 * n / q) + (((6 * n / q + 5 - 1 * n % 5 * inv5 q % 5) / 5 - (1 * n / q + 5 - 1 * n % 5 * inv5 q % 5) / 5)) ≤ 6 * n / q := by
  rcases hqD with hq' | hq' | hq' | hq' <;> rcases hnD with hn | hn | hn | hn
  · -- q % 5 = 1, n % 5 = 1
    have hr1 : 1 * n % 5 * inv5 q % 5 = 1 := by rw [Nat.mul_mod 1 n, hn]; simp only [inv5, hq', Nat.reducePow, Nat.reduceMod, Nat.reduceMul]
    exact local_aux n q _ hq hr1 core0
  · -- q % 5 = 1, n % 5 = 2
    have hr1 : 1 * n % 5 * inv5 q % 5 = 2 := by rw [Nat.mul_mod 1 n, hn]; simp only [inv5, hq', Nat.reducePow, Nat.reduceMod, Nat.reduceMul]
    exact local_aux n q _ hq hr1 core1
  · -- q % 5 = 1, n % 5 = 3
    have hr1 : 1 * n % 5 * inv5 q % 5 = 3 := by rw [Nat.mul_mod 1 n, hn]; simp only [inv5, hq', Nat.reducePow, Nat.reduceMod, Nat.reduceMul]
    exact local_aux n q _ hq hr1 core2
  · -- q % 5 = 1, n % 5 = 4
    have hr1 : 1 * n % 5 * inv5 q % 5 = 4 := by rw [Nat.mul_mod 1 n, hn]; simp only [inv5, hq', Nat.reducePow, Nat.reduceMod, Nat.reduceMul]
    exact local_aux n q _ hq hr1 core3
  · -- q % 5 = 2, n % 5 = 1
    have hr1 : 1 * n % 5 * inv5 q % 5 = 3 := by rw [Nat.mul_mod 1 n, hn]; simp only [inv5, hq', Nat.reducePow, Nat.reduceMod, Nat.reduceMul]
    exact local_aux n q _ hq hr1 core2
  · -- q % 5 = 2, n % 5 = 2
    have hr1 : 1 * n % 5 * inv5 q % 5 = 1 := by rw [Nat.mul_mod 1 n, hn]; simp only [inv5, hq', Nat.reducePow, Nat.reduceMod, Nat.reduceMul]
    exact local_aux n q _ hq hr1 core0
  · -- q % 5 = 2, n % 5 = 3
    have hr1 : 1 * n % 5 * inv5 q % 5 = 4 := by rw [Nat.mul_mod 1 n, hn]; simp only [inv5, hq', Nat.reducePow, Nat.reduceMod, Nat.reduceMul]
    exact local_aux n q _ hq hr1 core3
  · -- q % 5 = 2, n % 5 = 4
    have hr1 : 1 * n % 5 * inv5 q % 5 = 2 := by rw [Nat.mul_mod 1 n, hn]; simp only [inv5, hq', Nat.reducePow, Nat.reduceMod, Nat.reduceMul]
    exact local_aux n q _ hq hr1 core1
  · -- q % 5 = 3, n % 5 = 1
    have hr1 : 1 * n % 5 * inv5 q % 5 = 2 := by rw [Nat.mul_mod 1 n, hn]; simp only [inv5, hq', Nat.reducePow, Nat.reduceMod, Nat.reduceMul]
    exact local_aux n q _ hq hr1 core1
  · -- q % 5 = 3, n % 5 = 2
    have hr1 : 1 * n % 5 * inv5 q % 5 = 4 := by rw [Nat.mul_mod 1 n, hn]; simp only [inv5, hq', Nat.reducePow, Nat.reduceMod, Nat.reduceMul]
    exact local_aux n q _ hq hr1 core3
  · -- q % 5 = 3, n % 5 = 3
    have hr1 : 1 * n % 5 * inv5 q % 5 = 1 := by rw [Nat.mul_mod 1 n, hn]; simp only [inv5, hq', Nat.reducePow, Nat.reduceMod, Nat.reduceMul]
    exact local_aux n q _ hq hr1 core0
  · -- q % 5 = 3, n % 5 = 4
    have hr1 : 1 * n % 5 * inv5 q % 5 = 3 := by rw [Nat.mul_mod 1 n, hn]; simp only [inv5, hq', Nat.reducePow, Nat.reduceMod, Nat.reduceMul]
    exact local_aux n q _ hq hr1 core2
  · -- q % 5 = 4, n % 5 = 1
    have hr1 : 1 * n % 5 * inv5 q % 5 = 4 := by rw [Nat.mul_mod 1 n, hn]; simp only [inv5, hq', Nat.reducePow, Nat.reduceMod, Nat.reduceMul]
    exact local_aux n q _ hq hr1 core3
  · -- q % 5 = 4, n % 5 = 2
    have hr1 : 1 * n % 5 * inv5 q % 5 = 3 := by rw [Nat.mul_mod 1 n, hn]; simp only [inv5, hq', Nat.reducePow, Nat.reduceMod, Nat.reduceMul]
    exact local_aux n q _ hq hr1 core2
  · -- q % 5 = 4, n % 5 = 3
    have hr1 : 1 * n % 5 * inv5 q % 5 = 2 := by rw [Nat.mul_mod 1 n, hn]; simp only [inv5, hq', Nat.reducePow, Nat.reduceMod, Nat.reduceMul]
    exact local_aux n q _ hq hr1 core1
  · -- q % 5 = 4, n % 5 = 4
    have hr1 : 1 * n % 5 * inv5 q % 5 = 1 := by rw [Nat.mul_mod 1 n, hn]; simp only [inv5, hq', Nat.reducePow, Nat.reduceMod, Nat.reduceMul]
    exact local_aux n q _ hq hr1 core0

lemma frac_case : ∀ n : ℕ, ∃ z : ℤ, ffact (6 * (n : ℝ)) * ffact ((n : ℝ) / 5) / (ffact (3 * (n : ℝ)) * ffact (2 * (n : ℝ)) * ffact (6 * (n : ℝ) / 5)) = z := by
  intro n
  by_cases h3 : n % 5 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, n = 5 * m := ⟨n / 5, by omega⟩
    obtain ⟨z, hz⟩ := base_case (2 * m) (by omega)
    refine ⟨z, ?_⟩
    rw [← hz]
    push_cast
    ring_nf
  have hnD : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rw [show (2 : ℝ) * n = ((2 * n : ℕ) : ℝ) by push_cast; ring, show (3 : ℝ) * n = ((3 * n : ℕ) : ℝ) by push_cast; ring, show (6 : ℝ) * n = ((6 * n : ℕ) : ℝ) by push_cast; ring]
  simp only [ffact_nat]
  rw [show (n : ℝ) / 5 = ((1 * n : ℕ) : ℝ) / 5 by push_cast; ring]
  rw [show ((6 * n : ℕ) : ℝ) = ((1 * n + 5 * (1 * n) : ℕ) : ℝ) by push_cast; ring, ffact_prog]
  have hd := mixed_dvd [6 * n] [3 * n, 2 * n] [] [(1 * n, 1 * n)] (by
    intro p k hp hk
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    by_cases hp0 : p = 5
    · subst hp0
      rw [cnt_zero (1 * n) (1 * n) k hk (by omega)]
      have hl := grid_landau 6 (by norm_num) [6] [3, 2] (by decide) (by decide) (by decide) n (5 ^ k) (by positivity)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.one_mul] at hl
      omega
    · have hq := pow_mod_D p k hp hp0
      rw [cnt_closed 1 1 6 n (p ^ k) (pow_pos hp.pos k) hq (by ring)]
      exact local_ineq n (p ^ k) (pow_pos hp.pos k) hq hnD)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hd
  obtain ⟨z, hz⟩ := quotient_cast_integral hd (by simp [Nat.factorial_ne_zero, prog_ne_zero])
  have hf0 : ffact (((1 * n : ℕ) : ℝ) / 5) ≠ 0 := (ffact_pos _ (by positivity)).ne'
  generalize ffact (((1 * n : ℕ) : ℝ) / 5) = F0 at hf0 ⊢
  refine ⟨5 ^ (1 * n) * z, ?_⟩
  push_cast
  rw [hz]
  push_cast
  field_simp
  all_goals ring

end A276102P

theorem OMA.solution : type_of% @OMA.S_oeis_a276102.main := A276102P.frac_case
