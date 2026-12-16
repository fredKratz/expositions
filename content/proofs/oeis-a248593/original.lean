import OMAStatements.S_oeis_a248593

namespace OMA.A248593Proof
open Nat

def W (n bound : ℕ) : Prop := ∃ m : ℕ, 0 < m ∧ 60 ∣ m ∧ m+n ∣ fib m ∧ m+n ≤ bound

lemma modWitness {b d n : ℕ} (hc : 60 ∣ b) (hd : d ∣ fib b) (hm : n ≡ d [MOD b]) (hlt : n < d) : W n d := by
  have hb : b ∣ d-n := hm.dvd'
  have he : (d-n)+n = d := Nat.sub_add_cancel hlt.le
  refine ⟨d-n, by omega, hc.trans hb, ?_, he.le⟩
  rw [he]
  exact hd.trans (fib_dvd _ _ hb)

lemma W.mono {n a b : ℕ} (h : W n a) (hab : a ≤ b) : W n b := by
  obtain ⟨m, hm, ha, hd, hb⟩ := h
  exact ⟨m,hm,ha,hd,hb.trans hab⟩

def ds (cap : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | p :: ps => let l := ds cap ps; l ++ (l.filterMap fun d => if d*p ≤ cap then some (d*p) else none)

lemma ds_dvd (cap : ℕ) (ps : List ℕ) {d : ℕ} (h : d ∈ ds cap ps) : d ∣ ps.prod := by
  induction ps generalizing d with
  | nil => simpa [ds] using h
  | cons p ps ih =>
    simp only [ds, List.mem_append, List.mem_filterMap, List.prod_cons] at h ⊢
    rcases h with h | ⟨a,ha,he⟩
    · exact (ih h).trans (dvd_mul_left _ _)
    · split at he
      · cases he; simpa [mul_comm] using Nat.mul_dvd_mul (ih ha) (dvd_refl p)
      · contradiction

lemma ds_le (cap : ℕ) (hc : 1 ≤ cap) (ps : List ℕ) {d : ℕ} (h : d ∈ ds cap ps) : d ≤ cap := by
  induction ps generalizing d with
  | nil => have hd : d = 1 := by simpa [ds] using h
           simpa [hd] using hc
  | cons p ps ih =>
    simp only [ds, List.mem_append, List.mem_filterMap] at h
    rcases h with h | ⟨a,ha,he⟩
    · exact ih h
    · split at he
      · rename_i hh; cases he; exact hh
      · contradiction

def fs60 : List ℕ := [11,31,41,61,2521]
def fs120 : List ℕ := [7,11,23,31,41,61,241,2161,2521,20641]
def fs180 : List ℕ := [11,17,19,31,41,61,107,181,541,2521,109441,10783342081]
def fs240 : List ℕ := fs120 ++ [47,1103,1601,3041,23735900452321]
def fs480 : List ℕ := fs240 ++ [2207,769,3167]
def seedFs : List ℕ := fs120 ++ [47,1103,2207,769,3167]
def certs : List (ℕ × List ℕ) := [(60,fs60), (120,fs120), (180,fs180), (240,fs240), (480,fs480)]
def extraCert : List (ℕ × List ℕ) := [(480,seedFs)]

lemma certGood (v : ℕ × List ℕ) (h : v ∈ certs ++ extraCert) : 60 ∣ v.1 ∧ v.1 ∣ 1440 ∧ v.2.prod ∣ fib v.1 := by
  have hh : (certs ++ extraCert).all (fun v => v.1 % 60 == 0 && 1440 % v.1 == 0 && fastFib v.1 % v.2.prod == 0) = true := by decide +kernel
  have h' := List.all_eq_true.mp hh v h
  simpa [Bool.and_eq_true, beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero, Nat.fastFib_eq, and_assoc] using h'

def masks (lo hi : ℕ) (ps : List (ℕ × List ℕ)) : List (ℕ × List ℕ) := ps.map (fun (b,ps) => (b,((ds (lo*lo) ps).filter (hi < ·)).map (· % b)))
def cov (lo hi : ℕ) (ps : List (ℕ × List ℕ)) : Bool :=
  let c := masks lo hi ps
  (List.range 1440).all fun r => Nat.gcd r 30 != 1 || c.any (fun (b,vs) => vs.contains (r % b))

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
lemma c1 : cov 3000 100000 certs = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
lemma c2 : cov 100000 10000000 extraCert = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
lemma c3 : cov 10000000 10000000000000 extraCert = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
lemma c4 : cov 10000000000000 100000000000000000000 extraCert = true := by decide +kernel

set_option maxRecDepth 4000 in
lemma window {lo hi n : ℕ} {cs : List (ℕ × List ℕ)} (h : cov lo hi cs = true) (hcs : cs ⊆ certs ++ extraCert)
    (hc : 1 ≤ lo) (hl : lo ≤ n) (hu : n ≤ hi) (hn : n.Coprime 30) : W n (n*n) := by
  let r := n % 1440
  have he : r ≡ n [MOD 1440] := Nat.mod_modEq _ _
  have hr : r.gcd 30 = 1 := by rw [(he.of_dvd (by decide : 30 ∣ 1440)).gcd_eq]; exact hn
  have hh := List.all_eq_true.mp h r (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simp only [hr, bne_self_eq_false, Bool.false_or, List.any_eq_true, masks, List.mem_map] at hh
  obtain ⟨_, ⟨⟨b,ps⟩, hv, rfl⟩, hvh⟩ := hh
  have hgood : 60 ∣ b ∧ b ∣ 1440 ∧ ps.prod ∣ fib b := certGood (b,ps) (hcs hv)
  change ((List.map (· % b) ((ds (lo*lo) ps).filter (hi < ·))).contains (r%b)) = true at hvh
  rw [List.contains_eq_mem, decide_eq_true_eq, List.mem_map] at hvh
  obtain ⟨d, hd, hde⟩ := hvh
  have hdm : n ≡ d [MOD b] := ((show d ≡ r [MOD b] from hde).trans (he.of_dvd hgood.2.1)).symm
  have hd' := List.mem_filter.mp hd
  have hdn : n < d := lt_of_le_of_lt hu (of_decide_eq_true hd'.2)
  have hdb : d ≤ lo*lo := ds_le _ (Nat.mul_le_mul hc hc) _ hd'.1
  have hdd : d ∣ fib b := (ds_dvd _ _ hd'.1).trans hgood.2.2
  exact (modWitness hgood.1 hdd hdm hdn).mono (hdb.trans (Nat.mul_le_mul hl hl))

def chk (n step : ℕ) : ℕ → ℕ → Bool
 | 0, _ => false
 | k+1, m => Nat.fastFib m % (m+n) == 0 || chk n step k (m+step)

lemma chk_sound (n s : ℕ) (k a : ℕ) (h : chk n s k a = true) : ∃ j < k, (a+s*j+n) ∣ fib (a+s*j) := by
  induction k generalizing a with
  | zero => simp [chk] at h
  | succ k ih =>
    simp only [chk, Bool.or_eq_true, beq_iff_eq, fastFib_eq, ← Nat.dvd_iff_mod_eq_zero] at h
    rcases h with h | h
    · exact ⟨0, by omega, by simpa using h⟩
    · obtain ⟨j,hj,h⟩ := ih (a+s) h
      exact ⟨j+1, by omega, by convert h using 2 <;> ring⟩

def bound (n : ℕ) : ℕ := if n == 1 || n == 2 || n == 3 || n == 9 then 144 else min (n*(n-1)) (100*n)

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
lemma f0 : (List.range' 1 300).all (fun n => chk n 1 (bound n) 1) = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
lemma f1 : (List.range' 301 700).all (fun n => chk n 1 (bound n) 1) = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
lemma f2 : (List.range' 1001 1000).all (fun n => chk n 1 (bound n) 1) = true := by decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
lemma f3 : (List.range' 2001 999).all (fun n => chk n 1 (bound n) 1) = true := by decide +kernel

lemma finiteSmall (n : ℕ) (hn : 0 < n) (hs : n < 3000) : ∃ m, 0 < m ∧ m+n ∣ fib m ∧ m ≤ bound n := by
  have h : chk n 1 (bound n) 1 = true := by
    by_cases h0 : n < 301
    · exact List.all_eq_true.mp f0 n (List.mem_range'_1.mpr (by omega))
    by_cases h1 : n < 1001
    · exact List.all_eq_true.mp f1 n (List.mem_range'_1.mpr (by omega))
    by_cases h2 : n < 2001
    · exact List.all_eq_true.mp f2 n (List.mem_range'_1.mpr (by omega))
    · exact List.all_eq_true.mp f3 n (List.mem_range'_1.mpr (by omega))
  obtain ⟨j,hj,hd⟩ := chk_sound n 1 _ 1 h
  exact ⟨1+1*j,by omega,hd,by omega⟩

def smallCand : List (ℕ × List ℕ) := certs.map fun (b,ps) => (b,ds 9000000 ps)
def sml : Bool :=
  let c := smallCand
  (List.range 3000).all fun u => Nat.gcd u 30 != 1 ||
    c.any (fun (b,vs) => vs.any fun v => u < v && v ≤ 3000*u && v % b == u % b) ||
    chk u 60 (min 1000 ((u*2999)/60)) 60

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
lemma sml_table : sml = true := by decide +kernel

lemma small_core (u : ℕ) (hu : u < 3000) (hc : u.Coprime 30) : W u (3000*u) := by
  have h := List.all_eq_true.mp sml_table u (List.mem_range.mpr hu)
  have hcg : u.gcd 30 = 1 := hc
  simp only [hcg, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, smallCand, List.any_eq_true, List.mem_map] at h
  rcases h with (⟨_, ⟨⟨b,ps⟩,hv,rfl⟩,d,hd,hdd⟩ : _) | h
  · have hgood : 60 ∣ b ∧ b ∣ 1440 ∧ ps.prod ∣ fib b := certGood (b,ps) (List.mem_append_left _ hv)
    change (decide (u<d) && decide (d≤3000*u) && (d%b == u%b)) = true at hdd
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdd
    obtain ⟨⟨hud,hbd⟩,hmod⟩ := hdd
    have hdf : d ∣ fib b := (ds_dvd _ _ hd).trans hgood.2.2
    exact (modWitness hgood.1 hdf (show u ≡ d [MOD b] from hmod.symm) hud).mono hbd
  · obtain ⟨j,hj,hdiv⟩ := chk_sound u 60 _ 60 h
    have hju : j < u*2999/60 := lt_of_lt_of_le hj (min_le_right ..)
    refine ⟨60+60*j, by omega, ⟨j+1, by ring⟩, hdiv, ?_⟩
    omega

lemma fib_p_mul {p n : ℕ} (hd : p ∣ fib n) : p * fib n ∣ fib (p*n) := by
  by_cases hn : n = 0
  · simp [hn]
  have hrec (k : ℕ) : fib (k+n) = fib k * (fib (n+1) - fib n) + fib (k+1) * fib n := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [show k + (j+1) = k+j+1 by omega, fib_add, fib_add_two, add_tsub_cancel_right]
  let a := fib n
  let b := fib (n+1) - fib n
  have hab : p*a ∣ a*a := Nat.mul_dvd_mul hd (dvd_refl _)
  have h₂ (k : ℕ) : fib (k*n+1) ≡ b^k [MOD a] := by
    induction k with
    | zero => simp only [zero_mul, zero_add, fib_one, pow_zero]; exact Nat.ModEq.refl _
    | succ k ih =>
      rw [show (k+1)*n+1 = (k*n+1)+n by ring, hrec, pow_succ]
      simpa [a,b] using (ih.mul_right b).add (dvd_mul_left a (fib (k*n+1+1))).modEq_zero_nat
  have h (k : ℕ) : fib ((k+1)*n) ≡ (k+1)*a*b^k [MOD p*a] := by
    induction k with
    | zero => simp only [zero_add, one_mul, pow_zero, mul_one]; exact Nat.ModEq.refl _
    | succ k ih =>
      have hh := ((h₂ (k+1)).mul_right' a).of_dvd hab
      rw [show (k+1+1)*n = (k+1)*n+n by ring, hrec]
      convert (ih.mul_right b).add hh using 1 <;> simp [a,b,pow_succ] <;> ring
  cases p with
  | zero => simp
  | succ p => exact Nat.modEq_zero_iff_dvd.mp ((h p).trans (dvd_mul_right _ _).modEq_zero_nat)

lemma lift_smooth (m n : ℕ) (hm : 60 ∣ m) (hd : m+n ∣ fib m) {p : ℕ} (hp : p = 2 ∨ p = 3 ∨ p = 5) : p*m+p*n ∣ fib (p*m) := by
  have ha : p ∣ fib 60 := by
    rcases hp with rfl | rfl | rfl <;> rw [← Nat.fastFib_eq] <;> decide +kernel
  rw [← Nat.mul_add]
  exact (Nat.mul_dvd_mul (dvd_refl p) hd).trans (fib_p_mul (ha.trans (fib_dvd _ _ hm)))

lemma binary_lift {d n q e : ℕ} (he : 1 ≤ e) (hd : n ≡ d [MOD 2^e]) (ho : n % 2 = 1)
    (hq : ∃ a : ℤ, (q : ℤ)-1 = 2^e*(2*a+1)) : n ≡ d [MOD 2^(e+1)] ∨ n ≡ d*q [MOD 2^(e+1)] := by
  obtain ⟨b,hb⟩ := hd.dvd
  obtain ⟨a,ha⟩ := hq
  have hd2 : 2 ∣ 2^e := dvd_pow_self _ (by omega)
  have hdo : d % 2 = 1 := (show n % 2 = d % 2 from hd.of_dvd hd2).symm.trans ho
  have hod : (d : ℤ) % 2 = 1 := by exact_mod_cast hdo
  have hb' : (d : ℤ) - n = 2^e*b := by exact_mod_cast hb
  by_cases h : b % 2 = 0
  · left
    apply Nat.modEq_of_dvd
    push_cast
    rw [hb',pow_succ]
    exact ⟨b/2, by rw [mul_assoc]; congr 1; omega⟩
  · right
    apply Nat.modEq_of_dvd
    push_cast
    rw [pow_succ]
    let c := b+(d:ℤ)*(2*a+1)
    have hc0 : c % 2 = 0 := by
      dsimp [c]
      rw [Int.add_emod, Int.mul_emod, hod, show (2*a+1)%2=1 by omega]
      omega
    have hc : c = 2*(c/2) := by omega
    refine ⟨c/2, ?_⟩
    calc
      (d : ℤ)*q-n = ((d : ℤ)-n) + (d:ℤ)*((q:ℤ)-1) := by ring
      _ = 2^e*c := by rw [ha,hb']; dsimp [c]; ring
      _ = 2^e*2*(c/2) := by rw [mul_assoc]; exact congrArg (fun y : ℤ => 2^e*y) hc

lemma merge_mod {n d e : ℕ} (h : n ≡ d [MOD 15]) (h' : n ≡ d [MOD 2^e]) : n ≡ d [MOD 15*2^e] := by
  apply Nat.modEq_of_dvd
  exact_mod_cast (show (15:ℤ)*2^e ∣ (d:ℤ)-n from by
    have h15 : (15:ℤ) ∣ (d:ℤ)-n := h.dvd
    have h2 : (2:ℤ)^e ∣ (d:ℤ)-n := by exact_mod_cast h'.dvd
    exact Int.modEq_iff_dvd.mp ((Int.modEq_and_modEq_iff_modEq_mul (by simpa using (show (15:ℕ).Coprime 2 by decide).pow_right e)).mp ⟨Int.modEq_of_dvd h15, Int.modEq_of_dvd h2⟩ : (n:ℤ) ≡ d [ZMOD 15*2^e]))

def ell (n : ℕ) : ℤ := 2 * (fib (n+1) : ℤ) - fib n
lemma ell_nonneg (n : ℕ) : 0 ≤ ell n := by
  have h : (fib n : ℤ) ≤ fib (n+1) := by exact_mod_cast fib_le_fib_succ
  unfold ell
  omega
lemma cass (n : ℕ) : (fib (n+1) : ℤ)^2 - fib n * (fib (n+1) : ℤ) - (fib n : ℤ)^2 = (-1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    simp only [show n + 1 + 1 = n + 2 by omega, fib_add_two, Nat.cast_add]
    linear_combination -ih
lemma ell_double (n : ℕ) : ell (2*n) = ell n ^ 2 - 2*(-1)^n := by
  have h : fib n ≤ 2 * fib (n+1) := by have := @fib_le_fib_succ n; omega
  unfold ell
  rw [fib_two_mul, fib_two_mul_add_one]
  push_cast [Nat.cast_sub h]
  linear_combination -2 * cass n
lemma fib_double_cast (n : ℕ) : (fib (2*n) : ℤ) = fib n * ell n := by
  have h : fib n ≤ 2 * fib (n+1) := by have := @fib_le_fib_succ n; omega
  unfold ell
  rw [fib_two_mul]
  push_cast [Nat.cast_sub h]
  ring

def bidx (b i : ℕ) : ℕ := b * 2^(i+3)
def xx (i : ℕ) : ℤ := ell (bidx 1 i)
def yy (i : ℕ) : ℤ := ell (bidx 3 i)
def zz (i : ℕ) : ℤ := ell (bidx 15 i)
def Q (x : ℤ) : ℤ := x^4 - 5*x^2 + 5
def QQ (i : ℕ) : ℕ := (Q (xx i)).toNat
def RR (i : ℕ) : ℕ := (yy i / 2).toNat

lemma bidx_dbl (b i : ℕ) : bidx b (i+1) = 2 * bidx b i := by
  unfold bidx
  rw [show i+1+3=i+3+1 by omega, pow_succ]
  ring
lemma ell_bidx_succ (b i : ℕ) : ell (bidx b (i+1)) = ell (bidx b i)^2 - 2 := by
  rw [bidx_dbl, ell_double]
  have h : Even (bidx b i) := by
    unfold bidx
    rw [pow_add]
    exact ⟨b * 2^i * 4, by ring⟩
  rw [h.neg_one_pow]; ring
lemma xx_succ (i : ℕ) : xx (i+1) = xx i ^ 2 - 2 := ell_bidx_succ 1 i
lemma yy_succ (i : ℕ) : yy (i+1) = yy i ^ 2 - 2 := ell_bidx_succ 3 i
lemma zz_succ (i : ℕ) : zz (i+1) = zz i ^ 2 - 2 := ell_bidx_succ 15 i
lemma xx_ge (i : ℕ) : 47 ≤ xx i := by
  induction i with
  | zero => decide +kernel
  | succ i ih => rw [xx_succ]; nlinarith
lemma yy_eq (i : ℕ) : yy i = xx i^3 - 3*xx i := by
  induction i with
  | zero => decide +kernel
  | succ i ih => rw [yy_succ, xx_succ, ih]; ring
lemma zz_eq (i : ℕ) : zz i = yy i * Q (yy i) := by
  induction i with
  | zero => decide +kernel
  | succ i ih => rw [zz_succ, yy_succ, ih]; unfold Q; ring
lemma q_pos (i : ℕ) : 0 < Q (xx i) := by
  have h := xx_ge i
  have h' : 0 ≤ xx i ^ 2 * (xx i ^ 2 - 5) := mul_nonneg (sq_nonneg _) (by nlinarith)
  unfold Q
  nlinarith
lemma q_cast (i : ℕ) : (QQ i : ℤ) = Q (xx i) := Int.toNat_of_nonneg (q_pos i).le
lemma y_even (i : ℕ) : 2 ∣ yy i := by
  induction i with
  | zero => decide +kernel
  | succ i ih => rw [yy_succ]; exact dvd_sub (dvd_pow ih (by decide)) (dvd_refl 2)
lemma r_cast (i : ℕ) : (RR i : ℤ) = yy i / 2 := by
  exact Int.toNat_of_nonneg (Int.ediv_nonneg (ell_nonneg _) (by decide))
lemma two_r (i : ℕ) : 2 * (RR i : ℤ) = yy i := by
  rw [r_cast, Int.mul_comm, Int.ediv_mul_cancel (y_even i)]
lemma r_succ (i : ℕ) : RR (i+1) + 1 = 2 * RR i ^ 2 := by
  zify
  have h := two_r (i+1)
  rw [yy_succ, ← two_r i] at h
  nlinarith
lemma fib_bidx_step (i : ℕ) : (fib (bidx 15 (i+1)) : ℤ) = fib (bidx 15 i) * zz i := by
  rw [bidx_dbl, fib_double_cast]; rfl
lemma rq_dvd (i : ℕ) : ((RR i * QQ i : ℕ) : ℤ) ∣ zz i := by
  refine ⟨2 * (xx i^8 - 7*xx i^6 + 14*xx i^4 - 8*xx i^2 + 1), ?_⟩
  rw [Nat.cast_mul, q_cast, zz_eq]
  have h : Q (yy i) = Q (xx i) * (xx i^8 - 7*xx i^6 + 14*xx i^4 - 8*xx i^2 + 1) := by
    rw [yy_eq]; unfold Q; ring
  rw [h, ← two_r i]
  ring
lemma fib_dbl_dvd (i d c : ℕ) (hd : d ∣ fib (bidx 15 i)) (hc : (c : ℤ) ∣ zz i) : d*c ∣ fib (bidx 15 (i+1)) := by
  apply Int.natCast_dvd_natCast.mp
  rw [Nat.cast_mul, fib_bidx_step]
  exact mul_dvd_mul (Int.natCast_dvd_natCast.mpr hd) hc
lemma qq_dvd (i : ℕ) : (QQ i : ℤ) ∣ zz i := by
  have h := rq_dvd i
  push_cast at h
  exact (dvd_mul_left _ _).trans h
lemma rr_dvd (i : ℕ) : (RR i : ℤ) ∣ zz i := by
  have h := rq_dvd i
  push_cast at h
  exact (dvd_mul_right _ _).trans h
lemma fib_bidx_mono (i : ℕ) : fib (bidx 15 i) ∣ fib (bidx 15 (i+1)) :=
  fib_dvd _ _ (by rw [bidx_dbl]; exact dvd_mul_left _ _)

lemma xx_odd_pow (i : ℕ) : ∃ a : ℤ, xx i + 1 = 2^(i+4) * (2*a+1) := by
  induction i with
  | zero => exact ⟨1, by decide +kernel⟩
  | succ i ih =>
    obtain ⟨a,ha⟩ := ih
    let c : ℤ := 2^(i+2)*(2*a+1)
    have hp : (2:ℤ)^(i+4) = 4 * (2:ℤ)^(i+2) := by rw [show i+4=i+2+2 by omega, pow_add]; ring
    have hx : xx i = 4*c-1 := by dsimp [c]; rw [hp] at ha; linarith
    refine ⟨c*(2*a+1)-a-1, ?_⟩
    rw [xx_succ, hx, show (2:ℤ)^(i+1+4) = 2*(2:ℤ)^(i+4) by rw [show i+1+4=i+4+1 by omega, pow_succ]; ring, hp]
    dsimp [c]
    ring
lemma xx_mod15 (i : ℕ) : xx i ≡ 2 [ZMOD 15] := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    rw [xx_succ]
    simpa using (ih.pow 2).sub (Int.ModEq.refl (n := 15) 2)
lemma q_mod15 (i : ℕ) : QQ i ≡ 1 [MOD 15] := by
  apply Int.natCast_modEq_iff.mp
  rw [q_cast]
  have h := xx_mod15 i
  have h2 := (h.pow 4).sub ((Int.ModEq.refl (n := 15) 5).mul (h.pow 2))
  simpa [Q] using h2.add (Int.ModEq.refl 5)
lemma r_fac (i : ℕ) : 2*((RR i : ℤ)-1) = (xx i-2)*(xx i+1)^2 := by
  have h := two_r i
  rw [yy_eq] at h
  linear_combination h
lemma r_mod15 (i : ℕ) : RR i ≡ 1 [MOD 15] := by
  apply Int.natCast_modEq_iff.mp
  have hd : (15:ℤ) ∣ (xx i - 2) := (xx_mod15 i).symm.dvd
  have hh : (15:ℤ) ∣ 2*((RR i : ℤ)-1) := r_fac i ▸ dvd_mul_of_dvd_left hd _
  obtain ⟨a,ha⟩ := hh
  apply Int.modEq_of_dvd
  change (15:ℤ) ∣ (1 - (RR i : ℤ))
  exact ⟨-a/2, by omega⟩
lemma r_modpow (i j : ℕ) (hij : i+5 ≤ 2*(j+4)-1) : RR j ≡ 1 [MOD 2^(i+5)] := by
  apply Int.natCast_modEq_iff.mp
  obtain ⟨a,ha⟩ := xx_odd_pow j
  apply Int.modEq_of_dvd
  push_cast
  have hf := r_fac j
  have ht : (2:ℤ)^(2*(j+4)) = 2^(i+5+1) * 2^(2*(j+4)-(i+5+1)) := by rw [← pow_add]; congr 1 <;> omega
  refine ⟨-(xx j-2)*(2*a+1)^2*2^(2*(j+4)-(i+5+1)), ?_⟩
  have hsq : (xx j+1)^2 = 2^(2*(j+4))*(2*a+1)^2 := by rw [ha, mul_pow, mul_comm 2 (j+4), pow_mul]
  rw [hsq, ht, pow_succ] at hf
  apply mul_left_cancel₀ (a := (2:ℤ)) (by decide)
  linear_combination -hf
lemma q_odd_pow (i : ℕ) : ∃ a : ℤ, (QQ i : ℤ) - 1 = 2^(i+5) * (2*a+1) := by
  obtain ⟨a,ha⟩ := xx_odd_pow i
  have hp : (2:ℤ)^(i+4) = 2*2*(2:ℤ)^(i+2) := by rw [show i+4=i+2+2 by omega, pow_add]; ring
  let c : ℤ := 2^(i+2)*(2*a+1)
  have hx : xx i = 4*c-1 := by dsimp [c]; rw [hp] at ha; linarith
  refine ⟨(a*(2*c-1)+(c-1))*(16*c^2-8*c-3) + (8*c^2-4*c-2), ?_⟩
  rw [q_cast, show i+5=i+4+1 by omega, pow_succ]
  have hfac : Q (xx i)-1 = (xx i+1)*(xx i-1)*(xx i^2-4) := by unfold Q; ring
  rw [hfac, ha, show xx i-1 = 2*(2*c-1) by linarith, show xx i^2-4 = 16*c^2-8*c-3 by rw [hx]; ring]
  ring

def qprod : ℕ → ℕ | 0 => 1 | i+1 => qprod i * QQ i
lemma qprod_le (i : ℕ) : (qprod i : ℤ) ≤ (xx i-1)^4 := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    have hx := xx_ge i
    have h0 : 0 ≤ xx i-1 := by omega
    have h1 : (QQ i : ℤ) ≤ xx i^4 := by rw [q_cast]; unfold Q; nlinarith
    calc
      (qprod (i+1) : ℤ) = qprod i * (QQ i : ℤ) := by simp [qprod]
      _ ≤ (xx i-1)^4 * xx i^4 := mul_le_mul ih h1 (by positivity) (by positivity)
      _ = ((xx i-1)*xx i)^4 := by ring
      _ ≤ (xx (i+1)-1)^4 := pow_le_pow_left₀ (mul_nonneg h0 (by omega)) (by rw [xx_succ]; nlinarith) 4
lemma qprod_large_le (i : ℕ) (hi : 2 ≤ i) : 1000000000 * qprod i ≤ RR i ^ 2 := by
  have hx := xx_ge i
  have hm : Monotone xx := (strictMono_nat_of_lt_succ (fun i => by rw [xx_succ]; have := xx_ge i; nlinarith)).monotone
  have hxx : 4870847 ≤ xx i := (show (4870847 : ℤ) ≤ xx 2 by decide +kernel).trans (hm hi)
  have hbase : (16000000000 : ℤ) ≤ xx i ^ 2 := by nlinarith
  have hq : (qprod i : ℤ) ≤ xx i^4 := (qprod_le i).trans (pow_le_pow_left₀ (by omega) (by omega) 4)
  have hy := two_r i
  rw [yy_eq] at hy
  have hyy : xx i ^ 3 ≤ 4 * (RR i : ℤ) := by
    have ht : 0 ≤ xx i * (xx i ^ 2 - 6) := mul_nonneg (by omega) (by nlinarith)
    nlinarith
  zify
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < 16 by decide)
  calc
    16 * (1000000000 * (qprod i : ℤ)) ≤ 16000000000 * xx i^4 := by linarith
    _ ≤ xx i^2 * xx i^4 := mul_le_mul_of_nonneg_right hbase (by positivity)
    _ = (xx i^3)^2 := by ring
    _ ≤ (4 * (RR i : ℤ))^2 := pow_le_pow_left₀ (by positivity) hyy 2
    _ = 16 * (RR i : ℤ)^2 := by ring
lemma rr_mono : StrictMono RR := by
  have hr (i : ℕ) : 2 ≤ RR i := by
    induction i with
    | zero => decide +kernel
    | succ i ih => have hs := r_succ i; nlinarith
  apply strictMono_nat_of_lt_succ
  intro i
  have := hr i
  have := r_succ i
  nlinarith
lemma rr_select (n : ℕ) (hn : RR 2 ≤ n) : ∃ i, 2 ≤ i ∧ RR i ≤ n ∧ n < RR (i+1) := by
  have hle (j : ℕ) : j ≤ RR j := by
    induction j with
    | zero => omega
    | succ j ih => have h := rr_mono (show j < j+1 by omega); omega
  have h : ∃ j, n < RR (j+3) := ⟨n, by have := hle (n+3); omega⟩
  have hf := Nat.find_spec h
  cases he : Nat.find h with
  | zero => exact ⟨2, by decide, hn, by simpa [he] using hf⟩
  | succ j =>
    have hj : j < Nat.find h := by omega
    have hprev := Nat.find_min h hj
    exact ⟨j+3, by omega, le_of_not_gt hprev, by simpa [he, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hf⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
lemma bTable : ((List.range 480).all fun r => Nat.gcd r 30 != 1 || (ds 1000000000 seedFs).any (fun d => 2 ≤ d && d % 480 == r)) = true := by decide +kernel

lemma odd_of_coprime {n : ℕ} (hn : n.Coprime 30) : n % 2 = 1 := by
  have h := hn.coprime_dvd_right (by decide : 2 ∣ 30)
  have hh : n.gcd 2 = 1 := h
  have he := (Nat.mod_modEq n 2).gcd_eq
  by_contra hc
  have h0 : n%2=0 := by omega
  rw [h0, hh] at he
  simp at he

lemma seed_select (n : ℕ) (hn : n.Coprime 30) (i : ℕ) : ∃ d : ℕ, 2 ≤ d ∧ d ≤ 1000000000 * qprod i ∧
    d ∣ seedFs.prod * qprod i ∧ n ≡ d [MOD 15] ∧ n ≡ d [MOD 2^(i+5)] := by
  induction i with
  | zero =>
    let r := n % 480
    have he : r ≡ n [MOD 480] := Nat.mod_modEq _ _
    have hr : r.gcd 30 = 1 := by rw [(he.of_dvd (by decide : 30 ∣ 480)).gcd_eq]; exact hn
    have h := List.all_eq_true.mp bTable r (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    simp only [hr, bne_self_eq_false, Bool.false_or, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨d,hd,hd2,heq⟩ := h
    have hnd : n ≡ d [MOD 480] := heq.symm
    exact ⟨d,hd2,by simpa [qprod] using ds_le _ (by decide) _ hd, by simpa [qprod] using ds_dvd _ _ hd,
      hnd.of_dvd (by decide), hnd.of_dvd (by decide)⟩
  | succ i ih =>
    obtain ⟨d,hd,hu,hdiv,h15,hp⟩ := ih
    have hQ : 0 < QQ i := by exact_mod_cast (show (0:ℤ) < (QQ i : ℤ) by rw [q_cast]; exact q_pos i)
    have ht : 1000000000 * qprod (i+1) = (1000000000 * qprod i)*QQ i := by rw [qprod,mul_assoc]
    have hs : seedFs.prod * qprod (i+1) = (seedFs.prod * qprod i)*QQ i := by rw [qprod,mul_assoc]
    have hm := binary_lift (show 1 ≤ i+5 by omega) hp (odd_of_coprime hn) (q_odd_pow i)
    rcases hm with hm | hm
    · exact ⟨d,hd,ht ▸ hu.trans (Nat.le_mul_of_pos_right _ hQ), hs ▸ hdiv.trans (dvd_mul_right _ _), h15, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hm⟩
    · refine ⟨d*QQ i,hd.trans (Nat.le_mul_of_pos_right _ hQ), ht ▸ Nat.mul_le_mul_right _ hu,
        hs ▸ Nat.mul_dvd_mul hdiv (dvd_refl _), ?_, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hm⟩
      simpa using h15.mul (q_mod15 i).symm

lemma seed_budget (i : ℕ) (hi : 2 ≤ i) : seedFs.prod * qprod i ∣ fib (bidx 15 i) := by
  induction hi with
  | refl => rw [← fastFib_eq]; decide +kernel
  | @step i hi ih =>
    rw [qprod, ← mul_assoc]
    exact fib_dbl_dvd _ _ _ ih (qq_dvd i)

lemma index60 (i : ℕ) : 60 ∣ bidx 15 i := by
  refine ⟨2^(i+1), ?_⟩
  unfold bidx
  rw [show i+3=i+1+2 by omega, pow_add]
  ring

lemma large_core (n : ℕ) (hn : n.Coprime 30) (hl : RR 2 ≤ n) : W n (n*n) := by
  obtain ⟨i,hi,hr,hrr⟩ := rr_select n hl
  obtain ⟨d,hd,hu,hdiv,h15,hpow⟩ := seed_select n hn i
  have hdf : d ∣ fib (bidx 15 i) := hdiv.trans (seed_budget i hi)
  have hdff : d ∣ fib (bidx 15 (i+2)) := hdf.trans ((fib_bidx_mono i).trans (fib_bidx_mono (i+1)))
  have hmod (j : ℕ) (hj : i ≤ j) : n ≡ d*RR j [MOD bidx 15 (i+2)] := by
    have h1 : n ≡ d*RR j [MOD 15] := by simpa using h15.mul (r_mod15 j).symm
    have h2 : n ≡ d*RR j [MOD 2^(i+5)] := by simpa using hpow.mul (r_modpow i j (by omega)).symm
    exact merge_mod h1 h2
  have hbase : n ≡ d [MOD bidx 15 (i+2)] := merge_mod h15 hpow
  by_cases hdlarge : n < d
  · exact (modWitness (index60 _) hdff hbase hdlarge).mono (hu.trans ((qprod_large_le i hi).trans (by simpa [pow_two] using Nat.mul_le_mul hr hr)))
  by_cases hdmed : n < d*RR i
  · have hfin : d*RR i ∣ fib (bidx 15 (i+2)) := (fib_dbl_dvd i d _ hdf (rr_dvd i)).trans (fib_bidx_mono (i+1))
    exact (modWitness (index60 _) hfin (hmod i le_rfl) hdmed).mono (Nat.mul_le_mul (le_of_not_gt hdlarge) hr)
  · have hfin : d*RR (i+1) ∣ fib (bidx 15 (i+2)) := fib_dbl_dvd (i+1) d _ (hdf.trans (fib_bidx_mono i)) (rr_dvd (i+1))
    have hcn : n < d*RR (i+1) := hrr.trans_le (Nat.le_mul_of_pos_left _ (by omega))
    have hstep : RR (i+1) ≤ 2*RR i^2 := by have := r_succ i; omega
    have hdn : d*RR i ≤ n := le_of_not_gt hdmed
    apply (modWitness (index60 _) hfin (hmod (i+1) (by omega)) hcn).mono
    calc
      d*RR (i+1) ≤ d*(2*RR i^2) := Nat.mul_le_mul_left _ hstep
      _ = 2*RR i*(d*RR i) := by ring
      _ ≤ (d*RR i)*(d*RR i) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd)
      _ ≤ n*n := Nat.mul_le_mul hdn hdn

lemma coprime_core (n : ℕ) (hc : n.Coprime 30) : W n (n * max 3000 n) := by
  by_cases hs : n < 3000
  · simpa [max_eq_left hs.le, mul_comm] using small_core n hs hc
  have h3 : 3000 ≤ n := by omega
  rw [max_eq_right h3]
  by_cases hl : RR 2 ≤ n
  · exact large_core n hc hl
  have htop : n ≤ 100000000000000000000 := by
    have hb : RR 2 ≤ 100000000000000000000 := by decide +kernel
    omega
  have hcs : certs ⊆ certs ++ extraCert := fun _ h => List.mem_append_left _ h
  have hecs : extraCert ⊆ certs ++ extraCert := fun _ h => List.mem_append_right _ h
  by_cases h1 : n ≤ 100000
  · exact window c1 hcs (by decide) h3 h1 hc
  by_cases h2 : n ≤ 10000000
  · exact window c2 hecs (by decide) (by omega) h2 hc
  by_cases h4 : n ≤ 10000000000000
  · exact window c3 hecs (by decide) (by omega) h4 hc
  exact window c4 hecs (by decide) (by omega) htop hc

lemma split30 (n : ℕ) : n.Coprime 30 ∨ ∃ p, (p = 2 ∨ p = 3 ∨ p = 5) ∧ p ∣ n := by
  have ht : ∀ r : Fin 30, (r : ℕ).Coprime 30 ∨ 2 ∣ (r:ℕ) ∨ 3 ∣ (r:ℕ) ∨ 5 ∣ (r:ℕ) := by decide +kernel
  let r : Fin 30 := ⟨n%30,Nat.mod_lt _ (by decide)⟩
  have hm : (r:ℕ) ≡ n [MOD 30] := Nat.mod_modEq _ _
  rcases ht r with hr | hr | hr | hr
  · left
    change n.gcd 30 = 1
    rw [← hm.gcd_eq]
    exact hr
  · exact Or.inr ⟨2,by simp,(hm.dvd_iff (by decide)).mp hr⟩
  · exact Or.inr ⟨3,by simp,(hm.dvd_iff (by decide)).mp hr⟩
  · exact Or.inr ⟨5,by simp,(hm.dvd_iff (by decide)).mp hr⟩

lemma all_core (n : ℕ) (hn : 0 < n) : W n (n * max 3000 n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases split30 n with hc | ⟨p,hp,k,rfl⟩
    · exact coprime_core n hc
    have hp2 : 2 ≤ p := by omega
    have hk : 0 < k := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hn)
    have hkn : k < p*k := by nlinarith
    obtain ⟨m,hm,h60,hd,hle⟩ := ih k hkn hk
    refine ⟨p*m, Nat.mul_pos (by omega) hm, h60.trans (dvd_mul_left _ _), lift_smooth m k h60 hd hp, ?_⟩
    rw [← mul_add, mul_assoc]
    exact Nat.mul_le_mul_left _ (hle.trans (Nat.mul_le_mul_left _ (max_le_max le_rfl hkn.le)))

lemma a_le {n m : ℕ} (hm : 0 < m) (hd : m+n ∣ fib m) : OMA.S_oeis_a248593.a n ≤ m := by
  unfold OMA.S_oeis_a248593.a
  apply Nat.sInf_le
  exact ⟨hm, hd⟩

end OMA.A248593Proof

open OMA.A248593Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a248593.main := by
  intro n hn
  by_cases hs : n < 3000
  · obtain ⟨m,hm,hd,hb⟩ := finiteSmall n hn hs
    refine ⟨⟨m,hm,hd⟩, ?_⟩
    intro hx
    have hn' : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 9 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hx
    obtain ⟨h1,h2,h3,h9⟩ := hn'
    exact (a_le hm hd).trans (hb.trans (by simp [bound,h1,h2,h3,h9]))
  · obtain ⟨m,hm,_,hd,hb⟩ := all_core n hn
    rw [max_eq_right (show 3000 ≤ n by omega)] at hb
    have hh : n*(n-1)+n = n*n := by
      calc
        n*(n-1)+n = n*((n-1)+1) := by ring
        _ = n*n := by rw [Nat.sub_add_cancel (show 1 ≤ n by omega)]
    exact ⟨⟨m,hm,hd⟩, fun _ => (a_le hm hd).trans (by omega)⟩
