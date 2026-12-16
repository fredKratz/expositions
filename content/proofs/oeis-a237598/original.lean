import OMAStatements.S_oeis_a237598

namespace OMA.A237598Certificate

-- A bit is set when the corresponding integer is not prime.
def period (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | l + 1 =>
    let m := period p l
    m ||| (m <<< (p * 2 ^ l))

theorem period_spec (p : ℕ) (hp : 0 < p) (l i : ℕ) :
    (period p l).testBit i = true ↔ i < p * 2 ^ l ∧ p ∣ i := by
  induction l generalizing i with
  | zero =>
    simp only [period, pow_zero, mul_one, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro rfl
      exact ⟨hp, Nat.dvd_zero p⟩
    · rintro ⟨hi, hd⟩
      by_contra hn
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
      omega
  | succ l ih =>
    simp only [period, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih, pow_succ, ← Nat.mul_assoc]
    have hd : p ∣ p * 2 ^ l := Nat.dvd_mul_right p _
    constructor
    · rintro (⟨hi, hv⟩ | ⟨hg, hi, hv⟩)
      · exact ⟨by omega, hv⟩
      · refine ⟨by omega, ?_⟩
        have hh := Nat.dvd_add hd hv
        have he : p * 2 ^ l + (i - p * 2 ^ l) = i := by omega
        rw [he] at hh
        exact hh
    · rintro ⟨hi, hv⟩
      by_cases hh : i < p * 2 ^ l
      · exact Or.inl ⟨hh, hv⟩
      · exact Or.inr ⟨by omega, by omega, Nat.dvd_sub hv hd⟩

def fuel (p : ℕ) : ℕ :=
  if 2048 ≤ p then 6 else if 1024 ≤ p then 7 else
  if 512 ≤ p then 8 else if 256 ≤ p then 9 else
  if 128 ≤ p then 10 else if 64 ≤ p then 11 else
  if 32 ≤ p then 12 else if 16 ≤ p then 13 else
  if 8 ≤ p then 14 else if 4 ≤ p then 15 else 16

def ps : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
  179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
  283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
  419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541,
  547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
  661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809,
  811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
  947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069,
  1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223,
  1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373,
  1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511,
  1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657,
  1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811,
  1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987,
  1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129,
  2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287,
  2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423,
  2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617,
  2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741,
  2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903,
  2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ps_good : ∀ p ∈ ps, 2 ≤ p ∧ 94144 + p ≤ p * 2 ^ fuel p := by
  decide +kernel

/-- Bitmask of a list of naturals: bit `q` is set exactly when `q` occurs in the list. -/
def maskOf : List ℕ → ℕ
  | [] => 0
  | p :: rest => (1 <<< p) ||| maskOf rest

theorem maskOf_testBit (l : List ℕ) (q : ℕ) :
    (maskOf l).testBit q = true ↔ q ∈ l := by
  induction l with
  | nil => simp [maskOf]
  | cons p rest ih =>
    rw [maskOf, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons, Nat.one_shiftLeft,
      Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h

def psMask : ℕ := 0x28000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac

set_option maxRecDepth 100000 in
theorem psMask_eq : maskOf ps = psMask := by
  decide +kernel

/-- `smallFactor q n` holds when some `d < n` with `2 ≤ d < q` divides `q`. -/
def smallFactor (q : ℕ) : ℕ → Bool
  | 0 => false
  | d + 1 => (decide (2 ≤ d) && decide (d < q) && q % d == 0) || smallFactor q d

theorem smallFactor_spec (q n : ℕ) (h : smallFactor q n = true) :
    ∃ d, 2 ≤ d ∧ d < q ∧ d ∣ q := by
  induction n with
  | zero => simp [smallFactor] at h
  | succ n ih =>
    simp only [smallFactor, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    rcases h with ⟨⟨h2, hlt⟩, hmod⟩ | h
    · exact ⟨n, h2, hlt, Nat.dvd_of_mod_eq_zero hmod⟩
    · exact ih h

/-- Every `q < n` with `2 ≤ q` is in `ps` or has a small proper divisor. -/
def covOK : ℕ → Bool
  | 0 => true
  | n + 1 => (decide (n < 2) || psMask.testBit n || smallFactor n 56) && covOK n

theorem covOK_spec (n : ℕ) (h : covOK n = true) :
    ∀ q < n, 2 ≤ q → q ∈ ps ∨ ∃ d, 2 ≤ d ∧ d < q ∧ d ∣ q := by
  induction n with
  | zero => intro q hq; omega
  | succ n ih =>
    simp only [covOK, Bool.and_eq_true] at h
    intro q hq h2
    by_cases hlt : q < n
    · exact ih h.2 q hlt h2
    · obtain rfl : q = n := by omega
      have h1 := h.1
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
      rcases h1 with (h1 | h1) | h1
      · omega
      · left
        rw [← psMask_eq, maskOf_testBit] at h1
        exact h1
      · exact Or.inr (smallFactor_spec q 56 h1)

set_option maxRecDepth 100000 in
theorem cov3010 : covOK 3010 = true := by
  decide +kernel

theorem ps_complete (p : ℕ) (hp : p.Prime) (hb : p < 3010) : p ∈ ps := by
  rcases covOK_spec 3010 cov3010 p hb hp.two_le with h | ⟨d, hd, hlt, hv⟩
  · exact h
  · have he := (Nat.dvd_prime_two_le hp hd).mp hv
    omega

-- In an interval beginning at a, mark multiples of p other than p itself.
def mark (a w p : ℕ) : ℕ :=
  ((period p (fuel p) >>> (a % p)) % 2 ^ w) &&& ((2 ^ w - 1) <<< (2 * p - a))

theorem mark_spec (a w p i : ℕ) (hp : 0 < p)
    (hf : w + p ≤ p * 2 ^ fuel p) (hi : i < w) :
    (mark a w p).testBit i = true ↔ p ∣ a + i ∧ 2 * p ≤ a + i := by
  unfold mark
  simp only [Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true,
    decide_eq_true_eq, period_spec p hp]
  have hrem : a % p < p := Nat.mod_lt _ hp
  have hrange : a % p + i < p * 2 ^ fuel p := by omega
  have hrewrite : a + i = p * (a / p) + (a % p + i) := by
    have h := Nat.mod_add_div a p
    omega
  have hdiv : p ∣ a % p + i ↔ p ∣ a + i := by
    rw [hrewrite]
    have hm : p ∣ p * (a / p) := Nat.dvd_mul_right p _
    constructor
    · exact Nat.dvd_add hm
    · intro hd
      have hh := Nat.dvd_sub hd hm
      have he : p * (a / p) + (a % p + i) - p * (a / p) = a % p + i := by omega
      rw [he] at hh
      exact hh
  constructor
  · rintro ⟨⟨_, _, hd⟩, hg, _⟩
    exact ⟨hdiv.mp hd, by omega⟩
  · rintro ⟨hd, hg⟩
    exact ⟨⟨hi, hrange, hdiv.mpr hd⟩, by omega, by omega⟩

def combine (a w : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: rest => mark a w p ||| combine a w rest

theorem combine_spec (a w i : ℕ) (l : List ℕ)
    (h : ∀ p ∈ l, 2 ≤ p ∧ w + p ≤ p * 2 ^ fuel p) (hi : i < w) :
    (combine a w l).testBit i = true ↔ ∃ p ∈ l, p ∣ a + i ∧ 2 * p ≤ a + i := by
  induction l with
  | nil => simp [combine]
  | cons p rest ih =>
    have hp := h p (by simp)
    have hr : ∀ q ∈ rest, 2 ≤ q ∧ w + q ≤ q * 2 ^ fuel q := by
      intro q hq
      exact h q (List.mem_cons_of_mem p hq)
    rw [combine, Nat.testBit_or, Bool.or_eq_true,
      mark_spec a w p i (by omega) hp.2 hi, ih hr]
    constructor
    · rintro (⟨hd, hb⟩ | ⟨q, hq, hd, hb⟩)
      · exact ⟨p, by simp, hd, hb⟩
      · exact ⟨q, List.mem_cons_of_mem p hq, hd, hb⟩
    · rintro ⟨q, hq, hd, hb⟩
      rcases List.mem_cons.mp hq with hqp | hqr
      · subst q
        exact Or.inl ⟨hd, hb⟩
      · exact Or.inr ⟨q, hqr, hd, hb⟩

def sieve (a w : ℕ) : ℕ := (if a = 1 then 1 else 0) ||| combine a w ps

theorem sieve_spec (a w i : ℕ) (ha : 1 ≤ a) (hw : w ≤ 94144)
    (hi : i < w) (hmax : a + i ≤ 9046650) :
    (sieve a w).testBit i = false ↔ (a + i).Prime := by
  have hps : ∀ p ∈ ps, 2 ≤ p ∧ w + p ≤ p * 2 ^ fuel p := by
    intro p hp
    have hh := ps_good p hp
    exact ⟨hh.1, by omega⟩
  have hone : (if a = 1 then 1 else 0 : ℕ).testBit i = true ↔ a + i = 1 := by
    by_cases h : a = 1
    · simp only [if_pos h, Nat.testBit_one_eq_true_iff_self_eq_zero]
      omega
    · simp only [if_neg h, Nat.zero_testBit, Bool.false_eq_true, false_iff]
      omega
  have hs : (sieve a w).testBit i = true ↔ ¬ (a + i).Prime := by
    unfold sieve
    rw [Nat.testBit_or, Bool.or_eq_true, hone, combine_spec a w i ps hps hi]
    constructor
    · rintro (hh | ⟨p, hp, hd, hb⟩)
      · rw [hh]
        exact Nat.not_prime_one
      · intro hn
        have he := (Nat.dvd_prime_two_le hn (ps_good p hp).1).mp hd
        have hp2 := (ps_good p hp).1
        omega
    · intro hn
      by_cases hh : a + i = 1
      · exact Or.inl hh
      · have hpos : 0 < a + i := by omega
        let p := (a + i).minFac
        have hp : p.Prime := Nat.minFac_prime hh
        have hsq : p * p ≤ a + i := by
          simpa only [p, pow_two] using Nat.minFac_sq_le_self hpos hn
        have hb : p < 3010 := by
          by_contra! hc
          have hm : 3010 * 3010 ≤ p * p := Nat.mul_le_mul hc hc
          omega
        have hmem := ps_complete p hp hb
        have hd : p ∣ a + i := Nat.minFac_dvd _
        have htwo : 2 * p ≤ a + i := le_trans (Nat.mul_le_mul_right p hp.two_le) hsq
        exact Or.inr ⟨p, hmem, hd, htwo⟩
  constructor
  · intro hb
    by_contra hn
    have ht := hs.mpr hn
    simp [hb] at ht
  · intro hp
    cases hb : (sieve a w).testBit i with
    | false => rfl
    | true => exact False.elim ((hs.mp hb) hp)

-- Counting bits in bytes makes the numeric checks much smaller.
theorem count_congr_local (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (n : ℕ) (h : ∀ i < n, P i ↔ Q i) : Nat.count P n = Nat.count Q n := by
  apply le_antisymm
  · exact Nat.count_mono_left (fun i hi => (h i hi).mp)
  · exact Nat.count_mono_left (fun i hi => (h i hi).mpr)

theorem count_shift (m a b : ℕ) :
    Nat.count (fun i => m.testBit i = false) (a + b) =
      Nat.count (fun i => m.testBit i = false) a +
        Nat.count (fun i => (m >>> a).testBit i = false) b := by
  rw [Nat.count_add]
  simp only [Nat.testBit_shiftRight]

def byteZeros (x : ℕ) : ℕ := (0x112122312232334122323342334344512232334233434452334344534454556122323342334344523343445344545562334344534454556344545564556566712232334233434452334344534454556233434453445455634454556455656672334344534454556344545564556566734454556455656674556566756676778 >>> (4 * x)) % 16

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem byteZeros_check : ∀ x ∈ List.range 256,
    byteZeros x = Nat.count (fun i => x.testBit i = false) 8 := by
  decide +kernel

theorem byteZeros_spec (x : ℕ) (hx : x < 256) :
    byteZeros x = Nat.count (fun i => x.testBit i = false) 8 :=
  byteZeros_check x (List.mem_range.mpr hx)

theorem count_byte_mod (m : ℕ) :
    Nat.count (fun i => (m % 256).testBit i = false) 8 =
      Nat.count (fun i => m.testBit i = false) 8 := by
  apply count_congr_local
  intro i hi
  rw [show (256 : ℕ) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow]
  simp [hi]

def zeroBytes : ℕ → ℕ → ℕ
  | m, 0 => 0
  | m, b + 1 => byteZeros (m % 256) + zeroBytes (m >>> 8) b

theorem zeroBytes_spec (m b : ℕ) :
    zeroBytes m b = Nat.count (fun i => m.testBit i = false) (8 * b) := by
  induction b generalizing m with
  | zero => simp [zeroBytes]
  | succ b ih =>
    rw [zeroBytes, byteZeros_spec _ (Nat.mod_lt _ (by decide : 0 < 256)), count_byte_mod, ih]
    rw [show 8 * (b + 1) = 8 + 8 * b by omega, count_shift]

def zeroCount (m w : ℕ) : ℕ := zeroBytes m (w / 8) +
  Nat.count (fun i => (m >>> (8 * (w / 8))).testBit i = false) (w % 8)

theorem zeroCount_spec (m w : ℕ) :
    zeroCount m w = Nat.count (fun i => m.testBit i = false) w := by
  rw [zeroCount, zeroBytes_spec, ← count_shift]
  have he : 8 * (w / 8) + w % 8 = w := by omega
  rw [he]

def zeroBlock (m : ℕ) : ℕ := zeroCount (m % 2 ^ 1471) 1471

theorem zeroBlock_spec (m : ℕ) :
    zeroBlock m = Nat.count (fun i => m.testBit i = false) 1471 := by
  rw [zeroBlock, zeroCount_spec]
  apply count_congr_local
  intro i hi
  rw [Nat.testBit_mod_two_pow]
  simp [hi]

theorem gap_noTri (c r : ℕ) (hlo : r ^ 2 < 8 * c + 1)
    (hhi : 8 * c + 1 < (r + 1) ^ 2) (t : ℕ) : c ≠ t * (t + 1) / 2 := by
  intro ht
  have hm : t * (t + 1) % 2 = 0 := by
    have h : t % 2 = 0 ∨ t % 2 = 1 := by omega
    rcases h with h | h
    · rw [Nat.mul_mod, h] <;> simp
    · have hn : (t + 1) % 2 = 0 := by omega
      rw [Nat.mul_mod, hn] <;> simp
  have hprod : t * (t + 1) = 2 * c := by
    have h := Nat.mod_add_div (t * (t + 1)) 2
    omega
  have hs : 8 * c + 1 = (2 * t + 1) ^ 2 := by nlinarith
  have hroot : r = Nat.sqrt (8 * c + 1) := Nat.eq_sqrt'.mpr ⟨le_of_lt hlo, hhi⟩
  have hroot' : 2 * t + 1 = Nat.sqrt (8 * c + 1) := by
    rw [hs, Nat.sqrt_eq']
  have he : r = 2 * t + 1 := hroot.trans hroot'.symm
  have hsq : r ^ 2 = 8 * c + 1 := by rw [he, ← hs]
  omega

-- Each list entry is the integer square root of the relevant discriminant.
def check : ℕ → ℕ → List ℕ → ℕ → Bool
  | m, c, [], e => c == e
  | m, c, r :: rs, e =>
    let c' := c + zeroBlock m
    decide (r ^ 2 < 8 * c' + 1 ∧ 8 * c' + 1 < (r + 1) ^ 2) &&
      check (m >>> 1471) c' rs e

theorem check_spec (rs : List ℕ) (m c e : ℕ) (h : check m c rs e = true) :
    c + Nat.count (fun i => m.testBit i = false) (1471 * rs.length) = e ∧
    ∀ j, 0 < j → j ≤ rs.length → ∀ t,
      c + Nat.count (fun i => m.testBit i = false) (1471 * j) ≠ t * (t + 1) / 2 := by
  induction rs generalizing m c with
  | nil =>
    have he : c = e := by simpa [check] using h
    constructor
    · simpa using he
    · intro j hj hj' t
      simp at hj'
      omega
  | cons r rs ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hgap, hrest⟩ := h
    have hind := ih (m >>> 1471) (c + zeroBlock m) hrest
    rw [zeroBlock_spec] at hind hgap
    have hlen : 1471 * (r :: rs).length = 1471 + 1471 * rs.length := by
      simp only [List.length_cons]
      omega
    constructor
    · rw [hlen, count_shift]
      have hh := hind.1
      omega
    · intro j hj hj' t
      by_cases h1 : j = 1
      · subst j
        simpa only [mul_one] using gap_noTri _ r hgap.1 hgap.2 t
      · have hj0 : 0 < j - 1 := by omega
        have hj1 : j - 1 ≤ rs.length := by
          simp only [List.length_cons] at hj'
          omega
        have hrec := hind.2 (j - 1) hj0 hj1 t
        rw [show 1471 * j = 1471 + 1471 * (j - 1) by omega, count_shift]
        omega

set_option maxRecDepth 100000 in
theorem chunk_spec (k0 : ℕ) (rs : List ℕ) (c e : ℕ)
    (hprev : Nat.primeCounting (k0 * 1471) = c)
    (hlen : 1471 * rs.length ≤ 94144)
    (hbound : k0 * 1471 + 1471 * rs.length ≤ 9046650)
    (hc : check (sieve (k0 * 1471 + 1) (1471 * rs.length)) c rs e = true) :
    Nat.primeCounting ((k0 + rs.length) * 1471) = e ∧
    ∀ k, k0 < k → k ≤ k0 + rs.length → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  have hcount (j : ℕ) (hj : j ≤ rs.length) :
      Nat.primeCounting ((k0 + j) * 1471) =
        c + Nat.count (fun i => (sieve (k0 * 1471 + 1) (1471 * rs.length)).testBit i = false)
          (1471 * j) := by
    unfold Nat.primeCounting Nat.primeCounting' at hprev ⊢
    rw [show (k0 + j) * 1471 + 1 = (k0 * 1471 + 1) + 1471 * j by omega,
      Nat.count_add, hprev]
    congr 1
    apply count_congr_local
    intro i hi
    exact (sieve_spec (k0 * 1471 + 1) (1471 * rs.length) i
      (by omega) hlen (by omega) (by omega)).symm
  have hs := check_spec rs _ c e hc
  constructor
  · exact (hcount rs.length le_rfl).trans hs.1
  · intro k hk hk' t
    have hj : k - k0 ≤ rs.length := by omega
    have hh := hcount (k - k0) hj
    rw [show k0 + (k - k0) = k by omega] at hh
    rw [hh]
    exact hs.2 (k - k0) (by omega) hj t

theorem primeCounting_of_zeroCount (n c : ℕ) (hn : n ≤ 94144)
    (h : zeroCount (sieve 1 n) n = c) : Nat.primeCounting n = c := by
  rw [zeroCount_spec] at h
  unfold Nat.primeCounting Nat.primeCounting'
  rw [show n + 1 = 1 + n by omega, Nat.count_add]
  have h0 : Nat.count Nat.Prime 1 = 0 := by simp [Nat.count_one, Nat.not_prime_zero]
  rw [h0, zero_add, ← h]
  apply count_congr_local
  intro i hi
  exact (sieve_spec 1 n i (by omega) hn hi (by omega)).symm

set_option maxRecDepth 100000 in
theorem zc12301 : zeroCount (sieve 1 12301) 12301 = 1471 := by
  decide +kernel

theorem pi12301 : Nat.primeCounting 12301 = 1471 :=
  primeCounting_of_zeroCount 12301 1471 (by norm_num) zc12301

theorem primeBound : OMA.S_oeis_a237598.prime 1471 ≤ 12301 := by
  unfold OMA.S_oeis_a237598.prime
  change Nat.nth Nat.Prime 1470 ≤ 12301
  by_contra! h
  have hh : Nat.primeCounting' (12301 + 1) ≤ Nat.primeCounting' (Nat.nth Nat.Prime 1470) :=
    Nat.monotone_primeCounting' (by omega)
  rw [Nat.primeCounting'_nth_eq, ← Nat.primeCounting_eq_primeCounting'_succ, pi12301] at hh
  omega

def roots0 : List ℕ := [43, 58, 69, 78, 86, 93, 100, 106, 112, 117, 122, 127, 131, 136, 140, 144,
  148, 152, 156, 159, 163, 166, 170, 173, 176, 179, 182, 185, 188, 191, 194, 197,
  199, 202, 205, 207, 210, 213, 215, 218, 220, 222, 225, 227, 229, 232, 234, 236,
  238, 241, 243, 245, 247, 249, 251, 253, 255, 257, 259, 261, 263, 265, 267, 269]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check0 : check (sieve (0 * 1471 + 1) (1471 * roots0.length)) 0 roots0 9082 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk0 : Nat.primeCounting (64 * 1471) = 9082 ∧
    ∀ k, 0 < k → k ≤ 64 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 0 roots0 0 9082 (by simp) (by decide) (by decide) check0

def roots1 : List ℕ := [271, 273, 275, 277, 278, 280, 282, 284, 286, 287, 289, 291, 293, 294, 296, 298,
  299, 301, 303, 304, 306, 308, 309, 311, 312, 314, 316, 317, 319, 320, 322, 323,
  325, 326, 328, 329, 331, 332, 334, 335, 337, 338, 340, 341, 343, 344, 345, 347,
  348, 350, 351, 352, 354, 355, 356, 358, 359, 360, 362, 363, 364, 366, 367, 368]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check1 : check (sieve (64 * 1471 + 1) (1471 * roots1.length)) 9082 roots1 17019 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk1 : Nat.primeCounting (128 * 1471) = 17019 ∧
    ∀ k, 64 < k → k ≤ 128 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 64 roots1 9082 17019 (chunk0.1) (by decide) (by decide) check1

def roots2 : List ℕ := [370, 371, 372, 374, 375, 376, 378, 379, 380, 381, 383, 384, 385, 386, 388, 389,
  390, 391, 392, 394, 395, 396, 397, 399, 400, 401, 402, 403, 405, 406, 407, 408,
  409, 410, 411, 412, 414, 415, 416, 417, 418, 420, 421, 422, 423, 424, 425, 426,
  427, 428, 429, 430, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check2 : check (sieve (128 * 1471 + 1) (1471 * roots2.length)) 17019 roots2 24639 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk2 : Nat.primeCounting (192 * 1471) = 24639 ∧
    ∀ k, 128 < k → k ≤ 192 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 128 roots2 17019 24639 (chunk1.1) (by decide) (by decide) check2

def roots3 : List ℕ := [444, 446, 447, 447, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460,
  461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476,
  477, 478, 479, 480, 481, 482, 483, 484, 484, 485, 486, 487, 488, 489, 490, 491,
  492, 493, 494, 495, 496, 497, 498, 499, 499, 500, 501, 502, 503, 504, 505, 506]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check3 : check (sieve (192 * 1471 + 1) (1471 * roots3.length)) 24639 roots3 32029 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk3 : Nat.primeCounting (256 * 1471) = 32029 ∧
    ∀ k, 192 < k → k ≤ 256 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 192 roots3 24639 32029 (chunk2.1) (by decide) (by decide) check3

def roots4 : List ℕ := [507, 508, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 517, 518, 519, 520,
  521, 522, 523, 523, 524, 525, 526, 527, 528, 529, 529, 530, 531, 532, 533, 534,
  535, 535, 536, 537, 538, 539, 540, 541, 541, 542, 543, 544, 545, 546, 546, 547,
  548, 549, 550, 550, 551, 552, 553, 554, 554, 555, 556, 557, 558, 558, 559, 560]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check4 : check (sieve (256 * 1471 + 1) (1471 * roots4.length)) 32029 roots4 39288 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk4 : Nat.primeCounting (320 * 1471) = 39288 ∧
    ∀ k, 256 < k → k ≤ 320 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 256 roots4 32029 39288 (chunk3.1) (by decide) (by decide) check4

def roots5 : List ℕ := [561, 562, 563, 563, 564, 565, 566, 567, 567, 568, 569, 570, 570, 571, 572, 573,
  574, 574, 575, 576, 577, 578, 578, 579, 580, 581, 581, 582, 583, 584, 584, 585,
  586, 587, 588, 588, 589, 590, 591, 591, 592, 593, 594, 594, 595, 596, 597, 597,
  598, 599, 599, 600, 601, 602, 602, 603, 604, 605, 605, 606, 607, 608, 608, 609]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check5 : check (sieve (320 * 1471 + 1) (1471 * roots5.length)) 39288 roots5 46433 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk5 : Nat.primeCounting (384 * 1471) = 46433 ∧
    ∀ k, 320 < k → k ≤ 384 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 320 roots5 39288 46433 (chunk4.1) (by decide) (by decide) check5

def roots6 : List ℕ := [610, 610, 611, 612, 613, 613, 614, 615, 616, 616, 617, 618, 618, 619, 620, 621,
  621, 622, 623, 623, 624, 625, 626, 626, 627, 628, 628, 629, 630, 631, 631, 632,
  633, 633, 634, 635, 636, 636, 637, 638, 638, 639, 640, 640, 641, 642, 642, 643,
  644, 644, 645, 646, 646, 647, 648, 648, 649, 650, 650, 651, 652, 652, 653, 654]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check6 : check (sieve (384 * 1471 + 1) (1471 * roots6.length)) 46433 roots6 53491 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk6 : Nat.primeCounting (448 * 1471) = 53491 ∧
    ∀ k, 384 < k → k ≤ 448 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 384 roots6 46433 53491 (chunk5.1) (by decide) (by decide) check6

def roots7 : List ℕ := [654, 655, 656, 656, 657, 658, 658, 659, 660, 660, 661, 662, 662, 663, 664, 664,
  665, 666, 666, 667, 668, 668, 669, 670, 670, 671, 672, 672, 673, 673, 674, 675,
  675, 676, 677, 677, 678, 679, 679, 680, 681, 681, 682, 683, 683, 684, 684, 685,
  686, 686, 687, 688, 688, 689, 690, 690, 691, 691, 692, 693, 693, 694, 694, 695]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check7 : check (sieve (448 * 1471 + 1) (1471 * roots7.length)) 53491 roots7 60475 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk7 : Nat.primeCounting (512 * 1471) = 60475 ∧
    ∀ k, 448 < k → k ≤ 512 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 448 roots7 53491 60475 (chunk6.1) (by decide) (by decide) check7

def roots8 : List ℕ := [696, 696, 697, 698, 698, 699, 699, 700, 701, 701, 702, 703, 703, 704, 704, 705,
  706, 706, 707, 708, 708, 709, 709, 710, 711, 711, 712, 712, 713, 714, 714, 715,
  716, 716, 717, 717, 718, 718, 719, 720, 720, 721, 721, 722, 723, 723, 724, 725,
  725, 726, 726, 727, 727, 728, 729, 729, 730, 730, 731, 732, 732, 733, 733, 734]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check8 : check (sieve (512 * 1471 + 1) (1471 * roots8.length)) 60475 roots8 67424 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk8 : Nat.primeCounting (576 * 1471) = 67424 ∧
    ∀ k, 512 < k → k ≤ 576 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 512 roots8 60475 67424 (chunk7.1) (by decide) (by decide) check8

def roots9 : List ℕ := [734, 735, 736, 736, 737, 737, 738, 739, 739, 740, 740, 741, 742, 742, 743, 743,
  744, 744, 745, 746, 746, 747, 747, 748, 748, 749, 750, 750, 751, 751, 752, 752,
  753, 754, 754, 755, 755, 756, 756, 757, 758, 758, 759, 759, 760, 760, 761, 762,
  762, 763, 763, 764, 764, 765, 765, 766, 767, 767, 768, 768, 769, 769, 770, 770]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check9 : check (sieve (576 * 1471 + 1) (1471 * roots9.length)) 67424 roots9 74293 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk9 : Nat.primeCounting (640 * 1471) = 74293 ∧
    ∀ k, 576 < k → k ≤ 640 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 576 roots9 67424 74293 (chunk8.1) (by decide) (by decide) check9

def roots10 : List ℕ := [771, 772, 772, 773, 773, 774, 774, 775, 775, 776, 776, 777, 777, 778, 779, 779,
  780, 780, 781, 781, 782, 782, 783, 784, 784, 785, 785, 786, 786, 787, 787, 788,
  788, 789, 789, 790, 790, 791, 792, 792, 793, 793, 794, 794, 795, 795, 796, 796,
  797, 798, 798, 799, 799, 800, 800, 801, 801, 802, 802, 803, 803, 804, 804, 805]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check10 : check (sieve (640 * 1471 + 1) (1471 * roots10.length)) 74293 roots10 81102 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk10 : Nat.primeCounting (704 * 1471) = 81102 ∧
    ∀ k, 640 < k → k ≤ 704 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 640 roots10 74293 81102 (chunk9.1) (by decide) (by decide) check10

def roots11 : List ℕ := [806, 806, 806, 807, 808, 808, 809, 809, 810, 810, 811, 811, 812, 812, 813, 813,
  814, 814, 815, 815, 816, 816, 817, 817, 818, 818, 819, 819, 820, 820, 821, 822,
  822, 823, 823, 824, 824, 825, 825, 826, 826, 827, 827, 828, 828, 829, 829, 830,
  830, 831, 831, 832, 832, 833, 833, 834, 834, 835, 835, 836, 836, 837, 837, 838]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check11 : check (sieve (704 * 1471 + 1) (1471 * roots11.length)) 81102 roots11 87864 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk11 : Nat.primeCounting (768 * 1471) = 87864 ∧
    ∀ k, 704 < k → k ≤ 768 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 704 roots11 81102 87864 (chunk10.1) (by decide) (by decide) check11

def roots12 : List ℕ := [838, 839, 839, 840, 840, 841, 841, 842, 842, 843, 843, 844, 844, 845, 845, 846,
  846, 847, 847, 848, 848, 849, 849, 850, 850, 851, 851, 852, 852, 853, 853, 854,
  854, 855, 855, 856, 856, 857, 857, 858, 858, 859, 859, 860, 860, 861, 861, 862,
  862, 863, 863, 864, 864, 865, 865, 866, 866, 867, 867, 868, 868, 869, 869, 870]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check12 : check (sieve (768 * 1471 + 1) (1471 * roots12.length)) 87864 roots12 94615 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk12 : Nat.primeCounting (832 * 1471) = 94615 ∧
    ∀ k, 768 < k → k ≤ 832 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 768 roots12 87864 94615 (chunk11.1) (by decide) (by decide) check12

def roots13 : List ℕ := [870, 871, 871, 871, 872, 872, 873, 873, 874, 874, 875, 875, 876, 876, 877, 877,
  878, 878, 879, 879, 879, 880, 880, 881, 881, 882, 882, 883, 883, 884, 884, 885,
  885, 886, 886, 887, 887, 888, 888, 889, 889, 889, 890, 890, 891, 891, 892, 892,
  893, 893, 894, 894, 895, 895, 896, 896, 896, 897, 897, 898, 898, 899, 899, 900]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check13 : check (sieve (832 * 1471 + 1) (1471 * roots13.length)) 94615 roots13 101297 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk13 : Nat.primeCounting (896 * 1471) = 101297 ∧
    ∀ k, 832 < k → k ≤ 896 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 832 roots13 94615 101297 (chunk12.1) (by decide) (by decide) check13

def roots14 : List ℕ := [900, 901, 901, 902, 902, 903, 903, 903, 904, 904, 905, 905, 906, 906, 907, 907,
  908, 908, 908, 909, 909, 910, 910, 911, 911, 912, 912, 913, 913, 913, 914, 914,
  915, 915, 916, 916, 917, 917, 918, 918, 918, 919, 919, 920, 920, 921, 921, 922,
  922, 923, 923, 923, 924, 924, 925, 925, 926, 926, 927, 927, 928, 928, 928, 929]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check14 : check (sieve (896 * 1471 + 1) (1471 * roots14.length)) 101297 roots14 107960 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk14 : Nat.primeCounting (960 * 1471) = 107960 ∧
    ∀ k, 896 < k → k ≤ 960 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 896 roots14 101297 107960 (chunk13.1) (by decide) (by decide) check14

def roots15 : List ℕ := [929, 930, 930, 931, 931, 931, 932, 932, 933, 933, 934, 934, 935, 935, 935, 936,
  936, 937, 937, 938, 938, 939, 939, 940, 940, 940, 941, 941, 942, 942, 943, 943,
  943, 944, 944, 945, 945, 946, 946, 947, 947, 947, 948, 948, 949, 949, 950, 950,
  951, 951, 951, 952, 952, 953, 953, 954, 954, 954, 955, 955, 956, 956, 957, 957]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check15 : check (sieve (960 * 1471 + 1) (1471 * roots15.length)) 107960 roots15 114625 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk15 : Nat.primeCounting (1024 * 1471) = 114625 ∧
    ∀ k, 960 < k → k ≤ 1024 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 960 roots15 107960 114625 (chunk14.1) (by decide) (by decide) check15

def roots16 : List ℕ := [958, 958, 958, 959, 959, 960, 960, 961, 961, 961, 962, 962, 963, 963, 964, 964,
  964, 965, 965, 966, 966, 966, 967, 967, 968, 968, 969, 969, 969, 970, 970, 971,
  971, 972, 972, 972, 973, 973, 974, 974, 975, 975, 975, 976, 976, 977, 977, 977,
  978, 978, 979, 979, 980, 980, 980, 981, 981, 982, 982, 982, 983, 983, 984, 984]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check16 : check (sieve (1024 * 1471 + 1) (1471 * roots16.length)) 114625 roots16 121162 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk16 : Nat.primeCounting (1088 * 1471) = 121162 ∧
    ∀ k, 1024 < k → k ≤ 1088 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 1024 roots16 114625 121162 (chunk15.1) (by decide) (by decide) check16

def roots17 : List ℕ := [984, 985, 985, 986, 986, 987, 987, 987, 988, 988, 989, 989, 989, 990, 990, 991,
  991, 992, 992, 992, 993, 993, 994, 994, 995, 995, 995, 996, 996, 997, 997, 997,
  998, 998, 999, 999, 999, 1000, 1000, 1001, 1001, 1001, 1002, 1002, 1003, 1003, 1004, 1004,
  1004, 1005, 1005, 1006, 1006, 1006, 1007, 1007, 1008, 1008, 1008, 1009, 1009, 1010, 1010, 1010]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check17 : check (sieve (1088 * 1471 + 1) (1471 * roots17.length)) 121162 roots17 127754 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk17 : Nat.primeCounting (1152 * 1471) = 127754 ∧
    ∀ k, 1088 < k → k ≤ 1152 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 1088 roots17 121162 127754 (chunk16.1) (by decide) (by decide) check17

def roots18 : List ℕ := [1011, 1011, 1012, 1012, 1013, 1013, 1013, 1014, 1014, 1015, 1015, 1015, 1016, 1016, 1017, 1017,
  1017, 1018, 1018, 1018, 1019, 1019, 1020, 1020, 1020, 1021, 1021, 1022, 1022, 1022, 1023, 1023,
  1024, 1024, 1024, 1025, 1025, 1026, 1026, 1027, 1027, 1027, 1028, 1028, 1028, 1029, 1029, 1030,
  1030, 1030, 1031, 1031, 1032, 1032, 1032, 1033, 1033, 1034, 1034, 1034, 1035, 1035, 1036, 1036]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check18 : check (sieve (1152 * 1471 + 1) (1471 * roots18.length)) 127754 roots18 134282 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk18 : Nat.primeCounting (1216 * 1471) = 134282 ∧
    ∀ k, 1152 < k → k ≤ 1216 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 1152 roots18 127754 134282 (chunk17.1) (by decide) (by decide) check18

def roots19 : List ℕ := [1036, 1037, 1037, 1038, 1038, 1038, 1039, 1039, 1040, 1040, 1040, 1041, 1041, 1042, 1042, 1042,
  1043, 1043, 1043, 1044, 1044, 1045, 1045, 1045, 1046, 1046, 1047, 1047, 1047, 1048, 1048, 1049,
  1049, 1049, 1050, 1050, 1050, 1051, 1051, 1052, 1052, 1052, 1053, 1053, 1054, 1054, 1054, 1055,
  1055, 1056, 1056, 1056, 1057, 1057, 1058, 1058, 1058, 1059, 1059, 1059, 1060, 1060, 1061, 1061]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check19 : check (sieve (1216 * 1471 + 1) (1471 * roots19.length)) 134282 roots19 140843 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk19 : Nat.primeCounting (1280 * 1471) = 140843 ∧
    ∀ k, 1216 < k → k ≤ 1280 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 1216 roots19 134282 140843 (chunk18.1) (by decide) (by decide) check19

def roots20 : List ℕ := [1061, 1062, 1062, 1063, 1063, 1063, 1064, 1064, 1064, 1065, 1065, 1066, 1066, 1066, 1067, 1067,
  1067, 1068, 1068, 1069, 1069, 1069, 1070, 1070, 1071, 1071, 1071, 1072, 1072, 1072, 1073, 1073,
  1074, 1074, 1074, 1075, 1075, 1075, 1076, 1076, 1077, 1077, 1077, 1078, 1078, 1079, 1079, 1079,
  1080, 1080, 1080, 1081, 1081, 1082, 1082, 1082, 1083, 1083, 1083, 1084, 1084, 1084, 1085, 1085]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check20 : check (sieve (1280 * 1471 + 1) (1471 * roots20.length)) 140843 roots20 147327 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk20 : Nat.primeCounting (1344 * 1471) = 147327 ∧
    ∀ k, 1280 < k → k ≤ 1344 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 1280 roots20 140843 147327 (chunk19.1) (by decide) (by decide) check20

def roots21 : List ℕ := [1086, 1086, 1086, 1087, 1087, 1087, 1088, 1088, 1089, 1089, 1089, 1090, 1090, 1090, 1091, 1091,
  1092, 1092, 1092, 1093, 1093, 1093, 1094, 1094, 1095, 1095, 1095, 1096, 1096, 1096, 1097, 1097,
  1098, 1098, 1098, 1099, 1099, 1099, 1100, 1100, 1101, 1101, 1101, 1102, 1102, 1102, 1103, 1103,
  1103, 1104, 1104, 1104, 1105, 1105, 1106, 1106, 1106, 1107, 1107, 1107, 1108, 1108, 1109, 1109]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check21 : check (sieve (1344 * 1471 + 1) (1471 * roots21.length)) 147327 roots21 153846 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk21 : Nat.primeCounting (1408 * 1471) = 153846 ∧
    ∀ k, 1344 < k → k ≤ 1408 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 1344 roots21 147327 153846 (chunk20.1) (by decide) (by decide) check21

def roots22 : List ℕ := [1109, 1110, 1110, 1110, 1111, 1111, 1111, 1112, 1112, 1112, 1113, 1113, 1114, 1114, 1114, 1115,
  1115, 1115, 1116, 1116, 1116, 1117, 1117, 1118, 1118, 1118, 1119, 1119, 1119, 1120, 1120, 1120,
  1121, 1121, 1122, 1122, 1122, 1123, 1123, 1123, 1124, 1124, 1124, 1125, 1125, 1125, 1126, 1126,
  1127, 1127, 1127, 1128, 1128, 1128, 1129, 1129, 1129, 1130, 1130, 1131, 1131, 1131, 1132, 1132]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check22 : check (sieve (1408 * 1471 + 1) (1471 * roots22.length)) 153846 roots22 160316 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk22 : Nat.primeCounting (1472 * 1471) = 160316 ∧
    ∀ k, 1408 < k → k ≤ 1472 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 1408 roots22 153846 160316 (chunk21.1) (by decide) (by decide) check22

def roots23 : List ℕ := [1132, 1133, 1133, 1133, 1134, 1134, 1134, 1135, 1135, 1136, 1136, 1136, 1137, 1137, 1137, 1138,
  1138, 1138, 1139, 1139, 1139, 1140, 1140, 1140, 1141, 1141, 1141, 1142, 1142, 1143, 1143, 1143,
  1144, 1144, 1144, 1145, 1145, 1145, 1146, 1146, 1146, 1147, 1147, 1147, 1148, 1148, 1148, 1149,
  1149, 1150, 1150, 1150, 1151, 1151, 1151, 1152, 1152, 1152, 1153, 1153, 1153, 1154, 1154, 1154]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check23 : check (sieve (1472 * 1471 + 1) (1471 * roots23.length)) 160316 roots23 166737 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk23 : Nat.primeCounting (1536 * 1471) = 166737 ∧
    ∀ k, 1472 < k → k ≤ 1536 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 1472 roots23 160316 166737 (chunk22.1) (by decide) (by decide) check23

def roots24 : List ℕ := [1155, 1155, 1155, 1156, 1156, 1157, 1157, 1157, 1158, 1158, 1158, 1159, 1159, 1159, 1160, 1160,
  1160, 1161, 1161, 1161, 1162, 1162, 1162, 1163, 1163, 1163, 1164, 1164, 1165, 1165, 1165, 1166,
  1166, 1166, 1167, 1167, 1167, 1168, 1168, 1168, 1169, 1169, 1169, 1170, 1170, 1170, 1171, 1171,
  1171, 1172, 1172, 1172, 1173, 1173, 1173, 1174, 1174, 1174, 1175, 1175, 1175, 1176, 1176, 1176]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check24 : check (sieve (1536 * 1471 + 1) (1471 * roots24.length)) 166737 roots24 173114 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk24 : Nat.primeCounting (1600 * 1471) = 173114 ∧
    ∀ k, 1536 < k → k ≤ 1600 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 1536 roots24 166737 173114 (chunk23.1) (by decide) (by decide) check24

def roots25 : List ℕ := [1177, 1177, 1177, 1178, 1178, 1178, 1179, 1179, 1179, 1180, 1180, 1180, 1181, 1181, 1181, 1182,
  1182, 1182, 1183, 1183, 1183, 1184, 1184, 1185, 1185, 1185, 1186, 1186, 1186, 1187, 1187, 1187,
  1188, 1188, 1188, 1189, 1189, 1189, 1190, 1190, 1190, 1191, 1191, 1191, 1192, 1192, 1192, 1193,
  1193, 1193, 1194, 1194, 1194, 1195, 1195, 1195, 1196, 1196, 1196, 1197, 1197, 1197, 1198, 1198]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check25 : check (sieve (1600 * 1471 + 1) (1471 * roots25.length)) 173114 roots25 179521 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk25 : Nat.primeCounting (1664 * 1471) = 179521 ∧
    ∀ k, 1600 < k → k ≤ 1664 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 1600 roots25 173114 179521 (chunk24.1) (by decide) (by decide) check25

def roots26 : List ℕ := [1198, 1199, 1199, 1199, 1200, 1200, 1200, 1201, 1201, 1201, 1202, 1202, 1202, 1203, 1203, 1203,
  1204, 1204, 1204, 1205, 1205, 1205, 1206, 1206, 1206, 1207, 1207, 1207, 1208, 1208, 1208, 1209,
  1209, 1209, 1210, 1210, 1210, 1211, 1211, 1211, 1212, 1212, 1212, 1213, 1213, 1213, 1213, 1214,
  1214, 1214, 1215, 1215, 1216, 1216, 1216, 1216, 1217, 1217, 1217, 1218, 1218, 1218, 1219, 1219]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check26 : check (sieve (1664 * 1471 + 1) (1471 * roots26.length)) 179521 roots26 185913 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk26 : Nat.primeCounting (1728 * 1471) = 185913 ∧
    ∀ k, 1664 < k → k ≤ 1728 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 1664 roots26 179521 185913 (chunk25.1) (by decide) (by decide) check26

def roots27 : List ℕ := [1219, 1220, 1220, 1220, 1221, 1221, 1221, 1222, 1222, 1222, 1223, 1223, 1223, 1224, 1224, 1224,
  1225, 1225, 1225, 1226, 1226, 1226, 1227, 1227, 1227, 1228, 1228, 1228, 1229, 1229, 1229, 1230,
  1230, 1230, 1231, 1231, 1231, 1232, 1232, 1232, 1232, 1233, 1233, 1233, 1234, 1234, 1234, 1235,
  1235, 1235, 1236, 1236, 1236, 1237, 1237, 1237, 1238, 1238, 1238, 1239, 1239, 1239, 1240, 1240]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check27 : check (sieve (1728 * 1471 + 1) (1471 * roots27.length)) 185913 roots27 192306 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk27 : Nat.primeCounting (1792 * 1471) = 192306 ∧
    ∀ k, 1728 < k → k ≤ 1792 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 1728 roots27 185913 192306 (chunk26.1) (by decide) (by decide) check27

def roots28 : List ℕ := [1240, 1240, 1241, 1241, 1241, 1242, 1242, 1242, 1243, 1243, 1243, 1244, 1244, 1244, 1245, 1245,
  1245, 1246, 1246, 1246, 1247, 1247, 1247, 1248, 1248, 1248, 1248, 1249, 1249, 1249, 1250, 1250,
  1250, 1251, 1251, 1251, 1252, 1252, 1252, 1253, 1253, 1253, 1254, 1254, 1254, 1255, 1255, 1255,
  1256, 1256, 1256, 1256, 1257, 1257, 1257, 1258, 1258, 1258, 1259, 1259, 1259, 1260, 1260, 1260]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check28 : check (sieve (1792 * 1471 + 1) (1471 * roots28.length)) 192306 roots28 198673 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk28 : Nat.primeCounting (1856 * 1471) = 198673 ∧
    ∀ k, 1792 < k → k ≤ 1856 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 1792 roots28 192306 198673 (chunk27.1) (by decide) (by decide) check28

def roots29 : List ℕ := [1261, 1261, 1261, 1261, 1262, 1262, 1262, 1263, 1263, 1263, 1264, 1264, 1264, 1265, 1265, 1265,
  1265, 1266, 1266, 1266, 1267, 1267, 1267, 1268, 1268, 1268, 1269, 1269, 1269, 1270, 1270, 1270,
  1271, 1271, 1271, 1271, 1272, 1272, 1272, 1273, 1273, 1273, 1274, 1274, 1274, 1274, 1275, 1275,
  1275, 1276, 1276, 1276, 1277, 1277, 1277, 1278, 1278, 1278, 1279, 1279, 1279, 1280, 1280, 1280]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check29 : check (sieve (1856 * 1471 + 1) (1471 * roots29.length)) 198673 roots29 205050 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk29 : Nat.primeCounting (1920 * 1471) = 205050 ∧
    ∀ k, 1856 < k → k ≤ 1920 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 1856 roots29 198673 205050 (chunk28.1) (by decide) (by decide) check29

def roots30 : List ℕ := [1281, 1281, 1281, 1281, 1282, 1282, 1282, 1283, 1283, 1283, 1284, 1284, 1284, 1285, 1285, 1285,
  1286, 1286, 1286, 1286, 1287, 1287, 1287, 1288, 1288, 1288, 1289, 1289, 1289, 1290, 1290, 1290,
  1290, 1291, 1291, 1291, 1292, 1292, 1292, 1293, 1293, 1293, 1293, 1294, 1294, 1294, 1295, 1295,
  1295, 1296, 1296, 1296, 1296, 1297, 1297, 1297, 1298, 1298, 1298, 1299, 1299, 1299, 1299, 1300]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check30 : check (sieve (1920 * 1471 + 1) (1471 * roots30.length)) 205050 roots30 211345 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk30 : Nat.primeCounting (1984 * 1471) = 211345 ∧
    ∀ k, 1920 < k → k ≤ 1984 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 1920 roots30 205050 211345 (chunk29.1) (by decide) (by decide) check30

def roots31 : List ℕ := [1300, 1300, 1301, 1301, 1301, 1302, 1302, 1302, 1303, 1303, 1303, 1303, 1304, 1304, 1304, 1305,
  1305, 1305, 1306, 1306, 1306, 1306, 1307, 1307, 1307, 1308, 1308, 1308, 1309, 1309, 1309, 1309,
  1310, 1310, 1310, 1311, 1311, 1311, 1312, 1312, 1312, 1312, 1313, 1313, 1313, 1314, 1314, 1314,
  1315, 1315, 1315, 1315, 1316, 1316, 1316, 1317, 1317, 1317, 1318, 1318, 1318, 1318, 1319, 1319]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check31 : check (sieve (1984 * 1471 + 1) (1471 * roots31.length)) 211345 roots31 217676 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk31 : Nat.primeCounting (2048 * 1471) = 217676 ∧
    ∀ k, 1984 < k → k ≤ 2048 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 1984 roots31 211345 217676 (chunk30.1) (by decide) (by decide) check31

def roots32 : List ℕ := [1319, 1320, 1320, 1320, 1321, 1321, 1321, 1321, 1322, 1322, 1322, 1323, 1323, 1323, 1324, 1324,
  1324, 1324, 1325, 1325, 1325, 1326, 1326, 1326, 1326, 1327, 1327, 1327, 1328, 1328, 1328, 1329,
  1329, 1329, 1329, 1330, 1330, 1330, 1331, 1331, 1331, 1331, 1332, 1332, 1332, 1333, 1333, 1333,
  1334, 1334, 1334, 1334, 1335, 1335, 1335, 1336, 1336, 1336, 1337, 1337, 1337, 1337, 1338, 1338]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check32 : check (sieve (2048 * 1471 + 1) (1471 * roots32.length)) 217676 roots32 223943 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk32 : Nat.primeCounting (2112 * 1471) = 223943 ∧
    ∀ k, 2048 < k → k ≤ 2112 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 2048 roots32 217676 223943 (chunk31.1) (by decide) (by decide) check32

def roots33 : List ℕ := [1338, 1339, 1339, 1339, 1339, 1340, 1340, 1340, 1341, 1341, 1341, 1342, 1342, 1342, 1342, 1343,
  1343, 1343, 1344, 1344, 1344, 1344, 1345, 1345, 1345, 1346, 1346, 1346, 1346, 1347, 1347, 1347,
  1348, 1348, 1348, 1349, 1349, 1349, 1349, 1350, 1350, 1350, 1351, 1351, 1351, 1352, 1352, 1352,
  1352, 1353, 1353, 1353, 1354, 1354, 1354, 1354, 1355, 1355, 1355, 1356, 1356, 1356, 1356, 1357]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check33 : check (sieve (2112 * 1471 + 1) (1471 * roots33.length)) 223943 roots33 230278 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk33 : Nat.primeCounting (2176 * 1471) = 230278 ∧
    ∀ k, 2112 < k → k ≤ 2176 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 2112 roots33 223943 230278 (chunk32.1) (by decide) (by decide) check33

def roots34 : List ℕ := [1357, 1357, 1358, 1358, 1358, 1359, 1359, 1359, 1359, 1360, 1360, 1360, 1361, 1361, 1361, 1361,
  1362, 1362, 1362, 1363, 1363, 1363, 1363, 1364, 1364, 1364, 1365, 1365, 1365, 1366, 1366, 1366,
  1366, 1367, 1367, 1367, 1367, 1368, 1368, 1368, 1369, 1369, 1369, 1370, 1370, 1370, 1370, 1371,
  1371, 1371, 1372, 1372, 1372, 1372, 1373, 1373, 1373, 1374, 1374, 1374, 1374, 1375, 1375, 1375]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check34 : check (sieve (2176 * 1471 + 1) (1471 * roots34.length)) 230278 roots34 236585 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk34 : Nat.primeCounting (2240 * 1471) = 236585 ∧
    ∀ k, 2176 < k → k ≤ 2240 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 2176 roots34 230278 236585 (chunk33.1) (by decide) (by decide) check34

def roots35 : List ℕ := [1376, 1376, 1376, 1376, 1377, 1377, 1377, 1377, 1378, 1378, 1378, 1379, 1379, 1379, 1379, 1380,
  1380, 1380, 1381, 1381, 1381, 1381, 1382, 1382, 1382, 1383, 1383, 1383, 1383, 1384, 1384, 1384,
  1385, 1385, 1385, 1385, 1386, 1386, 1386, 1387, 1387, 1387, 1387, 1388, 1388, 1388, 1388, 1389,
  1389, 1389, 1390, 1390, 1390, 1390, 1391, 1391, 1391, 1392, 1392, 1392, 1392, 1393, 1393, 1393]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check35 : check (sieve (2240 * 1471 + 1) (1471 * roots35.length)) 236585 roots35 242824 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk35 : Nat.primeCounting (2304 * 1471) = 242824 ∧
    ∀ k, 2240 < k → k ≤ 2304 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 2240 roots35 236585 242824 (chunk34.1) (by decide) (by decide) check35

def roots36 : List ℕ := [1394, 1394, 1394, 1394, 1395, 1395, 1395, 1395, 1396, 1396, 1396, 1397, 1397, 1397, 1398, 1398,
  1398, 1398, 1399, 1399, 1399, 1399, 1400, 1400, 1400, 1401, 1401, 1401, 1401, 1402, 1402, 1402,
  1403, 1403, 1403, 1403, 1404, 1404, 1404, 1405, 1405, 1405, 1405, 1406, 1406, 1406, 1406, 1407,
  1407, 1407, 1408, 1408, 1408, 1408, 1409, 1409, 1409, 1409, 1410, 1410, 1410, 1411, 1411, 1411]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check36 : check (sieve (2304 * 1471 + 1) (1471 * roots36.length)) 242824 roots36 249053 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk36 : Nat.primeCounting (2368 * 1471) = 249053 ∧
    ∀ k, 2304 < k → k ≤ 2368 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 2304 roots36 242824 249053 (chunk35.1) (by decide) (by decide) check36

def roots37 : List ℕ := [1411, 1412, 1412, 1412, 1412, 1413, 1413, 1413, 1413, 1414, 1414, 1414, 1415, 1415, 1415, 1415,
  1416, 1416, 1416, 1417, 1417, 1417, 1417, 1418, 1418, 1418, 1418, 1419, 1419, 1419, 1419, 1420,
  1420, 1420, 1421, 1421, 1421, 1421, 1422, 1422, 1422, 1422, 1423, 1423, 1423, 1424, 1424, 1424,
  1424, 1425, 1425, 1425, 1425, 1426, 1426, 1426, 1427, 1427, 1427, 1427, 1428, 1428, 1428, 1428]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check37 : check (sieve (2368 * 1471 + 1) (1471 * roots37.length)) 249053 roots37 255231 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk37 : Nat.primeCounting (2432 * 1471) = 255231 ∧
    ∀ k, 2368 < k → k ≤ 2432 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 2368 roots37 249053 255231 (chunk36.1) (by decide) (by decide) check37

def roots38 : List ℕ := [1429, 1429, 1429, 1430, 1430, 1430, 1430, 1431, 1431, 1431, 1431, 1432, 1432, 1432, 1433, 1433,
  1433, 1433, 1434, 1434, 1434, 1435, 1435, 1435, 1435, 1436, 1436, 1436, 1436, 1437, 1437, 1437,
  1438, 1438, 1438, 1438, 1439, 1439, 1439, 1439, 1440, 1440, 1440, 1441, 1441, 1441, 1441, 1442,
  1442, 1442, 1442, 1443, 1443, 1443, 1443, 1444, 1444, 1444, 1444, 1445, 1445, 1445, 1446, 1446]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check38 : check (sieve (2432 * 1471 + 1) (1471 * roots38.length)) 255231 roots38 261488 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk38 : Nat.primeCounting (2496 * 1471) = 261488 ∧
    ∀ k, 2432 < k → k ≤ 2496 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 2432 roots38 255231 261488 (chunk37.1) (by decide) (by decide) check38

def roots39 : List ℕ := [1446, 1446, 1447, 1447, 1447, 1448, 1448, 1448, 1448, 1449, 1449, 1449, 1449, 1450, 1450, 1450,
  1450, 1451, 1451, 1451, 1452, 1452, 1452, 1452, 1453, 1453, 1453, 1453, 1454, 1454, 1454, 1455,
  1455, 1455, 1455, 1456, 1456, 1456, 1456, 1457, 1457, 1457, 1458, 1458, 1458, 1458, 1459, 1459,
  1459, 1459, 1460, 1460, 1460, 1460, 1461, 1461, 1461, 1462, 1462, 1462, 1462, 1462, 1463, 1463]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check39 : check (sieve (2496 * 1471 + 1) (1471 * roots39.length)) 261488 roots39 267738 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk39 : Nat.primeCounting (2560 * 1471) = 267738 ∧
    ∀ k, 2496 < k → k ≤ 2560 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 2496 roots39 261488 267738 (chunk38.1) (by decide) (by decide) check39

def roots40 : List ℕ := [1463, 1464, 1464, 1464, 1464, 1465, 1465, 1465, 1465, 1466, 1466, 1466, 1466, 1467, 1467, 1467,
  1467, 1468, 1468, 1468, 1469, 1469, 1469, 1469, 1470, 1470, 1470, 1470, 1471, 1471, 1471, 1471,
  1472, 1472, 1472, 1473, 1473, 1473, 1473, 1474, 1474, 1474, 1474, 1475, 1475, 1475, 1475, 1476,
  1476, 1476, 1477, 1477, 1477, 1477, 1478, 1478, 1478, 1478, 1479, 1479, 1479, 1479, 1480, 1480]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check40 : check (sieve (2560 * 1471 + 1) (1471 * roots40.length)) 267738 roots40 273966 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk40 : Nat.primeCounting (2624 * 1471) = 273966 ∧
    ∀ k, 2560 < k → k ≤ 2624 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 2560 roots40 267738 273966 (chunk39.1) (by decide) (by decide) check40

def roots41 : List ℕ := [1480, 1480, 1481, 1481, 1481, 1482, 1482, 1482, 1482, 1483, 1483, 1483, 1483, 1484, 1484, 1484,
  1484, 1485, 1485, 1485, 1485, 1486, 1486, 1486, 1487, 1487, 1487, 1487, 1488, 1488, 1488, 1488,
  1489, 1489, 1489, 1489, 1490, 1490, 1490, 1490, 1491, 1491, 1491, 1491, 1492, 1492, 1492, 1492,
  1493, 1493, 1493, 1493, 1494, 1494, 1494, 1495, 1495, 1495, 1495, 1496, 1496, 1496, 1496, 1497]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check41 : check (sieve (2624 * 1471 + 1) (1471 * roots41.length)) 273966 roots41 280177 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk41 : Nat.primeCounting (2688 * 1471) = 280177 ∧
    ∀ k, 2624 < k → k ≤ 2688 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 2624 roots41 273966 280177 (chunk40.1) (by decide) (by decide) check41

def roots42 : List ℕ := [1497, 1497, 1497, 1498, 1498, 1498, 1498, 1499, 1499, 1499, 1499, 1500, 1500, 1500, 1500, 1501,
  1501, 1501, 1502, 1502, 1502, 1502, 1502, 1503, 1503, 1503, 1504, 1504, 1504, 1504, 1504, 1505,
  1505, 1505, 1505, 1506, 1506, 1506, 1507, 1507, 1507, 1507, 1508, 1508, 1508, 1508, 1509, 1509,
  1509, 1509, 1510, 1510, 1510, 1510, 1511, 1511, 1511, 1512, 1512, 1512, 1512, 1513, 1513, 1513]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check42 : check (sieve (2688 * 1471 + 1) (1471 * roots42.length)) 280177 roots42 286368 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk42 : Nat.primeCounting (2752 * 1471) = 286368 ∧
    ∀ k, 2688 < k → k ≤ 2752 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 2688 roots42 280177 286368 (chunk41.1) (by decide) (by decide) check42

def roots43 : List ℕ := [1513, 1514, 1514, 1514, 1514, 1515, 1515, 1515, 1515, 1516, 1516, 1516, 1516, 1517, 1517, 1517,
  1517, 1518, 1518, 1518, 1518, 1519, 1519, 1519, 1519, 1520, 1520, 1520, 1520, 1521, 1521, 1521,
  1521, 1522, 1522, 1522, 1522, 1523, 1523, 1523, 1524, 1524, 1524, 1524, 1525, 1525, 1525, 1525,
  1526, 1526, 1526, 1526, 1526, 1527, 1527, 1527, 1527, 1528, 1528, 1528, 1528, 1529, 1529, 1529]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check43 : check (sieve (2752 * 1471 + 1) (1471 * roots43.length)) 286368 roots43 292503 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk43 : Nat.primeCounting (2816 * 1471) = 292503 ∧
    ∀ k, 2752 < k → k ≤ 2816 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 2752 roots43 286368 292503 (chunk42.1) (by decide) (by decide) check43

def roots44 : List ℕ := [1529, 1530, 1530, 1530, 1530, 1531, 1531, 1531, 1531, 1532, 1532, 1532, 1533, 1533, 1533, 1533,
  1534, 1534, 1534, 1534, 1535, 1535, 1535, 1535, 1536, 1536, 1536, 1536, 1537, 1537, 1537, 1537,
  1538, 1538, 1538, 1538, 1539, 1539, 1539, 1539, 1540, 1540, 1540, 1540, 1541, 1541, 1541, 1541,
  1542, 1542, 1542, 1542, 1543, 1543, 1543, 1543, 1544, 1544, 1544, 1544, 1545, 1545, 1545, 1545]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check44 : check (sieve (2816 * 1471 + 1) (1471 * roots44.length)) 292503 roots44 298707 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk44 : Nat.primeCounting (2880 * 1471) = 298707 ∧
    ∀ k, 2816 < k → k ≤ 2880 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 2816 roots44 292503 298707 (chunk43.1) (by decide) (by decide) check44

def roots45 : List ℕ := [1546, 1546, 1546, 1546, 1547, 1547, 1547, 1547, 1548, 1548, 1548, 1548, 1549, 1549, 1549, 1549,
  1550, 1550, 1550, 1550, 1551, 1551, 1551, 1551, 1552, 1552, 1552, 1552, 1553, 1553, 1553, 1553,
  1553, 1554, 1554, 1554, 1554, 1555, 1555, 1555, 1555, 1556, 1556, 1556, 1556, 1557, 1557, 1557,
  1557, 1558, 1558, 1558, 1558, 1559, 1559, 1559, 1559, 1560, 1560, 1560, 1560, 1561, 1561, 1561]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check45 : check (sieve (2880 * 1471 + 1) (1471 * roots45.length)) 298707 roots45 304832 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk45 : Nat.primeCounting (2944 * 1471) = 304832 ∧
    ∀ k, 2880 < k → k ≤ 2944 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 2880 roots45 298707 304832 (chunk44.1) (by decide) (by decide) check45

def roots46 : List ℕ := [1561, 1562, 1562, 1562, 1562, 1563, 1563, 1563, 1563, 1564, 1564, 1564, 1564, 1565, 1565, 1565,
  1565, 1566, 1566, 1566, 1566, 1566, 1567, 1567, 1567, 1567, 1568, 1568, 1568, 1568, 1569, 1569,
  1569, 1569, 1570, 1570, 1570, 1570, 1571, 1571, 1571, 1571, 1572, 1572, 1572, 1572, 1573, 1573,
  1573, 1573, 1574, 1574, 1574, 1574, 1575, 1575, 1575, 1575, 1576, 1576, 1576, 1576, 1577, 1577]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check46 : check (sieve (2944 * 1471 + 1) (1471 * roots46.length)) 304832 roots46 310977 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk46 : Nat.primeCounting (3008 * 1471) = 310977 ∧
    ∀ k, 2944 < k → k ≤ 3008 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 2944 roots46 304832 310977 (chunk45.1) (by decide) (by decide) check46

def roots47 : List ℕ := [1577, 1577, 1578, 1578, 1578, 1578, 1578, 1579, 1579, 1579, 1580, 1580, 1580, 1580, 1581, 1581,
  1581, 1581, 1581, 1582, 1582, 1582, 1582, 1583, 1583, 1583, 1583, 1584, 1584, 1584, 1584, 1585,
  1585, 1585, 1585, 1586, 1586, 1586, 1586, 1587, 1587, 1587, 1587, 1588, 1588, 1588, 1588, 1589,
  1589, 1589, 1589, 1590, 1590, 1590, 1590, 1591, 1591, 1591, 1591, 1591, 1592, 1592, 1592, 1592]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check47 : check (sieve (3008 * 1471 + 1) (1471 * roots47.length)) 310977 roots47 317169 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk47 : Nat.primeCounting (3072 * 1471) = 317169 ∧
    ∀ k, 3008 < k → k ≤ 3072 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 3008 roots47 310977 317169 (chunk46.1) (by decide) (by decide) check47

def roots48 : List ℕ := [1593, 1593, 1593, 1593, 1594, 1594, 1594, 1594, 1595, 1595, 1595, 1595, 1595, 1596, 1596, 1596,
  1596, 1597, 1597, 1597, 1597, 1598, 1598, 1598, 1598, 1599, 1599, 1599, 1599, 1600, 1600, 1600,
  1600, 1601, 1601, 1601, 1601, 1601, 1602, 1602, 1602, 1602, 1603, 1603, 1603, 1603, 1604, 1604,
  1604, 1604, 1605, 1605, 1605, 1605, 1606, 1606, 1606, 1606, 1607, 1607, 1607, 1607, 1608, 1608]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check48 : check (sieve (3072 * 1471 + 1) (1471 * roots48.length)) 317169 roots48 323313 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk48 : Nat.primeCounting (3136 * 1471) = 323313 ∧
    ∀ k, 3072 < k → k ≤ 3136 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 3072 roots48 317169 323313 (chunk47.1) (by decide) (by decide) check48

def roots49 : List ℕ := [1608, 1608, 1608, 1609, 1609, 1609, 1609, 1610, 1610, 1610, 1610, 1611, 1611, 1611, 1611, 1612,
  1612, 1612, 1612, 1612, 1613, 1613, 1613, 1613, 1614, 1614, 1614, 1614, 1615, 1615, 1615, 1615,
  1616, 1616, 1616, 1616, 1616, 1617, 1617, 1617, 1617, 1618, 1618, 1618, 1618, 1619, 1619, 1619,
  1619, 1620, 1620, 1620, 1620, 1621, 1621, 1621, 1621, 1622, 1622, 1622, 1622, 1622, 1623, 1623]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check49 : check (sieve (3136 * 1471 + 1) (1471 * roots49.length)) 323313 roots49 329428 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk49 : Nat.primeCounting (3200 * 1471) = 329428 ∧
    ∀ k, 3136 < k → k ≤ 3200 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 3136 roots49 323313 329428 (chunk48.1) (by decide) (by decide) check49

def roots50 : List ℕ := [1623, 1623, 1624, 1624, 1624, 1624, 1625, 1625, 1625, 1625, 1626, 1626, 1626, 1626, 1626, 1627,
  1627, 1627, 1627, 1628, 1628, 1628, 1628, 1629, 1629, 1629, 1629, 1630, 1630, 1630, 1630, 1630,
  1631, 1631, 1631, 1631, 1632, 1632, 1632, 1632, 1633, 1633, 1633, 1633, 1633, 1634, 1634, 1634,
  1634, 1635, 1635, 1635, 1635, 1636, 1636, 1636, 1636, 1636, 1637, 1637, 1637, 1637, 1638, 1638]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check50 : check (sieve (3200 * 1471 + 1) (1471 * roots50.length)) 329428 roots50 335528 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk50 : Nat.primeCounting (3264 * 1471) = 335528 ∧
    ∀ k, 3200 < k → k ≤ 3264 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 3200 roots50 329428 335528 (chunk49.1) (by decide) (by decide) check50

def roots51 : List ℕ := [1638, 1638, 1639, 1639, 1639, 1639, 1639, 1640, 1640, 1640, 1640, 1641, 1641, 1641, 1641, 1642,
  1642, 1642, 1642, 1642, 1643, 1643, 1643, 1643, 1644, 1644, 1644, 1644, 1645, 1645, 1645, 1645,
  1646, 1646, 1646, 1646, 1646, 1647, 1647, 1647, 1647, 1648, 1648, 1648, 1648, 1649, 1649, 1649,
  1649, 1650, 1650, 1650, 1650, 1650, 1651, 1651, 1651, 1651, 1652, 1652, 1652, 1652, 1653, 1653]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check51 : check (sieve (3264 * 1471 + 1) (1471 * roots51.length)) 335528 roots51 341686 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk51 : Nat.primeCounting (3328 * 1471) = 341686 ∧
    ∀ k, 3264 < k → k ≤ 3328 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 3264 roots51 335528 341686 (chunk50.1) (by decide) (by decide) check51

def roots52 : List ℕ := [1653, 1653, 1654, 1654, 1654, 1654, 1654, 1655, 1655, 1655, 1655, 1656, 1656, 1656, 1656, 1657,
  1657, 1657, 1657, 1657, 1658, 1658, 1658, 1658, 1659, 1659, 1659, 1659, 1660, 1660, 1660, 1660,
  1660, 1661, 1661, 1661, 1661, 1662, 1662, 1662, 1662, 1663, 1663, 1663, 1663, 1663, 1664, 1664,
  1664, 1664, 1665, 1665, 1665, 1665, 1666, 1666, 1666, 1666, 1666, 1667, 1667, 1667, 1667, 1668]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check52 : check (sieve (3328 * 1471 + 1) (1471 * roots52.length)) 341686 roots52 347846 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk52 : Nat.primeCounting (3392 * 1471) = 347846 ∧
    ∀ k, 3328 < k → k ≤ 3392 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 3328 roots52 341686 347846 (chunk51.1) (by decide) (by decide) check52

def roots53 : List ℕ := [1668, 1668, 1668, 1669, 1669, 1669, 1669, 1669, 1670, 1670, 1670, 1670, 1671, 1671, 1671, 1671,
  1671, 1672, 1672, 1672, 1672, 1673, 1673, 1673, 1673, 1674, 1674, 1674, 1674, 1674, 1675, 1675,
  1675, 1675, 1676, 1676, 1676, 1676, 1676, 1677, 1677, 1677, 1677, 1678, 1678, 1678, 1678, 1679,
  1679, 1679, 1679, 1679, 1680, 1680, 1680, 1680, 1681, 1681, 1681, 1681, 1681, 1682, 1682, 1682]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check53 : check (sieve (3392 * 1471 + 1) (1471 * roots53.length)) 347846 roots53 353920 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk53 : Nat.primeCounting (3456 * 1471) = 353920 ∧
    ∀ k, 3392 < k → k ≤ 3456 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 3392 roots53 347846 353920 (chunk52.1) (by decide) (by decide) check53

def roots54 : List ℕ := [1682, 1683, 1683, 1683, 1683, 1684, 1684, 1684, 1684, 1684, 1685, 1685, 1685, 1685, 1686, 1686,
  1686, 1686, 1686, 1687, 1687, 1687, 1687, 1688, 1688, 1688, 1688, 1688, 1689, 1689, 1689, 1689,
  1690, 1690, 1690, 1690, 1691, 1691, 1691, 1691, 1691, 1692, 1692, 1692, 1692, 1693, 1693, 1693,
  1693, 1693, 1694, 1694, 1694, 1694, 1695, 1695, 1695, 1695, 1695, 1696, 1696, 1696, 1696, 1697]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check54 : check (sieve (3456 * 1471 + 1) (1471 * roots54.length)) 353920 roots54 359988 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk54 : Nat.primeCounting (3520 * 1471) = 359988 ∧
    ∀ k, 3456 < k → k ≤ 3520 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 3456 roots54 353920 359988 (chunk53.1) (by decide) (by decide) check54

def roots55 : List ℕ := [1697, 1697, 1697, 1697, 1698, 1698, 1698, 1698, 1699, 1699, 1699, 1699, 1699, 1700, 1700, 1700,
  1700, 1701, 1701, 1701, 1701, 1701, 1702, 1702, 1702, 1702, 1703, 1703, 1703, 1703, 1703, 1704,
  1704, 1704, 1704, 1705, 1705, 1705, 1705, 1705, 1706, 1706, 1706, 1706, 1707, 1707, 1707, 1707,
  1708, 1708, 1708, 1708, 1708, 1709, 1709, 1709, 1709, 1710, 1710, 1710, 1710, 1710, 1711, 1711]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check55 : check (sieve (3520 * 1471 + 1) (1471 * roots55.length)) 359988 roots55 366112 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk55 : Nat.primeCounting (3584 * 1471) = 366112 ∧
    ∀ k, 3520 < k → k ≤ 3584 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 3520 roots55 359988 366112 (chunk54.1) (by decide) (by decide) check55

def roots56 : List ℕ := [1711, 1711, 1712, 1712, 1712, 1712, 1712, 1713, 1713, 1713, 1713, 1714, 1714, 1714, 1714, 1714,
  1715, 1715, 1715, 1715, 1716, 1716, 1716, 1716, 1716, 1717, 1717, 1717, 1717, 1718, 1718, 1718,
  1718, 1718, 1719, 1719, 1719, 1719, 1719, 1720, 1720, 1720, 1720, 1721, 1721, 1721, 1721, 1721,
  1722, 1722, 1722, 1722, 1723, 1723, 1723, 1723, 1723, 1724, 1724, 1724, 1724, 1725, 1725, 1725]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check56 : check (sieve (3584 * 1471 + 1) (1471 * roots56.length)) 366112 roots56 372170 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk56 : Nat.primeCounting (3648 * 1471) = 372170 ∧
    ∀ k, 3584 < k → k ≤ 3648 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 3584 roots56 366112 372170 (chunk55.1) (by decide) (by decide) check56

def roots57 : List ℕ := [1725, 1725, 1726, 1726, 1726, 1726, 1727, 1727, 1727, 1727, 1727, 1728, 1728, 1728, 1728, 1729,
  1729, 1729, 1729, 1729, 1730, 1730, 1730, 1730, 1730, 1731, 1731, 1731, 1731, 1732, 1732, 1732,
  1732, 1732, 1733, 1733, 1733, 1733, 1734, 1734, 1734, 1734, 1734, 1735, 1735, 1735, 1735, 1736,
  1736, 1736, 1736, 1736, 1737, 1737, 1737, 1737, 1737, 1738, 1738, 1738, 1738, 1739, 1739, 1739]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check57 : check (sieve (3648 * 1471 + 1) (1471 * roots57.length)) 372170 roots57 378256 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk57 : Nat.primeCounting (3712 * 1471) = 378256 ∧
    ∀ k, 3648 < k → k ≤ 3712 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 3648 roots57 372170 378256 (chunk56.1) (by decide) (by decide) check57

def roots58 : List ℕ := [1739, 1740, 1740, 1740, 1740, 1740, 1741, 1741, 1741, 1741, 1741, 1742, 1742, 1742, 1742, 1743,
  1743, 1743, 1743, 1743, 1744, 1744, 1744, 1744, 1744, 1745, 1745, 1745, 1745, 1746, 1746, 1746,
  1746, 1746, 1747, 1747, 1747, 1747, 1747, 1748, 1748, 1748, 1748, 1749, 1749, 1749, 1749, 1749,
  1750, 1750, 1750, 1750, 1751, 1751, 1751, 1751, 1751, 1752, 1752, 1752, 1752, 1752, 1753, 1753]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check58 : check (sieve (3712 * 1471 + 1) (1471 * roots58.length)) 378256 roots58 384269 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk58 : Nat.primeCounting (3776 * 1471) = 384269 ∧
    ∀ k, 3712 < k → k ≤ 3776 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 3712 roots58 378256 384269 (chunk57.1) (by decide) (by decide) check58

def roots59 : List ℕ := [1753, 1753, 1753, 1754, 1754, 1754, 1754, 1755, 1755, 1755, 1755, 1755, 1756, 1756, 1756, 1756,
  1756, 1757, 1757, 1757, 1757, 1758, 1758, 1758, 1758, 1758, 1759, 1759, 1759, 1759, 1760, 1760,
  1760, 1760, 1760, 1761, 1761, 1761, 1761, 1761, 1762, 1762, 1762, 1762, 1762, 1763, 1763, 1763,
  1763, 1764, 1764, 1764, 1764, 1764, 1765, 1765, 1765, 1765, 1765, 1766, 1766, 1766, 1766, 1767]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check59 : check (sieve (3776 * 1471 + 1) (1471 * roots59.length)) 384269 roots59 390293 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk59 : Nat.primeCounting (3840 * 1471) = 390293 ∧
    ∀ k, 3776 < k → k ≤ 3840 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 3776 roots59 384269 390293 (chunk58.1) (by decide) (by decide) check59

def roots60 : List ℕ := [1767, 1767, 1767, 1767, 1768, 1768, 1768, 1768, 1768, 1769, 1769, 1769, 1769, 1769, 1770, 1770,
  1770, 1770, 1771, 1771, 1771, 1771, 1771, 1772, 1772, 1772, 1772, 1772, 1773, 1773, 1773, 1773,
  1774, 1774, 1774, 1774, 1774, 1775, 1775, 1775, 1775, 1775, 1776, 1776, 1776, 1776, 1777, 1777,
  1777, 1777, 1777, 1778, 1778, 1778, 1778, 1779, 1779, 1779, 1779, 1779, 1780, 1780, 1780, 1780]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check60 : check (sieve (3840 * 1471 + 1) (1471 * roots60.length)) 390293 roots60 396359 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk60 : Nat.primeCounting (3904 * 1471) = 396359 ∧
    ∀ k, 3840 < k → k ≤ 3904 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 3840 roots60 390293 396359 (chunk59.1) (by decide) (by decide) check60

def roots61 : List ℕ := [1780, 1781, 1781, 1781, 1781, 1781, 1782, 1782, 1782, 1782, 1783, 1783, 1783, 1783, 1783, 1784,
  1784, 1784, 1784, 1784, 1785, 1785, 1785, 1785, 1785, 1786, 1786, 1786, 1786, 1786, 1787, 1787,
  1787, 1787, 1788, 1788, 1788, 1788, 1788, 1789, 1789, 1789, 1789, 1789, 1790, 1790, 1790, 1790,
  1790, 1791, 1791, 1791, 1791, 1792, 1792, 1792, 1792, 1792, 1793, 1793, 1793, 1793, 1793, 1794]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check61 : check (sieve (3904 * 1471 + 1) (1471 * roots61.length)) 396359 roots61 402352 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk61 : Nat.primeCounting (3968 * 1471) = 402352 ∧
    ∀ k, 3904 < k → k ≤ 3968 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 3904 roots61 396359 402352 (chunk60.1) (by decide) (by decide) check61

def roots62 : List ℕ := [1794, 1794, 1794, 1794, 1795, 1795, 1795, 1795, 1796, 1796, 1796, 1796, 1796, 1797, 1797, 1797,
  1797, 1797, 1798, 1798, 1798, 1798, 1798, 1799, 1799, 1799, 1799, 1799, 1800, 1800, 1800, 1800,
  1801, 1801, 1801, 1801, 1801, 1802, 1802, 1802, 1802, 1802, 1803, 1803, 1803, 1803, 1804, 1804,
  1804, 1804, 1804, 1805, 1805, 1805, 1805, 1805, 1806, 1806, 1806, 1806, 1807, 1807, 1807, 1807]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check62 : check (sieve (3968 * 1471 + 1) (1471 * roots62.length)) 402352 roots62 408461 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk62 : Nat.primeCounting (4032 * 1471) = 408461 ∧
    ∀ k, 3968 < k → k ≤ 4032 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 3968 roots62 402352 408461 (chunk61.1) (by decide) (by decide) check62

def roots63 : List ℕ := [1807, 1808, 1808, 1808, 1808, 1808, 1809, 1809, 1809, 1809, 1809, 1810, 1810, 1810, 1810, 1811,
  1811, 1811, 1811, 1811, 1812, 1812, 1812, 1812, 1812, 1813, 1813, 1813, 1813, 1813, 1814, 1814,
  1814, 1814, 1814, 1815, 1815, 1815, 1815, 1815, 1816, 1816, 1816, 1816, 1816, 1817, 1817, 1817,
  1817, 1818, 1818, 1818, 1818, 1818, 1819, 1819, 1819, 1819, 1819, 1820, 1820, 1820, 1820, 1820]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check63 : check (sieve (4032 * 1471 + 1) (1471 * roots63.length)) 408461 roots63 414493 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk63 : Nat.primeCounting (4096 * 1471) = 414493 ∧
    ∀ k, 4032 < k → k ≤ 4096 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 4032 roots63 408461 414493 (chunk62.1) (by decide) (by decide) check63

def roots64 : List ℕ := [1821, 1821, 1821, 1821, 1822, 1822, 1822, 1822, 1822, 1822, 1823, 1823, 1823, 1823, 1824, 1824,
  1824, 1824, 1824, 1825, 1825, 1825, 1825, 1825, 1826, 1826, 1826, 1826, 1826, 1827, 1827, 1827,
  1827, 1827, 1828, 1828, 1828, 1828, 1828, 1829, 1829, 1829, 1829, 1829, 1830, 1830, 1830, 1830,
  1830, 1831, 1831, 1831, 1831, 1832, 1832, 1832, 1832, 1832, 1833, 1833, 1833, 1833, 1833, 1834]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check64 : check (sieve (4096 * 1471 + 1) (1471 * roots64.length)) 414493 roots64 420497 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk64 : Nat.primeCounting (4160 * 1471) = 420497 ∧
    ∀ k, 4096 < k → k ≤ 4160 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 4096 roots64 414493 420497 (chunk63.1) (by decide) (by decide) check64

def roots65 : List ℕ := [1834, 1834, 1834, 1834, 1835, 1835, 1835, 1835, 1835, 1836, 1836, 1836, 1836, 1836, 1837, 1837,
  1837, 1837, 1837, 1838, 1838, 1838, 1838, 1839, 1839, 1839, 1839, 1839, 1840, 1840, 1840, 1840,
  1840, 1841, 1841, 1841, 1841, 1841, 1842, 1842, 1842, 1842, 1842, 1843, 1843, 1843, 1843, 1843,
  1844, 1844, 1844, 1844, 1844, 1845, 1845, 1845, 1845, 1845, 1846, 1846, 1846, 1846, 1846, 1847]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check65 : check (sieve (4160 * 1471 + 1) (1471 * roots65.length)) 420497 roots65 426506 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk65 : Nat.primeCounting (4224 * 1471) = 426506 ∧
    ∀ k, 4160 < k → k ≤ 4224 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 4160 roots65 420497 426506 (chunk64.1) (by decide) (by decide) check65

def roots66 : List ℕ := [1847, 1847, 1847, 1847, 1848, 1848, 1848, 1848, 1848, 1849, 1849, 1849, 1849, 1849, 1850, 1850,
  1850, 1850, 1851, 1851, 1851, 1851, 1851, 1852, 1852, 1852, 1852, 1852, 1853, 1853, 1853, 1853,
  1853, 1854, 1854, 1854, 1854, 1854, 1855, 1855, 1855, 1855, 1855, 1856, 1856, 1856, 1856, 1856,
  1857, 1857, 1857, 1857, 1857, 1858, 1858, 1858, 1858, 1859, 1859, 1859, 1859, 1859, 1860, 1860]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check66 : check (sieve (4224 * 1471 + 1) (1471 * roots66.length)) 426506 roots66 432578 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk66 : Nat.primeCounting (4288 * 1471) = 432578 ∧
    ∀ k, 4224 < k → k ≤ 4288 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 4224 roots66 426506 432578 (chunk65.1) (by decide) (by decide) check66

def roots67 : List ℕ := [1860, 1860, 1860, 1861, 1861, 1861, 1861, 1861, 1862, 1862, 1862, 1862, 1862, 1863, 1863, 1863,
  1863, 1863, 1864, 1864, 1864, 1864, 1864, 1865, 1865, 1865, 1865, 1865, 1866, 1866, 1866, 1866,
  1866, 1867, 1867, 1867, 1867, 1867, 1868, 1868, 1868, 1868, 1868, 1869, 1869, 1869, 1869, 1869,
  1870, 1870, 1870, 1870, 1870, 1871, 1871, 1871, 1871, 1871, 1871, 1872, 1872, 1872, 1872, 1872]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check67 : check (sieve (4288 * 1471 + 1) (1471 * roots67.length)) 432578 roots67 438515 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk67 : Nat.primeCounting (4352 * 1471) = 438515 ∧
    ∀ k, 4288 < k → k ≤ 4352 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 4288 roots67 432578 438515 (chunk66.1) (by decide) (by decide) check67

def roots68 : List ℕ := [1873, 1873, 1873, 1873, 1874, 1874, 1874, 1874, 1874, 1874, 1875, 1875, 1875, 1875, 1876, 1876,
  1876, 1876, 1876, 1876, 1877, 1877, 1877, 1877, 1877, 1878, 1878, 1878, 1878, 1878, 1879, 1879,
  1879, 1879, 1879, 1880, 1880, 1880, 1880, 1880, 1881, 1881, 1881, 1881, 1881, 1882, 1882, 1882,
  1882, 1882, 1883, 1883, 1883, 1883, 1883, 1884, 1884, 1884, 1884, 1884, 1885, 1885, 1885, 1885]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check68 : check (sieve (4352 * 1471 + 1) (1471 * roots68.length)) 438515 roots68 444492 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk68 : Nat.primeCounting (4416 * 1471) = 444492 ∧
    ∀ k, 4352 < k → k ≤ 4416 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 4352 roots68 438515 444492 (chunk67.1) (by decide) (by decide) check68

def roots69 : List ℕ := [1885, 1886, 1886, 1886, 1886, 1886, 1887, 1887, 1887, 1887, 1887, 1888, 1888, 1888, 1888, 1888,
  1889, 1889, 1889, 1889, 1889, 1890, 1890, 1890, 1890, 1890, 1891, 1891, 1891, 1891, 1891, 1892,
  1892, 1892, 1892, 1892, 1893, 1893, 1893, 1893, 1893, 1894, 1894, 1894, 1894, 1894, 1895, 1895,
  1895, 1895, 1895, 1896, 1896, 1896, 1896, 1896, 1897, 1897, 1897, 1897, 1897, 1898, 1898, 1898]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check69 : check (sieve (4416 * 1471 + 1) (1471 * roots69.length)) 444492 roots69 450533 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk69 : Nat.primeCounting (4480 * 1471) = 450533 ∧
    ∀ k, 4416 < k → k ≤ 4480 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 4416 roots69 444492 450533 (chunk68.1) (by decide) (by decide) check69

def roots70 : List ℕ := [1898, 1898, 1899, 1899, 1899, 1899, 1899, 1900, 1900, 1900, 1900, 1900, 1901, 1901, 1901, 1901,
  1901, 1902, 1902, 1902, 1902, 1902, 1903, 1903, 1903, 1903, 1903, 1904, 1904, 1904, 1904, 1904,
  1904, 1905, 1905, 1905, 1905, 1905, 1906, 1906, 1906, 1906, 1906, 1907, 1907, 1907, 1907, 1907,
  1908, 1908, 1908, 1908, 1908, 1909, 1909, 1909, 1909, 1909, 1910, 1910, 1910, 1910, 1910, 1911]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check70 : check (sieve (4480 * 1471 + 1) (1471 * roots70.length)) 450533 roots70 456491 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk70 : Nat.primeCounting (4544 * 1471) = 456491 ∧
    ∀ k, 4480 < k → k ≤ 4544 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 4480 roots70 450533 456491 (chunk69.1) (by decide) (by decide) check70

def roots71 : List ℕ := [1911, 1911, 1911, 1911, 1911, 1912, 1912, 1912, 1912, 1912, 1913, 1913, 1913, 1913, 1913, 1914,
  1914, 1914, 1914, 1914, 1915, 1915, 1915, 1915, 1915, 1916, 1916, 1916, 1916, 1916, 1917, 1917,
  1917, 1917, 1917, 1918, 1918, 1918, 1918, 1918, 1919, 1919, 1919, 1919, 1919, 1920, 1920, 1920,
  1920, 1920, 1921, 1921, 1921, 1921, 1921, 1922, 1922, 1922, 1922, 1922, 1922, 1923, 1923, 1923]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check71 : check (sieve (4544 * 1471 + 1) (1471 * roots71.length)) 456491 roots71 462516 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk71 : Nat.primeCounting (4608 * 1471) = 462516 ∧
    ∀ k, 4544 < k → k ≤ 4608 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 4544 roots71 456491 462516 (chunk70.1) (by decide) (by decide) check71

def roots72 : List ℕ := [1923, 1923, 1924, 1924, 1924, 1924, 1924, 1925, 1925, 1925, 1925, 1925, 1926, 1926, 1926, 1926,
  1926, 1927, 1927, 1927, 1927, 1927, 1928, 1928, 1928, 1928, 1928, 1929, 1929, 1929, 1929, 1929,
  1929, 1930, 1930, 1930, 1930, 1930, 1931, 1931, 1931, 1931, 1931, 1932, 1932, 1932, 1932, 1932,
  1933, 1933, 1933, 1933, 1933, 1934, 1934, 1934, 1934, 1934, 1935, 1935, 1935, 1935, 1935, 1936]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check72 : check (sieve (4608 * 1471 + 1) (1471 * roots72.length)) 462516 roots72 468521 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk72 : Nat.primeCounting (4672 * 1471) = 468521 ∧
    ∀ k, 4608 < k → k ≤ 4672 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 4608 roots72 462516 468521 (chunk71.1) (by decide) (by decide) check72

def roots73 : List ℕ := [1936, 1936, 1936, 1936, 1936, 1937, 1937, 1937, 1937, 1937, 1938, 1938, 1938, 1938, 1938, 1939,
  1939, 1939, 1939, 1939, 1940, 1940, 1940, 1940, 1940, 1941, 1941, 1941, 1941, 1941, 1942, 1942,
  1942, 1942, 1942, 1942, 1943, 1943, 1943, 1943, 1943, 1944, 1944, 1944, 1944, 1944, 1945, 1945,
  1945, 1945, 1945, 1946, 1946, 1946, 1946, 1946, 1947, 1947, 1947, 1947, 1947, 1948, 1948, 1948]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check73 : check (sieve (4672 * 1471 + 1) (1471 * roots73.length)) 468521 roots73 474543 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk73 : Nat.primeCounting (4736 * 1471) = 474543 ∧
    ∀ k, 4672 < k → k ≤ 4736 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 4672 roots73 468521 474543 (chunk72.1) (by decide) (by decide) check73

def roots74 : List ℕ := [1948, 1948, 1948, 1949, 1949, 1949, 1949, 1949, 1950, 1950, 1950, 1950, 1950, 1951, 1951, 1951,
  1951, 1951, 1952, 1952, 1952, 1952, 1952, 1952, 1953, 1953, 1953, 1953, 1953, 1954, 1954, 1954,
  1954, 1954, 1955, 1955, 1955, 1955, 1955, 1956, 1956, 1956, 1956, 1956, 1957, 1957, 1957, 1957,
  1957, 1958, 1958, 1958, 1958, 1958, 1958, 1959, 1959, 1959, 1959, 1959, 1960, 1960, 1960, 1960]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check74 : check (sieve (4736 * 1471 + 1) (1471 * roots74.length)) 474543 roots74 480542 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk74 : Nat.primeCounting (4800 * 1471) = 480542 ∧
    ∀ k, 4736 < k → k ≤ 4800 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 4736 roots74 474543 480542 (chunk73.1) (by decide) (by decide) check74

def roots75 : List ℕ := [1960, 1961, 1961, 1961, 1961, 1961, 1961, 1962, 1962, 1962, 1962, 1962, 1963, 1963, 1963, 1963,
  1963, 1964, 1964, 1964, 1964, 1964, 1965, 1965, 1965, 1965, 1965, 1966, 1966, 1966, 1966, 1966,
  1966, 1967, 1967, 1967, 1967, 1967, 1968, 1968, 1968, 1968, 1968, 1969, 1969, 1969, 1969, 1969,
  1969, 1970, 1970, 1970, 1970, 1970, 1971, 1971, 1971, 1971, 1971, 1972, 1972, 1972, 1972, 1972]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check75 : check (sieve (4800 * 1471 + 1) (1471 * roots75.length)) 480542 roots75 486477 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk75 : Nat.primeCounting (4864 * 1471) = 486477 ∧
    ∀ k, 4800 < k → k ≤ 4864 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 4800 roots75 480542 486477 (chunk74.1) (by decide) (by decide) check75

def roots76 : List ℕ := [1972, 1973, 1973, 1973, 1973, 1973, 1974, 1974, 1974, 1974, 1974, 1975, 1975, 1975, 1975, 1975,
  1975, 1976, 1976, 1976, 1976, 1976, 1977, 1977, 1977, 1977, 1977, 1978, 1978, 1978, 1978, 1978,
  1978, 1979, 1979, 1979, 1979, 1979, 1980, 1980, 1980, 1980, 1980, 1981, 1981, 1981, 1981, 1981,
  1981, 1982, 1982, 1982, 1982, 1982, 1983, 1983, 1983, 1983, 1983, 1984, 1984, 1984, 1984, 1984]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check76 : check (sieve (4864 * 1471 + 1) (1471 * roots76.length)) 486477 roots76 492429 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk76 : Nat.primeCounting (4928 * 1471) = 492429 ∧
    ∀ k, 4864 < k → k ≤ 4928 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 4864 roots76 486477 492429 (chunk75.1) (by decide) (by decide) check76

def roots77 : List ℕ := [1985, 1985, 1985, 1985, 1985, 1985, 1986, 1986, 1986, 1986, 1986, 1987, 1987, 1987, 1987, 1987,
  1988, 1988, 1988, 1988, 1988, 1988, 1989, 1989, 1989, 1989, 1989, 1990, 1990, 1990, 1990, 1990,
  1991, 1991, 1991, 1991, 1991, 1991, 1992, 1992, 1992, 1992, 1992, 1993, 1993, 1993, 1993, 1993,
  1994, 1994, 1994, 1994, 1994, 1994, 1995, 1995, 1995, 1995, 1995, 1996, 1996, 1996, 1996, 1996]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check77 : check (sieve (4928 * 1471 + 1) (1471 * roots77.length)) 492429 roots77 498381 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk77 : Nat.primeCounting (4992 * 1471) = 498381 ∧
    ∀ k, 4928 < k → k ≤ 4992 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 4928 roots77 492429 498381 (chunk76.1) (by decide) (by decide) check77

def roots78 : List ℕ := [1996, 1997, 1997, 1997, 1997, 1997, 1998, 1998, 1998, 1998, 1998, 1998, 1999, 1999, 1999, 1999,
  1999, 2000, 2000, 2000, 2000, 2000, 2001, 2001, 2001, 2001, 2001, 2002, 2002, 2002, 2002, 2002,
  2002, 2003, 2003, 2003, 2003, 2003, 2004, 2004, 2004, 2004, 2004, 2004, 2005, 2005, 2005, 2005,
  2005, 2006, 2006, 2006, 2006, 2006, 2006, 2007, 2007, 2007, 2007, 2007, 2008, 2008, 2008, 2008]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check78 : check (sieve (4992 * 1471 + 1) (1471 * roots78.length)) 498381 roots78 504324 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk78 : Nat.primeCounting (5056 * 1471) = 504324 ∧
    ∀ k, 4992 < k → k ≤ 5056 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 4992 roots78 498381 504324 (chunk77.1) (by decide) (by decide) check78

def roots79 : List ℕ := [2008, 2008, 2009, 2009, 2009, 2009, 2009, 2010, 2010, 2010, 2010, 2010, 2011, 2011, 2011, 2011,
  2011, 2011, 2012, 2012, 2012, 2012, 2012, 2013, 2013, 2013, 2013, 2013, 2013, 2014, 2014, 2014,
  2014, 2014, 2015, 2015, 2015, 2015, 2015, 2015, 2016, 2016, 2016, 2016, 2016, 2017, 2017, 2017,
  2017, 2017, 2017, 2018, 2018, 2018, 2018, 2018, 2019, 2019, 2019, 2019, 2019, 2019, 2020, 2020]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check79 : check (sieve (5056 * 1471 + 1) (1471 * roots79.length)) 504324 roots79 510232 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk79 : Nat.primeCounting (5120 * 1471) = 510232 ∧
    ∀ k, 5056 < k → k ≤ 5120 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 5056 roots79 504324 510232 (chunk78.1) (by decide) (by decide) check79

def roots80 : List ℕ := [2020, 2020, 2020, 2021, 2021, 2021, 2021, 2021, 2022, 2022, 2022, 2022, 2022, 2022, 2023, 2023,
  2023, 2023, 2023, 2024, 2024, 2024, 2024, 2024, 2024, 2025, 2025, 2025, 2025, 2025, 2026, 2026,
  2026, 2026, 2026, 2026, 2027, 2027, 2027, 2027, 2027, 2028, 2028, 2028, 2028, 2028, 2029, 2029,
  2029, 2029, 2029, 2029, 2030, 2030, 2030, 2030, 2030, 2031, 2031, 2031, 2031, 2031, 2031, 2032]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check80 : check (sieve (5120 * 1471 + 1) (1471 * roots80.length)) 510232 roots80 516197 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk80 : Nat.primeCounting (5184 * 1471) = 516197 ∧
    ∀ k, 5120 < k → k ≤ 5184 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 5120 roots80 510232 516197 (chunk79.1) (by decide) (by decide) check80

def roots81 : List ℕ := [2032, 2032, 2032, 2032, 2033, 2033, 2033, 2033, 2033, 2033, 2034, 2034, 2034, 2034, 2034, 2035,
  2035, 2035, 2035, 2035, 2035, 2036, 2036, 2036, 2036, 2036, 2037, 2037, 2037, 2037, 2037, 2037,
  2038, 2038, 2038, 2038, 2038, 2039, 2039, 2039, 2039, 2039, 2039, 2040, 2040, 2040, 2040, 2040,
  2041, 2041, 2041, 2041, 2041, 2042, 2042, 2042, 2042, 2042, 2042, 2043, 2043, 2043, 2043, 2043]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check81 : check (sieve (5184 * 1471 + 1) (1471 * roots81.length)) 516197 roots81 522154 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk81 : Nat.primeCounting (5248 * 1471) = 522154 ∧
    ∀ k, 5184 < k → k ≤ 5248 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 5184 roots81 516197 522154 (chunk80.1) (by decide) (by decide) check81

def roots82 : List ℕ := [2044, 2044, 2044, 2044, 2044, 2044, 2045, 2045, 2045, 2045, 2045, 2045, 2046, 2046, 2046, 2046,
  2046, 2047, 2047, 2047, 2047, 2047, 2047, 2048, 2048, 2048, 2048, 2048, 2049, 2049, 2049, 2049,
  2049, 2049, 2050, 2050, 2050, 2050, 2050, 2050, 2051, 2051, 2051, 2051, 2051, 2052, 2052, 2052,
  2052, 2052, 2052, 2053, 2053, 2053, 2053, 2053, 2054, 2054, 2054, 2054, 2054, 2054, 2055, 2055]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check82 : check (sieve (5248 * 1471 + 1) (1471 * roots82.length)) 522154 roots82 528060 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk82 : Nat.primeCounting (5312 * 1471) = 528060 ∧
    ∀ k, 5248 < k → k ≤ 5312 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 5248 roots82 522154 528060 (chunk81.1) (by decide) (by decide) check82

def roots83 : List ℕ := [2055, 2055, 2055, 2056, 2056, 2056, 2056, 2056, 2056, 2057, 2057, 2057, 2057, 2057, 2058, 2058,
  2058, 2058, 2058, 2058, 2059, 2059, 2059, 2059, 2059, 2060, 2060, 2060, 2060, 2060, 2060, 2061,
  2061, 2061, 2061, 2061, 2062, 2062, 2062, 2062, 2062, 2062, 2063, 2063, 2063, 2063, 2063, 2064,
  2064, 2064, 2064, 2064, 2064, 2065, 2065, 2065, 2065, 2065, 2065, 2066, 2066, 2066, 2066, 2066]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check83 : check (sieve (5312 * 1471 + 1) (1471 * roots83.length)) 528060 roots83 534004 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk83 : Nat.primeCounting (5376 * 1471) = 534004 ∧
    ∀ k, 5312 < k → k ≤ 5376 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 5312 roots83 528060 534004 (chunk82.1) (by decide) (by decide) check83

def roots84 : List ℕ := [2067, 2067, 2067, 2067, 2067, 2067, 2068, 2068, 2068, 2068, 2068, 2069, 2069, 2069, 2069, 2069,
  2069, 2070, 2070, 2070, 2070, 2070, 2071, 2071, 2071, 2071, 2071, 2071, 2072, 2072, 2072, 2072,
  2072, 2072, 2073, 2073, 2073, 2073, 2073, 2074, 2074, 2074, 2074, 2074, 2074, 2075, 2075, 2075,
  2075, 2075, 2075, 2076, 2076, 2076, 2076, 2076, 2077, 2077, 2077, 2077, 2077, 2077, 2078, 2078]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check84 : check (sieve (5376 * 1471 + 1) (1471 * roots84.length)) 534004 roots84 539921 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk84 : Nat.primeCounting (5440 * 1471) = 539921 ∧
    ∀ k, 5376 < k → k ≤ 5440 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 5376 roots84 534004 539921 (chunk83.1) (by decide) (by decide) check84

def roots85 : List ℕ := [2078, 2078, 2078, 2079, 2079, 2079, 2079, 2079, 2079, 2080, 2080, 2080, 2080, 2080, 2080, 2081,
  2081, 2081, 2081, 2081, 2082, 2082, 2082, 2082, 2082, 2082, 2083, 2083, 2083, 2083, 2083, 2083,
  2084, 2084, 2084, 2084, 2084, 2085, 2085, 2085, 2085, 2085, 2085, 2086, 2086, 2086, 2086, 2086,
  2087, 2087, 2087, 2087, 2087, 2087, 2088, 2088, 2088, 2088, 2088, 2088, 2089, 2089, 2089, 2089]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check85 : check (sieve (5440 * 1471 + 1) (1471 * roots85.length)) 539921 roots85 545810 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk85 : Nat.primeCounting (5504 * 1471) = 545810 ∧
    ∀ k, 5440 < k → k ≤ 5504 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 5440 roots85 539921 545810 (chunk84.1) (by decide) (by decide) check85

def roots86 : List ℕ := [2089, 2089, 2090, 2090, 2090, 2090, 2090, 2090, 2091, 2091, 2091, 2091, 2091, 2092, 2092, 2092,
  2092, 2092, 2092, 2093, 2093, 2093, 2093, 2093, 2094, 2094, 2094, 2094, 2094, 2094, 2095, 2095,
  2095, 2095, 2095, 2095, 2096, 2096, 2096, 2096, 2096, 2097, 2097, 2097, 2097, 2097, 2097, 2098,
  2098, 2098, 2098, 2098, 2098, 2099, 2099, 2099, 2099, 2099, 2100, 2100, 2100, 2100, 2100, 2100]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check86 : check (sieve (5504 * 1471 + 1) (1471 * roots86.length)) 545810 roots86 551731 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk86 : Nat.primeCounting (5568 * 1471) = 551731 ∧
    ∀ k, 5504 < k → k ≤ 5568 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 5504 roots86 545810 551731 (chunk85.1) (by decide) (by decide) check86

def roots87 : List ℕ := [2101, 2101, 2101, 2101, 2101, 2101, 2102, 2102, 2102, 2102, 2102, 2103, 2103, 2103, 2103, 2103,
  2103, 2104, 2104, 2104, 2104, 2104, 2104, 2105, 2105, 2105, 2105, 2105, 2106, 2106, 2106, 2106,
  2106, 2106, 2107, 2107, 2107, 2107, 2107, 2107, 2108, 2108, 2108, 2108, 2108, 2108, 2109, 2109,
  2109, 2109, 2109, 2110, 2110, 2110, 2110, 2110, 2110, 2111, 2111, 2111, 2111, 2111, 2111, 2112]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check87 : check (sieve (5568 * 1471 + 1) (1471 * roots87.length)) 551731 roots87 557660 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk87 : Nat.primeCounting (5632 * 1471) = 557660 ∧
    ∀ k, 5568 < k → k ≤ 5632 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 5568 roots87 551731 557660 (chunk86.1) (by decide) (by decide) check87

def roots88 : List ℕ := [2112, 2112, 2112, 2112, 2113, 2113, 2113, 2113, 2113, 2113, 2114, 2114, 2114, 2114, 2114, 2114,
  2115, 2115, 2115, 2115, 2115, 2115, 2116, 2116, 2116, 2116, 2116, 2117, 2117, 2117, 2117, 2117,
  2117, 2118, 2118, 2118, 2118, 2118, 2118, 2119, 2119, 2119, 2119, 2119, 2120, 2120, 2120, 2120,
  2120, 2120, 2121, 2121, 2121, 2121, 2121, 2121, 2122, 2122, 2122, 2122, 2122, 2122, 2123, 2123]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check88 : check (sieve (5632 * 1471 + 1) (1471 * roots88.length)) 557660 roots88 563552 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk88 : Nat.primeCounting (5696 * 1471) = 563552 ∧
    ∀ k, 5632 < k → k ≤ 5696 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 5632 roots88 557660 563552 (chunk87.1) (by decide) (by decide) check88

def roots89 : List ℕ := [2123, 2123, 2123, 2123, 2124, 2124, 2124, 2124, 2124, 2125, 2125, 2125, 2125, 2125, 2125, 2126,
  2126, 2126, 2126, 2126, 2126, 2127, 2127, 2127, 2127, 2127, 2127, 2128, 2128, 2128, 2128, 2128,
  2129, 2129, 2129, 2129, 2129, 2129, 2130, 2130, 2130, 2130, 2130, 2130, 2131, 2131, 2131, 2131,
  2131, 2131, 2132, 2132, 2132, 2132, 2132, 2132, 2133, 2133, 2133, 2133, 2133, 2133, 2134, 2134]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check89 : check (sieve (5696 * 1471 + 1) (1471 * roots89.length)) 563552 roots89 569400 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk89 : Nat.primeCounting (5760 * 1471) = 569400 ∧
    ∀ k, 5696 < k → k ≤ 5760 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 5696 roots89 563552 569400 (chunk88.1) (by decide) (by decide) check89

def roots90 : List ℕ := [2134, 2134, 2134, 2135, 2135, 2135, 2135, 2135, 2135, 2136, 2136, 2136, 2136, 2136, 2136, 2137,
  2137, 2137, 2137, 2137, 2137, 2138, 2138, 2138, 2138, 2138, 2139, 2139, 2139, 2139, 2139, 2139,
  2140, 2140, 2140, 2140, 2140, 2140, 2141, 2141, 2141, 2141, 2141, 2141, 2142, 2142, 2142, 2142,
  2142, 2143, 2143, 2143, 2143, 2143, 2143, 2144, 2144, 2144, 2144, 2144, 2144, 2145, 2145, 2145]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check90 : check (sieve (5760 * 1471 + 1) (1471 * roots90.length)) 569400 roots90 575346 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk90 : Nat.primeCounting (5824 * 1471) = 575346 ∧
    ∀ k, 5760 < k → k ≤ 5824 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 5760 roots90 569400 575346 (chunk89.1) (by decide) (by decide) check90

def roots91 : List ℕ := [2145, 2145, 2145, 2146, 2146, 2146, 2146, 2146, 2147, 2147, 2147, 2147, 2147, 2147, 2148, 2148,
  2148, 2148, 2148, 2148, 2149, 2149, 2149, 2149, 2149, 2149, 2150, 2150, 2150, 2150, 2150, 2150,
  2151, 2151, 2151, 2151, 2151, 2152, 2152, 2152, 2152, 2152, 2152, 2153, 2153, 2153, 2153, 2153,
  2153, 2154, 2154, 2154, 2154, 2154, 2154, 2155, 2155, 2155, 2155, 2155, 2155, 2156, 2156, 2156]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check91 : check (sieve (5824 * 1471 + 1) (1471 * roots91.length)) 575346 roots91 581303 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk91 : Nat.primeCounting (5888 * 1471) = 581303 ∧
    ∀ k, 5824 < k → k ≤ 5888 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 5824 roots91 575346 581303 (chunk90.1) (by decide) (by decide) check91

def roots92 : List ℕ := [2156, 2156, 2156, 2157, 2157, 2157, 2157, 2157, 2157, 2158, 2158, 2158, 2158, 2158, 2158, 2159,
  2159, 2159, 2159, 2159, 2160, 2160, 2160, 2160, 2160, 2160, 2161, 2161, 2161, 2161, 2161, 2161,
  2162, 2162, 2162, 2162, 2162, 2162, 2163, 2163, 2163, 2163, 2163, 2163, 2164, 2164, 2164, 2164,
  2164, 2165, 2165, 2165, 2165, 2165, 2165, 2166, 2166, 2166, 2166, 2166, 2166, 2167, 2167, 2167]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check92 : check (sieve (5888 * 1471 + 1) (1471 * roots92.length)) 581303 roots92 587184 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk92 : Nat.primeCounting (5952 * 1471) = 587184 ∧
    ∀ k, 5888 < k → k ≤ 5952 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 5888 roots92 581303 587184 (chunk91.1) (by decide) (by decide) check92

def roots93 : List ℕ := [2167, 2167, 2167, 2168, 2168, 2168, 2168, 2168, 2168, 2169, 2169, 2169, 2169, 2169, 2169, 2170,
  2170, 2170, 2170, 2170, 2171, 2171, 2171, 2171, 2171, 2171, 2172, 2172, 2172, 2172, 2172, 2172,
  2173, 2173, 2173, 2173, 2173, 2173, 2173, 2174, 2174, 2174, 2174, 2174, 2175, 2175, 2175, 2175,
  2175, 2175, 2176, 2176, 2176, 2176, 2176, 2176, 2177, 2177, 2177, 2177, 2177, 2177, 2178, 2178]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check93 : check (sieve (5952 * 1471 + 1) (1471 * roots93.length)) 587184 roots93 593086 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk93 : Nat.primeCounting (6016 * 1471) = 593086 ∧
    ∀ k, 5952 < k → k ≤ 6016 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 5952 roots93 587184 593086 (chunk92.1) (by decide) (by decide) check93

def roots94 : List ℕ := [2178, 2178, 2178, 2178, 2179, 2179, 2179, 2179, 2179, 2179, 2180, 2180, 2180, 2180, 2180, 2180,
  2181, 2181, 2181, 2181, 2181, 2181, 2182, 2182, 2182, 2182, 2182, 2182, 2183, 2183, 2183, 2183,
  2183, 2183, 2184, 2184, 2184, 2184, 2184, 2184, 2185, 2185, 2185, 2185, 2185, 2185, 2186, 2186,
  2186, 2186, 2186, 2186, 2187, 2187, 2187, 2187, 2187, 2187, 2188, 2188, 2188, 2188, 2188, 2188]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check94 : check (sieve (6016 * 1471 + 1) (1471 * roots94.length)) 593086 roots94 598964 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk94 : Nat.primeCounting (6080 * 1471) = 598964 ∧
    ∀ k, 6016 < k → k ≤ 6080 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 6016 roots94 593086 598964 (chunk93.1) (by decide) (by decide) check94

def roots95 : List ℕ := [2189, 2189, 2189, 2189, 2189, 2190, 2190, 2190, 2190, 2190, 2190, 2190, 2191, 2191, 2191, 2191,
  2191, 2191, 2192, 2192, 2192, 2192, 2192, 2192, 2193, 2193, 2193, 2193, 2193, 2194, 2194, 2194,
  2194, 2194, 2194, 2195, 2195, 2195, 2195, 2195, 2195, 2195, 2196, 2196, 2196, 2196, 2196, 2196,
  2197, 2197, 2197, 2197, 2197, 2197, 2198, 2198, 2198, 2198, 2198, 2198, 2199, 2199, 2199, 2199]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check95 : check (sieve (6080 * 1471 + 1) (1471 * roots95.length)) 598964 roots95 604791 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk95 : Nat.primeCounting (6144 * 1471) = 604791 ∧
    ∀ k, 6080 < k → k ≤ 6144 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 6080 roots95 598964 604791 (chunk94.1) (by decide) (by decide) check95

def roots96 : List ℕ := [2199, 2199, 2200, 2200, 2200, 2200]



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check96 : check (sieve (6144 * 1471 + 1) (1471 * roots96.length)) 604791 roots96 605350 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk96 : Nat.primeCounting (6150 * 1471) = 605350 ∧
    ∀ k, 6144 < k → k ≤ 6150 → ∀ t,
      Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  exact chunk_spec 6144 roots96 604791 605350 (chunk95.1) (by decide) (by decide) check96

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem allNontri (k : ℕ) (hk : 0 < k) (hb : k ≤ 6150) (t : ℕ) :
    Nat.primeCounting (k * 1471) ≠ t * (t + 1) / 2 := by
  by_cases hb0_96 : k ≤ 3136
  ·
    by_cases hb0_48 : k ≤ 1600
    ·
      by_cases hb0_24 : k ≤ 832
      ·
        by_cases hb0_12 : k ≤ 448
        ·
          by_cases hb0_6 : k ≤ 256
          ·
            by_cases hb0_3 : k ≤ 128
            ·
              by_cases hb0_1 : k ≤ 64
              ·
                exact chunk0.2 k (by omega) (by omega) t
              ·
                exact chunk1.2 k (by omega) (by omega) t
            ·
              by_cases hb2_3 : k ≤ 192
              ·
                exact chunk2.2 k (by omega) (by omega) t
              ·
                exact chunk3.2 k (by omega) (by omega) t
          ·
            by_cases hb4_6 : k ≤ 384
            ·
              by_cases hb4_5 : k ≤ 320
              ·
                exact chunk4.2 k (by omega) (by omega) t
              ·
                exact chunk5.2 k (by omega) (by omega) t
            ·
              exact chunk6.2 k (by omega) (by omega) t
        ·
          by_cases hb7_12 : k ≤ 640
          ·
            by_cases hb7_9 : k ≤ 576
            ·
              by_cases hb7_8 : k ≤ 512
              ·
                exact chunk7.2 k (by omega) (by omega) t
              ·
                exact chunk8.2 k (by omega) (by omega) t
            ·
              exact chunk9.2 k (by omega) (by omega) t
          ·
            by_cases hb10_12 : k ≤ 768
            ·
              by_cases hb10_11 : k ≤ 704
              ·
                exact chunk10.2 k (by omega) (by omega) t
              ·
                exact chunk11.2 k (by omega) (by omega) t
            ·
              exact chunk12.2 k (by omega) (by omega) t
      ·
        by_cases hb13_24 : k ≤ 1216
        ·
          by_cases hb13_18 : k ≤ 1024
          ·
            by_cases hb13_15 : k ≤ 960
            ·
              by_cases hb13_14 : k ≤ 896
              ·
                exact chunk13.2 k (by omega) (by omega) t
              ·
                exact chunk14.2 k (by omega) (by omega) t
            ·
              exact chunk15.2 k (by omega) (by omega) t
          ·
            by_cases hb16_18 : k ≤ 1152
            ·
              by_cases hb16_17 : k ≤ 1088
              ·
                exact chunk16.2 k (by omega) (by omega) t
              ·
                exact chunk17.2 k (by omega) (by omega) t
            ·
              exact chunk18.2 k (by omega) (by omega) t
        ·
          by_cases hb19_24 : k ≤ 1408
          ·
            by_cases hb19_21 : k ≤ 1344
            ·
              by_cases hb19_20 : k ≤ 1280
              ·
                exact chunk19.2 k (by omega) (by omega) t
              ·
                exact chunk20.2 k (by omega) (by omega) t
            ·
              exact chunk21.2 k (by omega) (by omega) t
          ·
            by_cases hb22_24 : k ≤ 1536
            ·
              by_cases hb22_23 : k ≤ 1472
              ·
                exact chunk22.2 k (by omega) (by omega) t
              ·
                exact chunk23.2 k (by omega) (by omega) t
            ·
              exact chunk24.2 k (by omega) (by omega) t
    ·
      by_cases hb25_48 : k ≤ 2368
      ·
        by_cases hb25_36 : k ≤ 1984
        ·
          by_cases hb25_30 : k ≤ 1792
          ·
            by_cases hb25_27 : k ≤ 1728
            ·
              by_cases hb25_26 : k ≤ 1664
              ·
                exact chunk25.2 k (by omega) (by omega) t
              ·
                exact chunk26.2 k (by omega) (by omega) t
            ·
              exact chunk27.2 k (by omega) (by omega) t
          ·
            by_cases hb28_30 : k ≤ 1920
            ·
              by_cases hb28_29 : k ≤ 1856
              ·
                exact chunk28.2 k (by omega) (by omega) t
              ·
                exact chunk29.2 k (by omega) (by omega) t
            ·
              exact chunk30.2 k (by omega) (by omega) t
        ·
          by_cases hb31_36 : k ≤ 2176
          ·
            by_cases hb31_33 : k ≤ 2112
            ·
              by_cases hb31_32 : k ≤ 2048
              ·
                exact chunk31.2 k (by omega) (by omega) t
              ·
                exact chunk32.2 k (by omega) (by omega) t
            ·
              exact chunk33.2 k (by omega) (by omega) t
          ·
            by_cases hb34_36 : k ≤ 2304
            ·
              by_cases hb34_35 : k ≤ 2240
              ·
                exact chunk34.2 k (by omega) (by omega) t
              ·
                exact chunk35.2 k (by omega) (by omega) t
            ·
              exact chunk36.2 k (by omega) (by omega) t
      ·
        by_cases hb37_48 : k ≤ 2752
        ·
          by_cases hb37_42 : k ≤ 2560
          ·
            by_cases hb37_39 : k ≤ 2496
            ·
              by_cases hb37_38 : k ≤ 2432
              ·
                exact chunk37.2 k (by omega) (by omega) t
              ·
                exact chunk38.2 k (by omega) (by omega) t
            ·
              exact chunk39.2 k (by omega) (by omega) t
          ·
            by_cases hb40_42 : k ≤ 2688
            ·
              by_cases hb40_41 : k ≤ 2624
              ·
                exact chunk40.2 k (by omega) (by omega) t
              ·
                exact chunk41.2 k (by omega) (by omega) t
            ·
              exact chunk42.2 k (by omega) (by omega) t
        ·
          by_cases hb43_48 : k ≤ 2944
          ·
            by_cases hb43_45 : k ≤ 2880
            ·
              by_cases hb43_44 : k ≤ 2816
              ·
                exact chunk43.2 k (by omega) (by omega) t
              ·
                exact chunk44.2 k (by omega) (by omega) t
            ·
              exact chunk45.2 k (by omega) (by omega) t
          ·
            by_cases hb46_48 : k ≤ 3072
            ·
              by_cases hb46_47 : k ≤ 3008
              ·
                exact chunk46.2 k (by omega) (by omega) t
              ·
                exact chunk47.2 k (by omega) (by omega) t
            ·
              exact chunk48.2 k (by omega) (by omega) t
  ·
    by_cases hb49_96 : k ≤ 4672
    ·
      by_cases hb49_72 : k ≤ 3904
      ·
        by_cases hb49_60 : k ≤ 3520
        ·
          by_cases hb49_54 : k ≤ 3328
          ·
            by_cases hb49_51 : k ≤ 3264
            ·
              by_cases hb49_50 : k ≤ 3200
              ·
                exact chunk49.2 k (by omega) (by omega) t
              ·
                exact chunk50.2 k (by omega) (by omega) t
            ·
              exact chunk51.2 k (by omega) (by omega) t
          ·
            by_cases hb52_54 : k ≤ 3456
            ·
              by_cases hb52_53 : k ≤ 3392
              ·
                exact chunk52.2 k (by omega) (by omega) t
              ·
                exact chunk53.2 k (by omega) (by omega) t
            ·
              exact chunk54.2 k (by omega) (by omega) t
        ·
          by_cases hb55_60 : k ≤ 3712
          ·
            by_cases hb55_57 : k ≤ 3648
            ·
              by_cases hb55_56 : k ≤ 3584
              ·
                exact chunk55.2 k (by omega) (by omega) t
              ·
                exact chunk56.2 k (by omega) (by omega) t
            ·
              exact chunk57.2 k (by omega) (by omega) t
          ·
            by_cases hb58_60 : k ≤ 3840
            ·
              by_cases hb58_59 : k ≤ 3776
              ·
                exact chunk58.2 k (by omega) (by omega) t
              ·
                exact chunk59.2 k (by omega) (by omega) t
            ·
              exact chunk60.2 k (by omega) (by omega) t
      ·
        by_cases hb61_72 : k ≤ 4288
        ·
          by_cases hb61_66 : k ≤ 4096
          ·
            by_cases hb61_63 : k ≤ 4032
            ·
              by_cases hb61_62 : k ≤ 3968
              ·
                exact chunk61.2 k (by omega) (by omega) t
              ·
                exact chunk62.2 k (by omega) (by omega) t
            ·
              exact chunk63.2 k (by omega) (by omega) t
          ·
            by_cases hb64_66 : k ≤ 4224
            ·
              by_cases hb64_65 : k ≤ 4160
              ·
                exact chunk64.2 k (by omega) (by omega) t
              ·
                exact chunk65.2 k (by omega) (by omega) t
            ·
              exact chunk66.2 k (by omega) (by omega) t
        ·
          by_cases hb67_72 : k ≤ 4480
          ·
            by_cases hb67_69 : k ≤ 4416
            ·
              by_cases hb67_68 : k ≤ 4352
              ·
                exact chunk67.2 k (by omega) (by omega) t
              ·
                exact chunk68.2 k (by omega) (by omega) t
            ·
              exact chunk69.2 k (by omega) (by omega) t
          ·
            by_cases hb70_72 : k ≤ 4608
            ·
              by_cases hb70_71 : k ≤ 4544
              ·
                exact chunk70.2 k (by omega) (by omega) t
              ·
                exact chunk71.2 k (by omega) (by omega) t
            ·
              exact chunk72.2 k (by omega) (by omega) t
    ·
      by_cases hb73_96 : k ≤ 5440
      ·
        by_cases hb73_84 : k ≤ 5056
        ·
          by_cases hb73_78 : k ≤ 4864
          ·
            by_cases hb73_75 : k ≤ 4800
            ·
              by_cases hb73_74 : k ≤ 4736
              ·
                exact chunk73.2 k (by omega) (by omega) t
              ·
                exact chunk74.2 k (by omega) (by omega) t
            ·
              exact chunk75.2 k (by omega) (by omega) t
          ·
            by_cases hb76_78 : k ≤ 4992
            ·
              by_cases hb76_77 : k ≤ 4928
              ·
                exact chunk76.2 k (by omega) (by omega) t
              ·
                exact chunk77.2 k (by omega) (by omega) t
            ·
              exact chunk78.2 k (by omega) (by omega) t
        ·
          by_cases hb79_84 : k ≤ 5248
          ·
            by_cases hb79_81 : k ≤ 5184
            ·
              by_cases hb79_80 : k ≤ 5120
              ·
                exact chunk79.2 k (by omega) (by omega) t
              ·
                exact chunk80.2 k (by omega) (by omega) t
            ·
              exact chunk81.2 k (by omega) (by omega) t
          ·
            by_cases hb82_84 : k ≤ 5376
            ·
              by_cases hb82_83 : k ≤ 5312
              ·
                exact chunk82.2 k (by omega) (by omega) t
              ·
                exact chunk83.2 k (by omega) (by omega) t
            ·
              exact chunk84.2 k (by omega) (by omega) t
      ·
        by_cases hb85_96 : k ≤ 5824
        ·
          by_cases hb85_90 : k ≤ 5632
          ·
            by_cases hb85_87 : k ≤ 5568
            ·
              by_cases hb85_86 : k ≤ 5504
              ·
                exact chunk85.2 k (by omega) (by omega) t
              ·
                exact chunk86.2 k (by omega) (by omega) t
            ·
              exact chunk87.2 k (by omega) (by omega) t
          ·
            by_cases hb88_90 : k ≤ 5760
            ·
              by_cases hb88_89 : k ≤ 5696
              ·
                exact chunk88.2 k (by omega) (by omega) t
              ·
                exact chunk89.2 k (by omega) (by omega) t
            ·
              exact chunk90.2 k (by omega) (by omega) t
        ·
          by_cases hb91_96 : k ≤ 6016
          ·
            by_cases hb91_93 : k ≤ 5952
            ·
              by_cases hb91_92 : k ≤ 5888
              ·
                exact chunk91.2 k (by omega) (by omega) t
              ·
                exact chunk92.2 k (by omega) (by omega) t
            ·
              exact chunk93.2 k (by omega) (by omega) t
          ·
            by_cases hb94_96 : k ≤ 6144
            ·
              by_cases hb94_95 : k ≤ 6080
              ·
                exact chunk94.2 k (by omega) (by omega) t
              ·
                exact chunk95.2 k (by omega) (by omega) t
            ·
              exact chunk96.2 k (by omega) (by omega) t

end OMA.A237598Certificate

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a237598.main) := by
  intro h
  obtain ⟨k, hk, hkp, t, ht⟩ := h.2 1471 (by decide)
  have hp := OMA.A237598Certificate.primeBound
  have hb : k ≤ 6150 := by omega
  exact OMA.A237598Certificate.allNontri k hk hb t ht
