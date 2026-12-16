import OMAStatements.S_oeis_a118372

/-!
The counterexample is `2 ^ 888 * 127`. Its proper divisors in Granville's set
sum to the number itself. Half its ordinary divisor sum has the form `b * q * r`
where `b = 64 * 127 ^ 2` and `q` and `r` are successively larger primes.
Reducing the sums of a putative partition modulo each prime forces a partition
of the divisors of `b`, whose total is odd.
-/

namespace OMA.GranvilleCounterexample

open Finset OMA.S_oeis_a118372 ArithmeticFunction

private theorem membership {n : ℕ} (hn : 0 < n) : inS n = decide (sSum n ≤ n) := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => simp [inS, sSum]
    | succ n =>
      rw [inS]
      unfold sSum
      rw [sum_attach (f := fun x : ℕ => if inS x then x else 0)]

private theorem dyadic_sum (a : ℕ) : (∑ j ∈ range a, 2 ^ j) + 1 = 2 ^ a := by
  simpa using geom_sum_mul_add (1 : ℕ) a

private theorem dyadic_member (a : ℕ) : inS (2 ^ a) = true := by
  rw [membership (by positivity), decide_eq_true_eq]
  have h : sSum (2 ^ a) ≤ ∑ d ∈ (2 ^ a).properDivisors, d :=
    sum_le_sum (fun d _ => by split <;> omega)
  have h' : sSum (2 ^ a) ≤ ∑ j ∈ range a, 2 ^ j := by
    simpa [Nat.properDivisors_prime_pow Nat.prime_two] using h
  have := dyadic_sum a
  omega

private theorem mixed_factors {a d : ℕ} (h : d ∣ 2 ^ a * 127) :
    ∃ i ≤ a, d = 2 ^ i ∨ d = 2 ^ i * 127 := by
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hu
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 127)).mp hv with rfl | rfl
  · exact ⟨i, hi, Or.inl (mul_one _)⟩
  · exact ⟨i, hi, Or.inr rfl⟩

private theorem mixed_successor (a : ℕ) :
    (2 ^ (a + 1) * 127).properDivisors =
      insert (2 ^ (a + 1)) (insert (2 ^ a * 127) (2 ^ a * 127).properDivisors) := by
  have pos : 0 < 2 ^ a := by positivity
  have double : 2 ^ (a + 1) * 127 = 2 * (2 ^ a * 127) := by rw [pow_succ]; ring
  have hdvd : 2 ^ a * 127 ∣ 2 ^ (a + 1) * 127 := by rw [double]; exact dvd_mul_left _ _
  have hlt : 2 ^ a * 127 < 2 ^ (a + 1) * 127 := by rw [double]; omega
  ext d
  simp only [mem_insert, Nat.mem_properDivisors]
  constructor
  · rintro ⟨hd, hdlt⟩
    obtain ⟨i, hi, rfl | rfl⟩ := mixed_factors hd
    · by_cases hia : i = a + 1
      · exact Or.inl (hia ▸ rfl)
      · have hi' : i ≤ a := by omega
        have hle := Nat.pow_le_pow_right (by decide : 0 < 2) hi'
        exact Or.inr (Or.inr ⟨(pow_dvd_pow 2 hi').trans (dvd_mul_right _ _), by omega⟩)
    · have hi' : i ≤ a := by
        by_contra! h
        have : i = a + 1 := by omega
        simp [this] at hdlt
      by_cases heq : i = a
      · exact Or.inr (Or.inl (heq ▸ rfl))
      · have hpow := Nat.pow_lt_pow_of_lt (by decide : 1 < 2) (by omega : i < a)
        exact Or.inr (Or.inr ⟨mul_dvd_mul (pow_dvd_pow 2 hi') (dvd_refl 127), by omega⟩)
  · rintro (rfl | rfl | ⟨hd, hl⟩)
    · have hpos : 0 < 2 ^ (a + 1) := by positivity
      exact ⟨dvd_mul_right _ _, by omega⟩
    · exact ⟨hdvd, hlt⟩
    · exact ⟨hd.trans hdvd, hl.trans hlt⟩

private theorem mixed_sum_succ (a : ℕ) :
    sSum (2 ^ (a + 1) * 127) = sSum (2 ^ a * 127) + 2 ^ (a + 1) +
      (if sSum (2 ^ a * 127) ≤ 2 ^ a * 127 then 2 ^ a * 127 else 0) := by
  have hp : 0 < 2 ^ a := by positivity
  have hnot : 2 ^ (a + 1) ∉ insert (2 ^ a * 127) (2 ^ a * 127).properDivisors := by
    have hn : ¬ 2 ^ (a + 1) ∣ 2 ^ a * 127 := by
      rw [pow_succ, Nat.mul_dvd_mul_iff_left hp]
      decide
    simp only [mem_insert, Nat.mem_properDivisors]
    exact fun h => h.elim (fun eq => hn (eq ▸ dvd_refl _)) (fun rest => hn rest.1)
  conv_lhs =>
    unfold sSum
    rw [mixed_successor, sum_insert hnot, sum_insert Nat.self_notMem_properDivisors,
      dyadic_member, if_pos rfl, membership (n := 2 ^ a * 127) (by positivity)]
  simp only [decide_eq_true_eq]
  unfold sSum
  omega

/-- The two entries give the dyadic power and the sum of the selected proper divisors. -/
private def granvilleState : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | a + 1 =>
    let (power, total) := granvilleState a
    (power * 2, total + power * 2 + (if total ≤ power * 127 then power * 127 else 0))

private theorem granvilleState_spec (a : ℕ) :
    granvilleState a = (2 ^ a, sSum (2 ^ a * 127)) := by
  induction a with
  | zero => simp [granvilleState, sSum, (by norm_num : Nat.Prime 127).properDivisors, inS]
  | succ a ih => rw [mixed_sum_succ, granvilleState, ih, pow_succ]

private theorem granville_total (a : ℕ) : sSum (2 ^ a * 127) = (granvilleState a).2 :=
  (congrArg Prod.snd (granvilleState_spec a)).symm

private theorem granville_witness : IsSPerfect (2 ^ 888 * 127) := by
  refine ⟨by positivity, ?_⟩
  exact (granville_total 888).trans (by decide +kernel)

private theorem smallPart {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hsize : sigma 1 n < p) {s : Finset ℕ} (hs : s ⊆ (n * p).divisors) :
    (∑ d ∈ s, d) % p = ∑ d ∈ s ∩ n.divisors, d := by
  have hsmall : (∑ d ∈ s ∩ n.divisors, d) < p := by
    rw [sigma_one_apply] at hsize
    exact lt_of_le_of_lt (sum_le_sum_of_subset (inter_subset_right : s ∩ n.divisors ⊆ _)) hsize
  have hrest : p ∣ ∑ d ∈ s \ (s ∩ n.divisors), d := by
    apply Finset.dvd_sum
    intro d hd
    obtain ⟨hds, hno⟩ := mem_sdiff.mp hd
    by_contra hh
    have hc := (hp.coprime_iff_not_dvd.mpr hh).symm
    have hdvd := hc.dvd_of_dvd_mul_right (Nat.dvd_of_mem_divisors (hs hds))
    exact hno (mem_inter.mpr ⟨hds, Nat.mem_divisors.mpr ⟨hdvd, hn.ne'⟩⟩)
  rw [← sum_sdiff (inter_subset_left : s ∩ n.divisors ⊆ s), Nat.add_mod,
    Nat.mod_eq_zero_of_dvd hrest, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hsmall]

/-- A prime larger than the divisor sum can be removed from a balanced partition. -/
private theorem descend {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hsize : sigma 1 n < p) (h : IsZumkeller (n * p)) : IsZumkeller n := by
  obtain ⟨_, A, hA, hbal⟩ := h
  have hsub : n.divisors ⊆ (n * p).divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans (dvd_mul_right _ _),
      (Nat.mul_pos hn hp.pos).ne'⟩
  refine ⟨hn, A ∩ n.divisors, inter_subset_right, ?_⟩
  have hc : ((n * p).divisors \ A) ∩ n.divisors = n.divisors \ (A ∩ n.divisors) := by
    ext d
    simp only [mem_inter, mem_sdiff]
    exact ⟨fun h => ⟨h.2, fun a => h.1.2 a.1⟩,
      fun h => ⟨⟨hsub h.1, fun a => h.2 ⟨a, h.1⟩⟩, h.1⟩⟩
  have hmod := congrArg (· % p) hbal
  rw [smallPart hn hp hsize hA, smallPart hn hp hsize sdiff_subset, hc] at hmod
  exact hmod

private theorem even_total {n : ℕ} (h : IsZumkeller n) : Even (sigma 1 n) := by
  obtain ⟨_, A, hA, eq⟩ := h
  refine ⟨∑ d ∈ A, d, ?_⟩
  rw [sigma_one_apply, ← sum_sdiff hA, ← eq]

private def modPower (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, e, a, acc =>
    if e = 0 then acc else
      modPower n fuel (e / 2) (a * a % n) (if e % 2 = 0 then acc else acc * a % n)

private theorem modPower_spec (n fuel e a acc : ℕ) (h : e < 2 ^ fuel) :
    (modPower n fuel e a acc : ZMod n) = (acc : ZMod n) * (a : ZMod n) ^ e := by
  induction fuel generalizing e a acc with
  | zero =>
    have : e = 0 := by simpa using h
    simp [modPower, this]
  | succ fuel ih =>
    by_cases he : e = 0
    · simp [modPower, he]
    rw [modPower, if_neg he]
    have hdiv : e / 2 < 2 ^ fuel := by rw [pow_succ] at h; omega
    rw [ih _ _ _ hdiv]
    have hp : (a : ZMod n) ^ e = (a : ZMod n) ^ (e % 2) *
        ((a : ZMod n) * a) ^ (e / 2) := by
      conv_lhs => rw [← Nat.mod_add_div e 2]
      rw [pow_add, pow_mul, pow_two]
    rw [hp]
    split_ifs with hbit
    · simp [hbit, ZMod.natCast_mod]
    · have hb : e % 2 = 1 := by omega
      simp [hb, ZMod.natCast_mod, mul_assoc]

private theorem certifyPrime (n base fuel : ℕ) (factors : List (ℕ × ℕ)) (hn : 1 < n)
    (bound : n < 2 ^ fuel) (product : (factors.map (fun pe => pe.1 ^ pe.2)).prod = n - 1)
    (primes : ∀ pe ∈ factors, Nat.Prime pe.1)
    (whole : modPower n fuel (n - 1) base 1 = 1)
    (proper : ∀ pe ∈ factors, modPower n fuel ((n - 1) / pe.1) base 1 < n ∧
      modPower n fuel ((n - 1) / pe.1) base 1 ≠ 1) : Nat.Prime n := by
  apply lucas_primality n (base : ZMod n)
  · have hh := modPower_spec n fuel (n - 1) base 1 (by omega)
    simpa [whole] using hh.symm
  · intro q hq hd
    rw [← product] at hd
    obtain ⟨pe, hm, hdpe⟩ := hq.prime.exists_mem_multiset_map_dvd
      (s := (factors : Multiset (ℕ × ℕ))) (f := fun pe => pe.1 ^ pe.2) hd
    have hqpe := hq.dvd_of_dvd_pow hdpe
    have heq := (Nat.prime_dvd_prime_iff_eq hq (primes pe hm)).mp hqpe
    subst q
    have hh := modPower_spec n fuel ((n - 1) / pe.1) base 1
      (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
    have hv := proper pe hm
    intro eq
    rw [eq, Nat.cast_one, mul_one] at hh
    have hz : NeZero n := ⟨by omega⟩
    apply hv.2
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hv.1, ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt hn] using congrArg ZMod.val hh

/-- The following Lucas certificates build up the prime factors of the predecessor. -/
private theorem prime1 : Nat.Prime 55619 := by
  apply certifyPrime _ 2 16 [(2, 1), (27809, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime2 : Nat.Prime 62791 := by
  apply certifyPrime _ 3 16 [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (23, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime3 : Nat.Prime 70123 := by
  apply certifyPrime _ 2 17 [(2, 1), (3, 1), (13, 1), (29, 1), (31, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime4 : Nat.Prime 76403 := by
  apply certifyPrime _ 2 17 [(2, 1), (38201, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime5 : Nat.Prime 81173 := by
  apply certifyPrime _ 2 17 [(2, 2), (7, 1), (13, 1), (223, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime6 : Nat.Prime 250027 := by
  apply certifyPrime _ 3 18 [(2, 1), (3, 1), (7, 1), (5953, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime7 : Nat.Prime 345379 := by
  apply certifyPrime _ 12 19 [(2, 1), (3, 1), (11, 1), (5233, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime8 : Nat.Prime 389479 := by
  apply certifyPrime _ 3 19 [(2, 1), (3, 1), (139, 1), (467, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime9 : Nat.Prime 399409 := by
  apply certifyPrime _ 7 19 [(2, 4), (3, 1), (53, 1), (157, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime10 : Nat.Prime 516991 := by
  apply certifyPrime _ 6 19 [(2, 1), (3, 1), (5, 1), (19, 1), (907, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime11 : Nat.Prime 916837 := by
  apply certifyPrime _ 2 20 [(2, 2), (3, 1), (76403, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, prime4, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime12 : Nat.Prime 1181561 := by
  apply certifyPrime _ 3 21 [(2, 3), (5, 1), (109, 1), (271, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime13 : Nat.Prime 1286093 := by
  apply certifyPrime _ 2 21 [(2, 2), (29, 1), (11087, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime14 : Nat.Prime 1381517 := by
  apply certifyPrime _ 2 21 [(2, 2), (345379, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, prime7, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime15 : Nat.Prime 1806023 := by
  apply certifyPrime _ 5 21 [(2, 1), (47, 1), (19213, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime16 : Nat.Prime 2831221 := by
  apply certifyPrime _ 2 22 [(2, 2), (3, 3), (5, 1), (7, 2), (107, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime17 : Nat.Prime 7716559 := by
  apply certifyPrime _ 7 23 [(2, 1), (3, 1), (1286093, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, prime13, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime18 : Nat.Prime 9347497 := by
  apply certifyPrime _ 7 24 [(2, 3), (3, 1), (389479, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, prime8, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime19 : Nat.Prime 15731929 := by
  apply certifyPrime _ 13 24 [(2, 3), (3, 3), (173, 1), (421, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime20 : Nat.Prime 23515589 := by
  apply certifyPrime _ 2 25 [(2, 2), (179, 1), (32843, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime21 : Nat.Prime 57857333 := by
  apply certifyPrime _ 2 26 [(2, 2), (13, 1), (71, 1), (15671, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime22 : Nat.Prime 243629081 := by
  apply certifyPrime _ 3 28 [(2, 3), (5, 1), (97, 1), (62791, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, prime2, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime23 : Nat.Prime 281417441 := by
  apply certifyPrime _ 3 29 [(2, 5), (5, 1), (41, 1), (42899, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime24 : Nat.Prime 2311709441 := by
  apply certifyPrime _ 3 32 [(2, 8), (5, 1), (1806023, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, prime15, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime25 : Nat.Prime 4540852709 := by
  apply certifyPrime _ 2 33 [(2, 2), (7, 1), (7523, 1), (21557, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime26 : Nat.Prime 8840021321 := by
  apply certifyPrime _ 3 34 [(2, 3), (5, 1), (13, 1), (19, 1), (47, 1), (19037, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime27 : Nat.Prime 210839312459 := by
  apply certifyPrime _ 2 38 [(2, 1), (6701, 1), (15731929, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, prime19, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime28 : Nat.Prime 225904387361 := by
  apply certifyPrime _ 6 38 [(2, 5), (5, 1), (2731, 1), (516991, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, prime10, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime29 : Nat.Prime 1557672615361 := by
  apply certifyPrime _ 13 41 [(2, 6), (3, 2), (5, 1), (23, 1), (23515589, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime20, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime30 : Nat.Prime 2711683196987 := by
  apply certifyPrime _ 2 42 [(2, 1), (4159, 1), (4649, 1), (70123, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, prime3, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime31 : Nat.Prime 8011893873443 := by
  apply certifyPrime _ 2 43 [(2, 1), (19, 1), (210839312459, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, prime27, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime32 : Nat.Prime 16023787746887 := by
  apply certifyPrime _ 5 44 [(2, 1), (8011893873443, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, prime31, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime33 : Nat.Prime 23884581944413 := by
  apply certifyPrime _ 2 45 [(2, 2), (3, 2), (7, 1), (41, 1), (2311709441, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime24, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime34 : Nat.Prime 62608626603917 := by
  apply certifyPrime _ 2 46 [(2, 2), (55619, 1), (281417441, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, prime1, prime23, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime35 : Nat.Prime 1912607161030801 := by
  apply certifyPrime _ 31 51 [(2, 4), (3, 4), (5, 2), (13, 1), (4540852709, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime25, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime36 : Nat.Prime 3968706888386089387 := by
  apply certifyPrime _ 2 62 [(2, 1), (3, 1), (59, 1), (28031, 1), (42787, 1), (9347497, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime18, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime37 : Nat.Prime 77818739319245967905537 := by
  apply certifyPrime _ 3 77 [(2, 8), (1381, 1), (81173, 1), (2711683196987, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, prime5, prime30, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime38 : Nat.Prime 307244805508483354719464910869 := by
  apply certifyPrime _ 2 98 [(2, 2), (17, 1), (79, 1), (857, 1), (250027, 1), (1181561, 1), (225904387361, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime6, prime12, prime28, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime39 : Nat.Prime 645689167552035750760037869536229 := by
  apply certifyPrime _ 14 109 [(2, 2), (3, 1), (7, 1), (19, 1), (167, 1), (916837, 1), (1381517, 1), (1912607161030801, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime11, prime14, prime35, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime40 : Nat.Prime 2978159150320720327962566640533683363548121419385905207926479 := by
  apply certifyPrime _ 3 201 [(2, 1), (3, 1), (17, 1), (23, 1), (43, 1), (399409, 1), (2831221, 1), (7716559, 1), (8840021321, 1), (16023787746887, 1), (23884581944413, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime9, prime16, prime17, prime26, prime32, prime33, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime41 : Nat.Prime 17168295686186454154727861699971330861442217470343878295429224437 := by
  apply certifyPrime _ 6 214 [(2, 2), (3, 2), (7, 1), (10099, 1), (57857333, 1), (243629081, 1), (1557672615361, 1), (307244805508483354719464910869, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime21, prime22, prime29, prime38, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem prime42 : Nat.Prime 14613603741768025953117079053662320661135335718834998868479338016547764150172115927652810019487658634151510231637026227413660172243991212993180049807000226808155757 := by
  apply certifyPrime _ 2 543 [(2, 2), (7, 1), (41081, 1), (62608626603917, 1), (3968706888386089387, 1), (2978159150320720327962566640533683363548121419385905207926479, 1), (17168295686186454154727861699971330861442217470343878295429224437, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, prime34, prime36, prime40, prime41, by trivial⟩
  · decide +kernel
  · decide +kernel

private theorem largePrime : Nat.Prime 1504004909926131633188840257128563607541163140104723054723183378190537555932072058265677602337213984792802468007992843498623739068694344880627731976582462714986041644019253711037305513830373917224858668705029882514901678735617 := by
  apply certifyPrime _ 10 749 [(2, 8), (3, 2), (7, 1), (127, 1), (77818739319245967905537, 1), (645689167552035750760037869536229, 1), (14613603741768025953117079053662320661135335718834998868479338016547764150172115927652810019487658634151510231637026227413660172243991212993180049807000226808155757, 1)] (by decide) (by decide +kernel) (by decide +kernel)
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime37, prime39, prime42, by trivial⟩
  · decide +kernel
  · decide +kernel

private abbrev outerPrime : ℕ :=
  1504004909926131633188840257128563607541163140104723054723183378190537555932072058265677602337213984792802468007992843498623739068694344880627731976582462714986041644019253711037305513830373917224858668705029882514901678735617

private theorem outer_prime : Nat.Prime outerPrime := largePrime

private abbrev block : ℕ := 2 ^ 6 * 127 ^ 2

private abbrev middlePrime : ℕ := 2 ^ 127 - 1

private theorem middle_prime : Nat.Prime middlePrime := by
  exact lucas_lehmer_sufficiency 127 (by decide) (by norm_num)

private theorem sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.sum_divisors]

private theorem sigma_block : sigma 1 block = 2064639 := by
  change sigma 1 (2 ^ 6 * 127 ^ 2) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (2 ^ 6) (127 ^ 2)),
      sigma_one_apply_prime_pow Nat.prime_two, sigma_one_apply_prime_pow (by norm_num : Nat.Prime 127)]
  decide +kernel

private theorem half_divisor_sum (a : ℕ) :
    (∑ d ∈ (2 ^ a * 127).divisors, d) / 2 = 64 * (2 ^ (a + 1) - 1) := by
  have hsum : sigma 1 (2 ^ a) = 2 ^ (a + 1) - 1 := by
    rw [sigma_one_apply_prime_pow Nat.prime_two]
    have h := dyadic_sum (a + 1)
    omega
  rw [← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime
    ((by decide : Nat.Coprime 2 127).pow_left a), hsum, sigma_prime (by norm_num : Nat.Prime 127)]
  omega

private theorem output_value :
    (∑ d ∈ (2 ^ 888 * 127).divisors, d) / 2 = block * middlePrime * outerPrime :=
  (half_divisor_sum 888).trans (by decide +kernel)

private theorem unbalanced_of_gaps {b q r s : ℕ} (hb : 0 < b) (hq : q.Prime) (hr : r.Prime)
    (cop : b.Coprime q) (hs : sigma 1 b = s) (first : s < q) (second : s * (q + 1) < r)
    (odd : ¬ Even s) : ¬ IsZumkeller (b * q * r) := by
  intro h
  have total : sigma 1 (b * q) = s * (q + 1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime cop, hs, sigma_prime hq]
  have hpair := descend (Nat.mul_pos hb hq.pos) hr (total.trans_lt second) h
  have hbase := descend hb hq (hs.trans_lt first) hpair
  exact odd (hs ▸ even_total hbase)

private theorem output_unbalanced : ¬ IsZumkeller (block * middlePrime * outerPrime) := by
  have hb : 0 < block := by decide +kernel
  have cop : block.Coprime middlePrime :=
    (middle_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hb (by decide +kernel))).symm
  exact unbalanced_of_gaps hb middle_prime outer_prime cop sigma_block (by decide +kernel)
    (by decide +kernel) (by rintro ⟨t, ht⟩; omega)

end OMA.GranvilleCounterexample

open OMA.GranvilleCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a118372.main) := by
  intro claim
  have h := claim (2 ^ 888 * 127) granville_witness
  rw [output_value] at h
  exact output_unbalanced h
