import OMAStatements.S_oeis_a069852

namespace BalaProof

open Finset OMA.S_oeis_a069852

private abbrev Z := (Int.castRingHom ℚ).range
private theorem cast_mem (t : ℤ) : (t : ℚ) ∈ Z := ⟨t,rfl⟩

private def M (m : ℕ) := ∏ p ∈ (range (m+2)).filter (fun p => p.Prime ∧ p ≠ 5), p

private theorem cop (m : ℕ) : Nat.Coprime 5 (M m) := by
  unfold M
  apply Nat.Coprime.prod_right
  intro p hp
  have h := (mem_filter.mp hp).2
  exact (Nat.coprime_primes (by decide) h.1).mpr (Ne.symm h.2)

private theorem divM {p m : ℕ} (h : p.Prime) (hne : p ≠ 5) (hle : p < m+2) :
    p ∣ M m := dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_range.mpr hle, h, hne⟩)

private theorem scale_even (m j : ℕ) (h : 2*j ≤ m) :
    (5 * (M m : ℚ)) * bernoulli (2*j) ∈ Z := by
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen j
  change (z : ℚ) = _ at hz
  rw [show bernoulli (2*j) = (z : ℚ) - _ from eq_sub_of_add_eq hz.symm, mul_sub, mul_sum]
  apply Z.sub_mem
  · exact_mod_cast cast_mem (5 * (M m : ℤ) * z)
  · apply Z.sum_mem
    intro p hp
    obtain ⟨hr, hprime, _⟩ := mem_filter.mp hp
    have hd : p ∣ 5 * M m := by
      by_cases he : p = 5
      · subst p; exact dvd_mul_right _ _
      · apply dvd_mul_of_dvd_right (divM hprime he (by have := mem_range.mp hr; omega))
    obtain ⟨w, hw⟩ := hd
    have hq : (5 : ℚ) * M m = (p : ℚ) * w := by exact_mod_cast hw
    rw [hq]
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hprime.ne_zero
    convert cast_mem (w : ℤ) using 1
    push_cast
    field_simp

private theorem scaled (m i : ℕ) (hi : 1 ≤ i) (hle : i ≤ m) :
    (M m : ℚ) * 5^(i-1) * bernoulli i ∈ Z := by
  by_cases h1 : i = 1
  · subst i
    obtain ⟨v,hv⟩ := divM (p := 2) (m := m) (by decide) (by decide) (by omega)
    have hq : (M m : ℚ) = 2*v := by exact_mod_cast hv
    rw [hq, bernoulli_one]
    convert cast_mem (-(v : ℤ)) using 1
    push_cast
    norm_num
    ring
  rcases Nat.even_or_odd i with ⟨j,hj⟩ | ho
  · have hx : i=2*j := by omega
    have he := scale_even m j (by omega)
    rw [← hx] at he
    have he' := Z.mul_mem (cast_mem ((5:ℤ)^(i-2))) he
    push_cast at he'
    convert he' using 1
    rw [show i-1=i-2+1 by omega,pow_succ]
    ring
  · simp [bernoulli_eq_zero_of_odd ho (by omega : 1 < i), Z.zero_mem]

private noncomputable def coefZ (m i : ℕ) : ℤ :=
  ((M m : ℚ) * 5^i * bernoulli i * m.choose i).num

private theorem coef_spec (m i : ℕ) (hi : i ≤ m) :
    ((coefZ m i : ℤ) : ℚ) = (M m : ℚ) * 5^i * bernoulli i * m.choose i ∧
    (i ≠ 0 → (5 : ℤ) ∣ coefZ m i) := by
  by_cases h : i = 0
  · subst i; simp [coefZ]
  obtain ⟨v, hv⟩ := scaled m i (by omega) hi
  change (v : ℚ) = _ at hv
  have he : (M m : ℚ)*5^i*bernoulli i*m.choose i =
      ((5 * (v * (m.choose i : ℤ)) : ℤ) : ℚ) := by
    push_cast
    rw [hv, show (5:ℚ)^i = 5^(i-1)*5 by rw [←pow_succ]; congr 1; omega]
    ring
  simp only [coefZ, he, Rat.num_intCast]
  exact ⟨True.intro, fun _ => dvd_mul_right _ _⟩

private noncomputable def W (m u : ℕ) : ℤ := ∑ i ∈ range (m+1), coefZ m i * (u : ℤ)^(m-i)

private theorem evalW (m u : ℕ) :
    ((W m u : ℤ) : ℚ) = (M m : ℚ)*5^m*(Polynomial.bernoulli m).eval ((u : ℚ)/5) := by
  unfold W Polynomial.bernoulli
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial, mul_sum]
  apply sum_congr rfl
  intro i hi
  have h := mem_range_succ_iff.mp hi
  rw [(coef_spec m i h).1, div_pow]
  have hp : (5:ℚ)^m = 5^i * 5^(m-i) := by rw [←pow_add]; congr 1; omega
  rw [hp]
  field_simp

private theorem unitResidue (m : ℕ) : W m 1 ≡ M m [ZMOD 5] := by
  unfold W
  rw [sum_range_succ']
  have hz : ∀ i ∈ range m, (5:ℤ) ∣ coefZ m (i+1) * (1:ℤ)^(m-(i+1)) := by
    intro i hi
    apply dvd_mul_of_dvd_left ((coef_spec m (i+1) (mem_range.mp hi)).2 (by omega))
  have hs := Finset.dvd_sum hz
  simp [coefZ] at hs ⊢
  exact hs

private theorem divisible (n : ℕ) (hn : 1 ≤ n) :
    ((M (2*n+1) : ℕ) : ℤ) ∣ W (2*n+1) 1 := by
  let m := 2*n+1
  let t := Nat.chineseRemainder (cop m) 0 1
  have hd : 5 ∣ t.val := Nat.modEq_zero_iff_dvd.mp t.property.1
  obtain ⟨u, hu⟩ := hd
  have he : 5*u ≡ 1 [MOD M m] := hu ▸ t.property.2
  have hz : (W m (5*u)) ≡ W m 1 [ZMOD M m] := by
    unfold W
    apply Int.ModEq.sum
    intro i hi
    exact ((Int.natCast_modEq_iff.mpr he).pow _).mul_left _
  have hv : (Polynomial.bernoulli m).eval (u : ℚ) =
      ((m : ℤ) * ∑ k ∈ range u, (k : ℤ)^(2*n) : ℤ) := by
    rw [Polynomial.bernoulli_succ_eval, bernoulli_eq_zero_of_odd (by exact ⟨n,by omega⟩) (by omega)]
    push_cast
    simp [m]
  have hw := evalW m (5*u)
  push_cast at hw
  rw [show (5:ℚ)*u/5=u by ring, hv] at hw
  have hw' : W m (5*u) = (M m : ℤ) * (5^m * ((m : ℤ) * ∑ k ∈ range u, (k : ℤ)^(2*n))) := by
    apply Int.cast_injective (α := ℚ)
    rw [hw]
    push_cast
    ring
  exact Int.modEq_zero_iff_dvd.mp (hz.symm.trans (Int.modEq_zero_iff_dvd.mpr ⟨_,hw'⟩))

private theorem w_one (n : ℕ) (hn : 1 ≤ n) :
    (W (2*n+1) 1 : ℚ) = M (2*n+1) * a n := by
  unfold W a
  simp only [Nat.cast_one, one_pow, mul_one, Int.cast_sum]
  rw [sum_range_succ, (coef_spec _ _ le_rfl).1,
    bernoulli_eq_zero_of_odd (show Odd (2*n+1) from ⟨n,by omega⟩) (by omega)]
  simp only [mul_zero, zero_mul, add_zero, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [(coef_spec _ _ (by have := mem_range.mp hi; omega)).1]
  ring

theorem answer (n : ℕ) (hn : 1 ≤ n) :
    a n = (((Polynomial.bernoulli (2*n+1)).eval (1/5 : ℚ)).num : ℚ) := by
  let m := 2*n+1
  obtain ⟨z,hz⟩ := divisible n hn
  change W m 1 = (M m : ℤ)*z at hz
  have hc := cop m
  have hp : Nat.Prime 5 := by decide
  have hnd : ¬ 5 ∣ M m := hp.coprime_iff_not_dvd.mp hc
  have hM : M m ≠ 0 := fun he => hnd (he ▸ dvd_zero _)
  have hu := unitResidue m
  rw [hz] at hu
  have hzc : ¬ (5:ℤ) ∣ z := by
    intro hd
    have h0 : ((M m : ℤ)*z) ≡ 0 [ZMOD 5] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd _)
    have h' := Int.modEq_zero_iff_dvd.mp (hu.symm.trans h0)
    exact hnd (by exact_mod_cast h')
  have hza : ¬ 5 ∣ z.natAbs := by
    intro h
    exact hzc (by simpa using (Int.natAbs_dvd_natAbs.mp (show (5:ℤ).natAbs ∣ z.natAbs from h)))
  have habs : Nat.Coprime z.natAbs (5^m) := ((hp.coprime_iff_not_dvd.mpr hza).symm).pow_right m
  have hnz : (M m : ℚ) ≠ 0 := by exact_mod_cast hM
  have hzq : (W m 1 : ℚ) = (M m : ℚ)*z := by exact_mod_cast hz
  have ha := w_one n hn
  change (W m 1 : ℚ) = (M m : ℚ)*a n at ha
  have haz : a n = (z : ℚ) := mul_left_cancel₀ hnz (ha.symm.trans hzq)
  have hv := evalW m 1
  rw [hzq] at hv
  simp only [Nat.cast_one] at hv
  have hv' : (Polynomial.bernoulli m).eval (1/5 : ℚ) = (z : ℚ) / ((5^m : ℤ) : ℚ) := by
    apply (eq_div_iff (by positivity)).mpr
    push_cast
    apply mul_left_cancel₀ hnz
    linear_combination -hv
  rw [haz]
  change (z : ℚ) = (((Polynomial.bernoulli m).eval (1/5 : ℚ)).num : ℚ)
  rw [hv', Rat.num_div_eq_of_coprime (by positivity) (by simpa using habs)]

end BalaProof

theorem OMA.solution : type_of% @OMA.S_oeis_a069852.main := by
  exact BalaProof.answer
