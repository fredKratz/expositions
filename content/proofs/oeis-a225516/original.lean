import OMAStatements.S_oeis_a225516

/- Problem: Vladimir Shevelev, OEIS A225516 and A225430 (2013).
   Formal statement: @max-otc, lefttosolve2/open-math-agents #60867. -/

open OMA.S_oeis_a225516
namespace A225516Proof
private theorem nines (k : ℕ) : (Nat.digits 10 (10^k - 1)).sum = 9*k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h : 0 < 10^k := by positivity
    rw [pow_succ, show 10^k*10-1 = 9 + 10*(10^k-1) by omega,
        Nat.digits_add _ (by decide) _ _ (by decide) (Or.inl (by decide)), List.sum_cons, ih]
    omega

private theorem squareDigits (k : ℕ) : (Nat.digits 10 ((10^(k+1)-2)^2)).sum = 9*(k+1)+1 := by
  have h : 0 < 10^k := by positivity
  have ht : 4 < 10^(k+1) := by rw [pow_succ]; omega
  have eq : (10^(k+1)-2)^2 = 4 + 10^(k+1)*(10^(k+1)-4) := by
    zify [show 2 ≤ 10^(k+1) by omega, show 4 ≤ 10^(k+1) by omega]; ring
  have hl := Nat.digits_append_zeroes_append_digits (b:=10) (k:=k) (m:=10^(k+1)-4) (n:=4) (by decide) (by omega)
  rw [Nat.digits_of_lt 10 4 (by decide) (by decide)] at hl
  simp only [List.length_singleton, Nat.add_comm 1 k] at hl
  rw [eq, ← hl, List.sum_append, List.sum_append, pow_succ,
    show 10^k*10-4 = 6 + 10*(10^k-1) by omega,
    Nat.digits_add _ (by decide) _ _ (by decide) (Or.inl (by decide)), List.sum_cons, List.sum_cons, nines]
  simp; omega
private theorem realize {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : ∃ m, q m = p := by
  have nd : ¬ 3 ∣ p := fun h => by have := (Nat.dvd_prime hp).mp h; omega
  have he : ∃ e : ℕ, (2^e*p)%9 = 1 := by
    have h : p%9 < 9 := Nat.mod_lt _ (by decide)
    interval_cases v : p%9 <;> first | omega | (first | (use 0; norm_num; omega) | (use 1; norm_num; omega) | (use 2; norm_num; omega) | (use 3; norm_num; omega) | (use 4; norm_num; omega) | (use 5; norm_num; omega))
  obtain ⟨e,he⟩ := he
  have hpos : 0 < 2^e := by positivity
  have hprod : 5 ≤ 2^e*p := by nlinarith
  obtain ⟨k,hk⟩ : ∃ k, 2^e*p = 9*(k+1)+1 := ⟨(2^e*p)/9-1, by omega⟩
  let : Fact p.Prime := ⟨hp⟩
  have hv := padicValNat_mul_pow_left (p:=2) (q:=p) e 1 (by omega)
  simp only [pow_one] at hv
  exact ⟨10^(k+1)-2, by rw [q, squareDigits, ← hk, hv, Nat.mul_div_cancel_left _ hpos]⟩
private theorem lower (m : ℕ) (hp : (q m).Prime) : 5 ≤ q m := by
  let s := (Nat.digits 10 (m^2)).sum
  let v := padicValNat 2 s
  have hfac : q m * 2^v = s := Nat.div_mul_cancel pow_padicValNat_dvd
  have hv : padicValNat 2 (q m) = 0 := by
    change padicValNat 2 (s / 2 ^ padicValNat 2 s) = 0
    rw [padicValNat.div_pow pow_padicValNat_dvd, Nat.sub_self]
  have h2 : q m ≠ 2 := by intro h; rw [h, padicValNat_self] at hv; contradiction
  have h3 : q m ≠ 3 := by
    intro h
    rw [h] at hfac
    have h9 : m^2 % 9 = s%9 := Nat.modEq_digits_sum 9 10 (by decide) _
    have hdiv : 3 ∣ m^2 := by omega
    obtain ⟨b,hb⟩ := Nat.prime_three.dvd_of_dvd_pow hdiv
    have hz : 9 ∣ m^2 := ⟨b^2, by rw [hb]; ring⟩
    have hh : 3 ∣ 2^v := by omega
    exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hh)
  have := hp.two_le
  have hn : q m ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
  omega
private theorem firstPrime {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : ∃ m, isNew m ∧ q m = p := by
  classical
  let h := realize hp h5
  have e := Nat.find_spec h
  exact ⟨Nat.find h, ⟨by rwa [e], fun k hk => by rw [e]; exact Nat.find_min h hk⟩, e⟩

private theorem infinitelyNew : (Set.ofPred isNew).Infinite := by
  intro hf
  obtain ⟨b,hb⟩ := (hf.image q).bddAbove
  obtain ⟨p,hb',hp⟩ := Nat.exists_infinite_primes (b+5)
  obtain ⟨m,hm,eq⟩ := firstPrime hp (by omega : 5 ≤ p)
  have := hb (show p ∈ q '' Set.ofPred isNew from ⟨m,hm,eq⟩)
  omega

theorem result : Set.BijOn a (Set.Ici 1) {p : ℕ | p.Prime ∧ 5 ≤ p} := by
  classical
  have H := Nat.nth_mem_of_infinite infinitelyNew
  refine ⟨fun i _ => ⟨(H (i-1)).1, lower _ (H (i-1)).1⟩, ?_, ?_⟩
  · intro i hi j hj hij
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    let x := Nat.nth isNew (i-1)
    let y := Nat.nth isNew (j-1)
    change q x = q y at hij
    have heq : x = y := by
      rcases lt_trichotomy x y with h|h|h
      · exact False.elim ((H (j-1)).2 x h hij)
      · exact h
      · exact False.elim ((H (i-1)).2 y h hij.symm)
    have := Nat.nth_injective infinitelyNew heq
    omega
  · intro p hp
    obtain ⟨m,hm,eq⟩ := firstPrime hp.1 hp.2
    obtain ⟨i,hi⟩ := Nat.subset_range_nth (show m ∈ Set.ofPred isNew from hm)
    exact ⟨i+1, by simp, by simpa [a, hi] using eq⟩

end A225516Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a225516.main := A225516Proof.result
