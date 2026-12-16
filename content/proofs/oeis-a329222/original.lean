import OMAStatements.S_oeis_a329222

-- The following cyclotomic lemmas are from proofs/mo-383878.lean,
-- which credits PR 3563 by sebastianbachmaier.

open Polynomial

namespace Gera

def maxPF (n : ℕ) : ℕ := n.primeFactors.sup id

lemma maxPF_mem {n : ℕ} (h : 1 < n) : maxPF n ∈ n.primeFactors := by
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 h
  obtain ⟨x, hx, hx'⟩ := Finset.exists_mem_eq_sup n.primeFactors hne id
  rw [maxPF, hx']
  exact hx

lemma prime_maxPF (n : ℕ) (h : 1 < n) : (maxPF n).Prime :=
  (Nat.mem_primeFactors.1 (maxPF_mem h)).1

lemma maxPF_dvd {n : ℕ} (h : 1 < n) : maxPF n ∣ n :=
  (Nat.mem_primeFactors.1 (maxPF_mem h)).2.1

lemma le_maxPF {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) : p ≤ maxPF n :=
  Finset.le_sup (f := id) (Nat.mem_primeFactors.2 ⟨hp, hpn, hn⟩)

lemma P_lemma (a : ℤ) (ha : 2 ≤ |a|) (m q : ℕ) (hm : 0 < m) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqm : q ∣ m) (hqd : (q : ℤ) ∣ eval a (cyclotomic m ℤ)) :
    (∀ t, t.Prime → t ∣ m → t ≤ q) ∧ ¬ ((q : ℤ) ^ 2 ∣ eval a (cyclotomic m ℤ)) := by
  have := Fact.mk hq
  obtain ⟨s, m', hm'q, hmeq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' q hq.one_lt.ne'
  have hm'0 : m' ≠ 0 := by rintro rfl; simp at hmeq; omega
  have : NeZero (m' : ZMod q) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hm'q⟩
  have hroot : IsRoot (cyclotomic (q ^ s * m') (ZMod q)) (a : ZMod q) := by
    rw [IsRoot.def, ← hmeq]
    have := cyclotomic.eval_apply a m (Int.castRingHom (ZMod q))
    simp only [eq_intCast] at this
    rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hqd
  have hprim : IsPrimitiveRoot (a : ZMod q) m' :=
    (isRoot_cyclotomic_prime_pow_mul_iff_of_charP).1 hroot
  have ha0 : (a : ZMod q) ≠ 0 := hprim.ne_zero hm'0
  have hdvd : m' ∣ q - 1 := by
    rw [hprim.eq_orderOf]; exact ZMod.orderOf_dvd_card_sub_one ha0
  have hm'le : m' ≤ q - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) hdvd
  refine ⟨fun t ht htm => ?_, ?_⟩
  · rw [hmeq] at htm
    rcases (Nat.Prime.dvd_mul ht).1 htm with h | h
    · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq ht hq).1 (ht.dvd_of_dvd_pow h))
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm'0) h; omega
  · have hs : s ≠ 0 := by
      rintro rfl; simp at hmeq; exact hm'q (hmeq ▸ hqm)
    have hmd : m = (q ^ (s - 1) * m') * q := by
      rw [hmeq]
      obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
      simp [pow_succ]; ring
    have hdpos : 0 < q ^ (s - 1) * m' := by
      have := hq.pos; positivity
    have hb1 : (q : ℤ) ∣ a ^ (q ^ (s - 1) * m') - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [mul_comm, pow_mul, hprim.pow_eq_one, one_pow, sub_self]
    obtain ⟨c, hc⟩ := hb1
    have hbne : a ^ (q ^ (s - 1) * m') - 1 ≠ 0 := by
      intro h0
      have h2 : |a ^ (q ^ (s - 1) * m')| = |a| ^ (q ^ (s - 1) * m') := abs_pow _ _
      have h3 : (2:ℤ) ≤ |a| ^ (q ^ (s - 1) * m') :=
        le_trans ha (le_self_pow₀ (by linarith) hdpos.ne')
      rw [show a ^ (q ^ (s - 1) * m') = 1 by linarith] at h2
      simp at h2; linarith
    have hdiv : (a ^ (q ^ (s - 1) * m') - 1) * eval a (cyclotomic m ℤ) ∣
        (a ^ (q ^ (s - 1) * m')) ^ q - 1 := by
      have hmem : q ^ (s - 1) * m' ∈ m.properDivisors := by
        rw [Nat.mem_properDivisors]; refine ⟨⟨q, hmd⟩, ?_⟩
        rw [hmd]; have := hq.two_le
        nlinarith
      have := eval_dvd (x := a) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem)
      rw [← pow_mul, ← hmd]
      simpa [eval_mul, eval_sub, eval_pow, eval_X, eval_one] using this
    have hS : eval a (cyclotomic m ℤ) ∣ ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
      have hgeom : (a ^ (q ^ (s - 1) * m')) ^ q - 1 = (a ^ (q ^ (s - 1) * m') - 1) *
          ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
        rw [← geom_sum_mul]; ring
      rw [hgeom] at hdiv
      exact (mul_dvd_mul_iff_left hbne).1 hdiv
    have key := odd_sq_dvd_geom_sum₂_sub (R := ℤ) 1 c (hq.odd_of_ne_two hq2)
    simp only [one_pow, mul_one] at key
    rw [show (1:ℤ) + q * c = a ^ (q ^ (s - 1) * m') by linarith] at key
    intro hsq
    have h3 : (q:ℤ) ^ 2 ∣ (q : ℤ) := by
      have := (dvd_sub (hsq.trans hS) key)
      simpa using this
    have h4 : q ^ 2 ∣ q := by exact_mod_cast h3
    have := Nat.le_of_dvd hq.pos h4
    have := hq.two_le
    nlinarith

lemma le_of_prime_factors (N n e : ℕ) (hN : 1 < N) (hn : 0 < n)
    (h : ∀ q, q.Prime → q ∣ N → q ∣ n ∧ (∀ t, t.Prime → t ∣ n → t ≤ q) ∧ N.factorization q ≤ e) :
    N ≤ (maxPF n) ^ e := by
  obtain ⟨q, hq, hqN⟩ := Nat.exists_prime_and_dvd hN.ne'
  obtain ⟨hqn, hqmax, hqe⟩ := h q hq hqN
  have huniq : ∀ {d : ℕ}, d.Prime → d ∣ N → d = q := by
    intro d hd hdN
    obtain ⟨hdn, hdmax, _⟩ := h d hd hdN
    exact le_antisymm (hqmax _ hd hdn) (hdmax _ hq hqn)
  have hNe := Nat.eq_prime_pow_of_unique_prime_dvd (by omega) huniq
  have hf : N.factorization q = N.primeFactorsList.length := by
    conv_lhs => rw [hNe]
    simp [hq.factorization_pow]
  rw [hNe, ← hf]
  calc q ^ N.factorization q ≤ q ^ e := Nat.pow_le_pow_right hq.pos hqe
    _ ≤ _ := Nat.pow_le_pow_left (le_maxPF hn.ne' hq hqn) e

lemma totient_ge_two (m : ℕ) (hm : 3 ≤ m) : 2 ≤ Nat.totient m := by
  have h1 := Nat.totient_even (by omega : 2 < m)
  have h2 : 0 < Nat.totient m := Nat.totient_pos.2 (by omega)
  obtain ⟨t, ht⟩ := h1
  omega




lemma totient_bigprime (n : ℕ) (hn : 3 ≤ n) : maxPF n < 2 ^ Nat.totient n := by
  let r := maxPF n
  have hr : r.Prime := prime_maxPF n (by omega)
  have hrd : r ∣ n := maxPF_dvd (by omega)
  have hφ : 2 ≤ Nat.totient n := totient_ge_two n hn
  by_cases h2 : r = 2
  · subst r
    have hh : 2^2 ≤ 2 ^ Nat.totient n := Nat.pow_le_pow_right (by omega) hφ
    omega
  · have hr3 : 3 ≤ r := by have := hr.two_le; omega
    have ht : r - 1 ≤ Nat.totient n := by
      have hh := Nat.totient_dvd_of_dvd hrd
      rw [Nat.totient_prime hr] at hh
      exact Nat.le_of_dvd (Nat.totient_pos.2 (by omega)) hh
    have hsmall : r < 2^(r-1) := by
      have hpow : r - 2 < 2 ^ (r-2) := Nat.lt_two_pow_self
      have hid : r - 1 = (r - 2) + 1 := by omega
      rw [hid, pow_succ]
      omega
    exact lt_of_lt_of_le hsmall (Nat.pow_le_pow_right (by omega) ht)

lemma lower (k n : ℕ) (hk : 3 ≤ k) (hn : 3 ≤ n) :
    2 ^ Nat.totient n ≤ (eval (k : ℤ) (cyclotomic n ℤ)).natAbs := by
  have h := sub_one_pow_totient_lt_natAbs_cyclotomic_eval (n := n) (q := k) (by omega) (by omega)
  exact le_trans (Nat.pow_le_pow_left (by omega : 2 ≤ k-1) _) h.le


lemma cyclo_odd (k m : ℕ) (hm : 0 < m) (hpar : Even k ∨ Even m) :
    ¬ (2 : ℤ) ∣ eval (k:ℤ) (cyclotomic (2*(m+1)) ℤ) := by
  have hn : 1 < 2*(m+1) := by omega
  rcases hpar with hk | hmEven
  · have hke : (2:ℤ) ∣ (k:ℤ) := by exact_mod_cast (even_iff_two_dvd.mp hk)
    have h := sub_dvd_eval_sub (k:ℤ) 0 (cyclotomic (2*(m+1)) ℤ)
    rw [← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero ℤ hn] at h
    intro h2
    have hdiff : (2:ℤ) ∣ eval (k:ℤ) (cyclotomic (2*(m+1)) ℤ) - 1 := hke.trans (by simpa using h)
    have := dvd_sub h2 hdiff
    norm_num at this
  · by_cases hk : Even k
    · have hke : (2:ℤ) ∣ (k:ℤ) := by exact_mod_cast (even_iff_two_dvd.mp hk)
      have h := sub_dvd_eval_sub (k:ℤ) 0 (cyclotomic (2*(m+1)) ℤ)
      rw [← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero ℤ hn] at h
      intro h2
      have hdiff : (2:ℤ) ∣ eval (k:ℤ) (cyclotomic (2*(m+1)) ℤ) - 1 := hke.trans (by simpa using h)
      have := dvd_sub h2 hdiff
      norm_num at this
    · have hmod : k % 2 = 1 := by
        have hnEven : ¬ 2 ∣ k := by simpa [even_iff_two_dvd] using hk
        omega
      have hmodm : (m+1) % 2 = 1 := by
        have h2 := even_iff_two_dvd.mp hmEven
        omega
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have : NeZero ((m+1 : ℕ) : ZMod 2) := ⟨by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        omega⟩
      intro h2
      have hroot : IsRoot (cyclotomic (2 ^ 1 * (m+1)) (ZMod 2)) (k : ZMod 2) := by
        rw [IsRoot.def]
        have he := cyclotomic.eval_apply (k:ℤ) (2*(m+1)) (Int.castRingHom (ZMod 2))
        simp only [eq_intCast, Int.cast_natCast] at he
        simp only [pow_one]
        rw [he, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact h2
      have hp : IsPrimitiveRoot (k : ZMod 2) (m+1) :=
        (isRoot_cyclotomic_prime_pow_mul_iff_of_charP).1 hroot
      have hkone : (k : ZMod 2) = 1 := by
        rw [← ZMod.natCast_mod k 2, hmod]
        simp
      rw [hkone] at hp
      have ht := hp.eq_orderOf
      simp at ht
      omega


theorem primitive (k m : ℕ) (hk : 2 < k) (hm : 0 < m) (hpar : Even k ∨ Even m) :
    ∃ q : ℕ, q.Prime ∧ orderOf (k : ZMod q) = 2*(m+1) := by
  let n := 2*(m+1)
  have hn : 3 ≤ n := by dsimp [n]; omega
  let N := (eval (k:ℤ) (cyclotomic n ℤ)).natAbs
  have hlower : 2 ^ Nat.totient n ≤ N := lower k n (by omega) hn
  have ht : 2 ≤ Nat.totient n := totient_ge_two n hn
  have hN1 : 1 < N := by
    have hpow : 2^2 ≤ 2 ^ Nat.totient n := Nat.pow_le_pow_right (by omega) ht
    omega
  have hodd : ¬ (2 : ℤ) ∣ eval (k:ℤ) (cyclotomic n ℤ) := cyclo_odd k m hm hpar
  by_contra hcon
  push Not at hcon
  have hall : ∀ q, q.Prime → q ∣ N → q ∣ n := by
    intro q hq hqN
    by_contra hqn
    apply hcon q hq
    have : Fact q.Prime := Fact.mk hq
    have : NeZero (n : ZMod q) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hqn⟩
    have hroot : IsRoot (cyclotomic n (ZMod q)) (k : ZMod q) := by
      rw [IsRoot.def]
      have h := cyclotomic.eval_apply (k:ℤ) n (Int.castRingHom (ZMod q))
      simp only [eq_intCast, Int.cast_natCast] at h
      rw [h, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.natCast_dvd.2 hqN
    exact ((isRoot_cyclotomic_iff).1 hroot).eq_orderOf.symm
  have hP : ∀ q, q.Prime → q ∣ N → q ∣ n ∧
      (∀ t, t.Prime → t ∣ n → t ≤ q) ∧ N.factorization q ≤ 1 := by
    intro q hq hqN
    have hqn := hall q hq hqN
    have hqΦ : (q:ℤ) ∣ eval (k:ℤ) (cyclotomic n ℤ) := Int.natCast_dvd.2 hqN
    have hq2 : q ≠ 2 := by rintro rfl; exact hodd (by exact_mod_cast hqΦ)
    have hka : (2:ℤ) ≤ |(k:ℤ)| := by exact_mod_cast (show 2 ≤ k by omega)
    obtain ⟨h1, h2⟩ := P_lemma k hka n q (by omega) hq hq2 hqn hqΦ
    refine ⟨hqn, h1, ?_⟩
    by_contra hf
    push Not at hf
    apply h2
    have : q ^ 2 ∣ N := (hq.pow_dvd_iff_le_factorization (by omega)).2 hf
    exact Int.natCast_dvd.2 (by exact_mod_cast this)
  have hle : N ≤ maxPF n := by
    simpa using le_of_prime_factors N n 1 hN1 (by omega) hP
  have hgt := totient_bigprime n hn
  omega

end Gera

namespace Gera

private lemma odd_lift (k e d t : ℕ) (h : d ∣ k^e+1) :
    d ∣ k^(e*(2*t+1))+1 := by
  have ha := (ZMod.natCast_eq_zero_iff _ _).2 h
  push_cast at ha
  have hn : (k : ZMod d)^e = -1 := by linear_combination ha
  apply (ZMod.natCast_eq_zero_iff _ _).1
  push_cast
  rw [pow_mul,hn,pow_succ,pow_mul]
  norm_num

private lemma larger (k m : ℕ) (hm : 0 < m)
    (par : Even k ∨ Even m) (hmk : m ∣ k^(m+1)+1)
    (prim : ∃ q : ℕ, q.Prime ∧ orderOf (k : ZMod q) = 2*(m+1)) :
    ∃ v : ℕ, m < v ∧ (Even k ∨ Even v) ∧ v ∣ k^(v+1)+1 := by
  obtain ⟨q,hq,ho⟩ := prim
  let _ : Fact q.Prime := ⟨hq⟩
  have hfull : (k : ZMod q)^(2*(m+1))=1 := by rw [←ho]; exact pow_orderOf_eq_one _
  have hnz : (k : ZMod q)≠0 := by
    intro hz
    rw [hz,zero_pow (by omega)] at hfull
    exact zero_ne_one hfull
  have hd := ZMod.orderOf_dvd_card_sub_one hnz
  rw [ho] at hd
  have hm_lt : m<q := by have := Nat.le_of_dvd (show 0<q-1 by have := hq.two_le; omega) hd; omega
  have hhalf : (k : ZMod q)^(m+1)≠1 := by
    intro he
    have hh := orderOf_dvd_of_pow_eq_one he
    rw [ho] at hh
    have := Nat.le_of_dvd (Nat.succ_pos m) hh
    omega
  have hminus : (k : ZMod q)^(m+1) = -1 := by
    have hp : ((k : ZMod q)^(m+1))^2 = 1 := by rwa [←pow_mul,Nat.mul_comm (m+1) 2]
    exact (sq_eq_one_iff.mp hp).resolve_left hhalf
  have hqk : q ∣ k^(m+1)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    push_cast
    rw [hminus,neg_add_cancel]
  obtain ⟨b,hb⟩ := hd
  have hqeq : q=2*(m+1)*b+1 := by have := hq.two_le; omega
  have he : m*q+1=(m+1)*(2*(m*b)+1) := by rw [hqeq]; ring
  have cop : Nat.Coprime m q :=
    (hq.coprime_iff_not_dvd.mpr (fun h => (Nat.le_of_dvd hm h).not_gt hm_lt)).symm
  refine ⟨m*q,?_,par.imp_right (fun h => h.mul_right q),?_⟩
  · have := hq.one_lt
    nlinarith
  · rw [he]
    exact cop.mul_dvd_of_dvd_of_dvd (odd_lift _ _ _ _ hmk) (odd_lift _ _ _ _ hqk)

private theorem infinite_solutions
    (prim : ∀ (k m : ℕ), (2 < k) → (0 < m) → (Even k ∨ Even m) →
      ∃ q : ℕ, q.Prime ∧ orderOf (k : ZMod q) = 2*(m+1))
    (k : ℕ) (hk : 2 < k) : Set.Infinite {m : ℕ | 0 < m ∧ m ∣ k^(m+1)+1} := by
  let S : Set ℕ := {m | 0 < m ∧ (Even k ∨ Even m) ∧ m ∣ k^(m+1)+1}
  have hsub : S ⊆ {m : ℕ | 0 < m ∧ m ∣ k^(m+1)+1} := fun _ h => ⟨h.1,h.2.2⟩
  apply Set.Infinite.mono hsub
  intro hf
  have hex : S.Nonempty := by
    rcases Nat.even_or_odd k with h|h
    · exact ⟨1,by decide,Or.inl h,one_dvd _⟩
    · refine ⟨2,by decide,Or.inr (by decide),?_⟩
      exact even_iff_two_dvd.mp ((h.pow (n:=3)).add_one)
  obtain ⟨m,hm,hmax⟩ := Set.exists_max_image S id hf hex
  obtain ⟨v,hv,hpar,hd⟩ := larger k m hm.1 hm.2.1 hm.2.2 (prim k m hk hm.1 hm.2.1)
  exact (hmax v ⟨by omega,hpar,hd⟩).not_gt hv

end Gera

namespace Gera

private lemma primitive_two (m : ℕ) (hm : 5 ≤ m) (ho : Odd m) :
    ∃ q : ℕ, q.Prime ∧ orderOf (2 : ZMod q) = 2*(m+1) := by
  obtain ⟨j, hj⟩ := ho
  have hjpos : 0 < j := by omega
  obtain ⟨q, hq, hord⟩ := primitive 4 j (by decide) hjpos (Or.inl (by decide))
  have heq : m+1 = 2*(j+1) := by omega
  rw [← heq] at hord
  norm_num only [Nat.cast_ofNat] at hord
  have hpow : (2 : ZMod q)^2 = (4 : ZMod q) := by norm_num
  have hdiv : m+1 ∣ orderOf (2 : ZMod q) := by
    rw [← hord, ← hpow]
    exact orderOf_pow_dvd 2
  have heven : 2 ∣ orderOf (2 : ZMod q) := by
    apply dvd_trans _ hdiv
    omega
  have hcalc := orderOf_pow_of_dvd (x := (2 : ZMod q)) (by decide : 2 ≠ 0) heven
  rw [hpow, hord] at hcalc
  obtain ⟨t, ht⟩ := heven
  refine ⟨q, hq, ?_⟩
  omega

private theorem infinite_two : Set.Infinite {m : ℕ | 0 < m ∧ m ∣ 2^(m+1)+1} := by
  let S : Set ℕ := {m | 5 ≤ m ∧ Odd m ∧ m ∣ 2^(m+1)+1}
  have hsub : S ⊆ {m : ℕ | 0 < m ∧ m ∣ 2^(m+1)+1} := by
    intro m h
    change 5 ≤ m ∧ Odd m ∧ m ∣ 2^(m+1)+1 at h
    exact ⟨by omega,h.2.2⟩
  apply Set.Infinite.mono hsub
  intro hf
  have hex : S.Nonempty := by
    refine ⟨5, by decide, by decide, ?_⟩
    norm_num
  obtain ⟨m,hm,hmax⟩ := Set.exists_max_image S id hf hex
  change 5 ≤ m ∧ Odd m ∧ m ∣ 2^(m+1)+1 at hm
  obtain ⟨v,hv,_,hd⟩ := larger 2 m (by omega) (Or.inl (by decide)) hm.2.2
    (primitive_two m hm.1 hm.2.1)
  have hvodd : Odd v := by
    have hodd : Odd (2^(v+1)+1) := by
      have he : Even (2^(v+1)) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
      exact he.add_one
    exact hodd.of_dvd_nat hd
  exact (hmax v ⟨by omega,hvodd,hd⟩).not_gt hv

end Gera

theorem OMA.solution : type_of% @OMA.S_oeis_a329222.main := by
  intro k hk
  by_cases h : k = 2
  · subst k
    exact Gera.infinite_two
  · exact Gera.infinite_solutions Gera.primitive k (by omega)
