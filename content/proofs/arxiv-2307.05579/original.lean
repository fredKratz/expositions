import OMAStatements.S_arxiv_2307_05579

namespace Proof_S_arxiv_2307_05579

abbrev K := GaloisField 2 23

noncomputable instance finK : Fintype K := Fintype.ofFinite K

open Classical

instance factP : Fact (Nat.Prime 178481) := ⟨by norm_num⟩

theorem cardK : Nat.card K = 2 ^ 23 := GaloisField.card 2 23 (by norm_num)

theorem fcardK : Fintype.card K = 2 ^ 23 := by rw [← Nat.card_eq_fintype_card, cardK]

theorem pow23 (v : K) : v ^ (2 ^ 23) = v := by
  have := FiniteField.pow_card v
  rwa [fcardK] at this

theorem pow23q (v : K) (q : ℕ) : v ^ (2 ^ (23 * q)) = v := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, pow23]

theorem powmod (v : K) (j : ℕ) : v ^ (2 ^ j) = v ^ (2 ^ (j % 23)) := by
  conv_lhs => rw [← Nat.div_add_mod j 23, pow_add, pow_mul, pow23q]

theorem two_zero : (2 : K) = 0 := CharTwo.two_eq_zero

theorem frob_add (x y : K) (n : ℕ) : (x + y) ^ (2 ^ n) = x ^ (2 ^ n) + y ^ (2 ^ n) :=
  add_pow_char_pow x y 2 n

theorem frob_sub (x y : K) (n : ℕ) : (x - y) ^ (2 ^ n) = x ^ (2 ^ n) - y ^ (2 ^ n) :=
  sub_pow_char_pow x y n

theorem cardUnitsK : Nat.card Kˣ = 2 ^ 23 - 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_units, fcardK]

theorem exists_zeta : ∃ z : Kˣ, orderOf z = 178481 := by
  apply exists_prime_orderOf_dvd_card'
  rw [cardUnitsK]; norm_num

noncomputable def zu : Kˣ := exists_zeta.choose
theorem zu_order : orderOf zu = 178481 := exists_zeta.choose_spec
noncomputable def ζ : K := (zu : K)
theorem zeta_order : orderOf ζ = 178481 := by
  unfold ζ; rw [orderOf_units, zu_order]
theorem zeta_ne_zero : ζ ≠ 0 := Units.ne_zero zu
theorem zeta_pow_eq_one_iff (n : ℕ) : ζ ^ n = 1 ↔ 178481 ∣ n := by
  rw [← zeta_order, orderOf_dvd_iff_pow_eq_one]
theorem zeta_pow_congr {a b : ℕ} (h : (a : ZMod 178481) = (b : ZMod 178481)) : ζ ^ a = ζ ^ b := by
  rw [← pow_mod_orderOf, ← pow_mod_orderOf ζ b, zeta_order]
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).mp h]

-- fixed field
theorem fix_aux (v : K) (r : ℕ) (h : v ^ (2 ^ r) = v) (m : ℕ) : v ^ (2 ^ (r * m)) = v := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem inv_mod23 : ∀ r < 23, 0 < r → ∃ m < 23, r * m % 23 = 1 := by decide

theorem fixed_field (v : K) (r : ℕ) (hr0 : r % 23 ≠ 0) (h : v ^ (2 ^ r) = v) : v ^ 2 = v := by
  rw [powmod] at h
  obtain ⟨m, -, hm⟩ := inv_mod23 (r % 23) (Nat.mod_lt _ (by norm_num)) (Nat.pos_of_ne_zero hr0)
  have := fix_aux v _ h m
  rw [powmod, hm] at this
  simpa using this

theorem sq_eq_self (v : K) (h : v ^ 2 = v) : v = 0 ∨ v = 1 := by
  have : v * (v - 1) = 0 := by rw [mul_sub, ← sq, h]; ring
  rcases mul_eq_zero.mp this with h | h
  · left; exact h
  · right; exact sub_eq_zero.mp h

theorem card_le_two_of {S : Type*} (f : S → K) (hf : Function.Injective f) (h : ∀ s, f s ^ 2 = f s) :
    Nat.card S ≤ 2 := by
  have : Function.Injective (fun s => decide (f s = 0)) := by
    intro a b hab
    apply hf
    simp only at hab
    rcases sq_eq_self _ (h a) with ha | ha <;> rcases sq_eq_self _ (h b) with hb | hb <;>
      simp_all [ha, hb]
  have := Nat.card_le_card_of_injective _ this
  simpa using this

theorem not_all_fixed (j : ℕ) (h : ∀ v : K, v ^ (2 ^ j) = v) : j % 23 = 0 := by
  by_contra hj
  have := card_le_two_of (S := K) id Function.injective_id (fun v => fixed_field v j hj (h v))
  rw [cardK] at this
  norm_num at this


theorem frob_inj (i : ℕ) : Function.Injective (fun v : K => v ^ (2 ^ i)) := by
  intro x y h
  simp only at h
  have : (x - y) ^ (2 ^ i) = 0 := by rw [frob_sub, h, sub_self]
  exact sub_eq_zero.mp (pow_eq_zero_iff (by positivity) |>.mp this)

theorem aff_bij (k : ℕ) (b : K) (i : ℕ) : Function.Bijective (fun v : K => ζ ^ k * v ^ (2 ^ i) + b) := by
  rw [← Finite.injective_iff_bijective]
  intro x y h
  simp only [add_left_inj] at h
  exact frob_inj i (mul_left_cancel₀ (pow_ne_zero _ zeta_ne_zero) h)

noncomputable def aff (k : ℕ) (b : K) (i : ℕ) : Equiv.Perm K := Equiv.ofBijective _ (aff_bij k b i)

theorem aff_apply (k : ℕ) (b : K) (i : ℕ) (v : K) : aff k b i v = ζ ^ k * v ^ (2 ^ i) + b := rfl

theorem aff_mul (k1 k2 : ℕ) (b1 b2 : K) (i1 i2 : ℕ) :
    aff k1 b1 i1 * aff k2 b2 i2 = aff (k1 + k2 * 2 ^ i1) (ζ ^ k1 * b2 ^ (2 ^ i1) + b1) (i2 + i1) := by
  ext v
  simp only [Equiv.Perm.mul_apply, aff_apply, frob_add, mul_pow, ← pow_mul, pow_add]
  ring

theorem aff_one : aff 0 0 0 = 1 := by
  ext v; simp [aff_apply]

def Gset : Set (Equiv.Perm K) := {f | ∃ k b i, f = aff k b i}

theorem Gset_mul {f g : Equiv.Perm K} (hf : f ∈ Gset) (hg : g ∈ Gset) : f * g ∈ Gset := by
  obtain ⟨k1, b1, i1, rfl⟩ := hf
  obtain ⟨k2, b2, i2, rfl⟩ := hg
  exact ⟨_, _, _, aff_mul _ _ _ _ _ _⟩

theorem Gset_one : (1 : Equiv.Perm K) ∈ Gset := ⟨0, 0, 0, aff_one.symm⟩

theorem Gset_pow {f : Equiv.Perm K} (hf : f ∈ Gset) (n : ℕ) : f ^ n ∈ Gset := by
  induction n with
  | zero => simpa using Gset_one
  | succ n ih => rw [pow_succ]; exact Gset_mul ih hf

noncomputable def G : Subgroup (Equiv.Perm K) where
  carrier := Gset
  mul_mem' := Gset_mul
  one_mem' := Gset_one
  inv_mem' := by
    intro f hf
    have h1 : f ^ (orderOf f - 1) * f = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos f), pow_orderOf_eq_one]
    rw [← eq_inv_of_mul_eq_one_left h1]
    exact Gset_pow hf _

noncomputable def A (k : ℕ) (b : K) (i : ℕ) : G := ⟨aff k b i, ⟨k, b, i, rfl⟩⟩

theorem A_apply (k : ℕ) (b : K) (i : ℕ) (v : K) : (A k b i : Equiv.Perm K) v = ζ ^ k * v ^ (2 ^ i) + b := rfl

theorem G_cases (x : G) : ∃ k b i, x = A k b i := by
  obtain ⟨f, k, b, i, rfl⟩ := x
  exact ⟨k, b, i, rfl⟩

theorem A_ext {k b i k' b' i'} (h : ∀ v : K, ζ ^ k * v ^ (2 ^ i) + b = ζ ^ k' * v ^ (2 ^ i') + b') :
    A k b i = A k' b' i' := by
  apply Subtype.ext; ext v; exact h v

theorem A_mod (k : ℕ) (b : K) (i : ℕ) : A k b i = A k b (i % 23) := by
  apply A_ext; intro v; rw [powmod]

theorem isConj_of (c x y : G) (h : ∀ v, (c : Equiv.Perm K) ((x : Equiv.Perm K) v) = (y : Equiv.Perm K) ((c : Equiv.Perm K) v)) :
    IsConj x y := by
  refine ⟨toUnits c, ?_⟩
  show c * x = y * c
  apply Subtype.ext; ext v; exact h v


abbrev P : ℕ := 178481

noncomputable def Z1 : Subgroup Kˣ := Subgroup.zpowers zu

def two : (ZMod P)ˣ := Units.mk0 2 (by decide)

theorem two_pow23 : two ^ 23 = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  show (2 : ZMod P) ^ 23 = 1
  decide

instance fact23 : Fact (Nat.Prime 23) := ⟨by norm_num⟩

theorem two_order : orderOf two = 23 := by
  apply orderOf_eq_prime two_pow23
  intro h
  have := congrArg Units.val h
  revert this
  show (2 : ZMod P) ≠ 1
  decide

theorem two_pow_ne_one (r : ℕ) (hr : r % 23 ≠ 0) : (2 : ZMod P) ^ r - 1 ≠ 0 := by
  intro h
  have h2 : two ^ r = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    show (2 : ZMod P) ^ r = 1
    exact sub_eq_zero.mp h
  have := orderOf_dvd_of_pow_eq_one h2
  rw [two_order] at this
  exact hr (Nat.mod_eq_zero_of_dvd this)

def Z2 : Subgroup (ZMod P)ˣ := Subgroup.zpowers two

noncomputable def Lmap (r : ℕ) : K →+ K where
  toFun t := t - t ^ (2 ^ r)
  map_zero' := by simp
  map_add' x y := by simp only [frob_add]; ring

abbrev R := Unit ⊕ ((Kˣ ⧸ Z1) ⊕ (((ZMod P)ˣ ⧸ Z2) ⊕ (Σ r : Fin 22, K ⧸ (Lmap (r.val + 1)).range)))

noncomputable def rep : R → ConjClasses G
  | Sum.inl _ => ConjClasses.mk 1
  | Sum.inr (Sum.inl q) => ConjClasses.mk (A 0 ((q.out : Kˣ) : K) 0)
  | Sum.inr (Sum.inr (Sum.inl q)) => ConjClasses.mk (A ((q.out : (ZMod P)ˣ) : ZMod P).val 0 0)
  | Sum.inr (Sum.inr (Sum.inr ⟨r, q⟩)) => ConjClasses.mk (A 0 q.out (r.val + 1))

theorem conj_c1 (b : K) (j : ℕ) : IsConj (A 0 b 0) (A 0 (b * ζ ^ j) 0) := by
  apply isConj_of (A j 0 0)
  intro v
  simp only [A_apply, pow_zero, pow_one, one_mul, add_zero]
  ring

theorem conj_c2 (k : ℕ) (b : K) (hk : ζ ^ k ≠ 1) : IsConj (A k b 0) (A k 0 0) := by
  have hne : ζ ^ k - 1 ≠ 0 := sub_ne_zero.mpr hk
  apply isConj_of (A 0 (b / (ζ ^ k - 1)) 0)
  intro v
  simp only [A_apply, pow_zero, pow_one, one_mul, add_zero]
  field_simp
  ring

theorem conj_c3 (k j : ℕ) : IsConj (A k 0 0) (A (k * 2 ^ j) 0 0) := by
  apply isConj_of (A 0 0 j)
  intro v
  simp only [A_apply, pow_zero, pow_one, one_mul, add_zero, mul_pow, ← pow_mul]

theorem conj_c4 (k : ℕ) (b : K) (i c : ℕ) (hc : ((c + k : ℕ) : ZMod P) = ((c * 2 ^ i : ℕ) : ZMod P)) :
    IsConj (A k b i) (A 0 (ζ ^ c * b) i) := by
  apply isConj_of (A c 0 0)
  intro v
  simp only [A_apply, pow_zero, pow_one, one_mul, add_zero, mul_pow, ← pow_mul]
  rw [zeta_pow_congr hc.symm, pow_add]
  ring

theorem conj_c5 (b b' t : K) (i : ℕ) (h : b' = b + t - t ^ (2 ^ i)) : IsConj (A 0 b i) (A 0 b' i) := by
  apply isConj_of (A 0 t 0)
  intro v
  simp only [A_apply, pow_zero, pow_one, one_mul, add_zero, frob_add, h]
  ring


theorem A_zero : A 0 0 0 = 1 := Subtype.ext aff_one

theorem rep_surj : Function.Surjective rep := by
  intro cl
  obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective cl
  obtain ⟨k, b, i, rfl⟩ := G_cases x
  rw [A_mod]
  by_cases hi : i % 23 = 0
  · rw [hi]
    by_cases hk : ζ ^ k = 1
    · have e : A k b 0 = A 0 b 0 := A_ext (fun v => by simp [hk])
      rw [e]
      by_cases hb : b = 0
      · refine ⟨Sum.inl (), ?_⟩
        simp only [rep]; rw [hb, A_zero]
      · let q : Kˣ ⧸ Z1 := QuotientGroup.mk (Units.mk0 b hb)
        refine ⟨Sum.inr (Sum.inl q), ?_⟩
        obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul Z1 (Units.mk0 b hb)
        obtain ⟨j, hj⟩ : (h : Kˣ) ∈ Submonoid.powers zu := (mem_powers_iff_mem_zpowers).mpr h.2
        simp only [rep]
        rw [ConjClasses.mk_eq_mk_iff_isConj]
        have : ((q.out : Kˣ) : K) = b * ζ ^ j := by
          rw [hh, Units.val_mul, ← hj, Units.val_pow_eq_pow_val]; rfl
        rw [this]
        exact (conj_c1 b j).symm
    · have hkz : (k : ZMod P) ≠ 0 := by
        intro h; apply hk; rw [zeta_pow_eq_one_iff]; exact (ZMod.natCast_eq_zero_iff k P).mp h
      let u : (ZMod P)ˣ := Units.mk0 _ hkz
      let q : (ZMod P)ˣ ⧸ Z2 := QuotientGroup.mk u
      refine ⟨Sum.inr (Sum.inr (Sum.inl q)), ?_⟩
      obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul Z2 u
      obtain ⟨j, hj⟩ : (h : (ZMod P)ˣ) ∈ Submonoid.powers two := (mem_powers_iff_mem_zpowers).mpr h.2
      simp only [rep]
      rw [ConjClasses.mk_eq_mk_iff_isConj]
      have e : A ((q.out : (ZMod P)ˣ) : ZMod P).val 0 0 = A (k * 2 ^ j) 0 0 := by
        apply A_ext; intro v
        rw [zeta_pow_congr (b := k * 2 ^ j)]
        rw [ZMod.natCast_zmod_val, hh, Units.val_mul, ← hj, Units.val_pow_eq_pow_val]
        push_cast; rfl
      rw [e]
      exact ((conj_c2 k b hk).trans (conj_c3 k j)).symm
  · obtain ⟨r', hr'⟩ : ∃ r', i % 23 = r' + 1 := ⟨i % 23 - 1, by omega⟩
    have hr'lt : r' < 22 := by have := Nat.mod_lt i (show 23 > 0 by norm_num); omega
    rw [hr']
    have hne := two_pow_ne_one (r' + 1) (by omega)
    set c := ((k : ZMod P) * ((2 : ZMod P) ^ (r' + 1) - 1)⁻¹).val with hc
    have h4 := conj_c4 k b (r' + 1) c (by
      push_cast
      rw [hc, ZMod.natCast_zmod_val]
      field_simp
      ring)
    let q : K ⧸ (Lmap (r' + 1)).range := QuotientAddGroup.mk (ζ ^ c * b)
    refine ⟨Sum.inr (Sum.inr (Sum.inr ⟨⟨r', hr'lt⟩, q⟩)), ?_⟩
    simp only [rep]
    rw [ConjClasses.mk_eq_mk_iff_isConj]
    have hq : (QuotientAddGroup.mk q.out : K ⧸ (Lmap (r' + 1)).range) = QuotientAddGroup.mk (ζ ^ c * b) :=
      QuotientAddGroup.out_eq' q
    rw [QuotientAddGroup.eq] at hq
    obtain ⟨t, ht⟩ := AddMonoidHom.mem_range.mp hq
    have ht' : t - t ^ (2 ^ (r' + 1)) = -q.out + ζ ^ c * b := ht
    refine (h4.trans (conj_c5 _ _ t _ ?_)).symm
    linear_combination (-1 : K) * ht' + (q.out - ζ ^ c * b) * two_zero

theorem card_Q1 : Nat.card (Kˣ ⧸ Z1) = 47 := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup Z1
  rw [cardUnitsK, show Nat.card Z1 = 178481 by rw [Z1, Nat.card_zpowers, zu_order]] at h
  norm_num at h
  rw [Nat.card_eq_fintype_card]
  omega

theorem card_Q2 : Nat.card ((ZMod P)ˣ ⧸ Z2) = 7760 := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup Z2
  rw [Nat.card_eq_fintype_card (α := (ZMod P)ˣ), ZMod.card_units,
    show Nat.card Z2 = 23 by rw [Z2, Nat.card_zpowers, two_order], show P - 1 = 178480 from rfl] at h
  omega

theorem card_Q3 (r : ℕ) (hr : r % 23 ≠ 0) : Nat.card (K ⧸ (Lmap r).range) ≤ 2 := by
  have e1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (Lmap r).range
  have e2 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (Lmap r).ker
  have e3 : Nat.card (K ⧸ (Lmap r).ker) = Nat.card (Lmap r).range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (Lmap r)).toEquiv
  have hker : Nat.card (Lmap r).ker ≤ 2 := by
    apply card_le_two_of (fun t : (Lmap r).ker => (t : K)) Subtype.val_injective
    intro t
    apply fixed_field _ r hr
    have h := t.2
    rw [AddMonoidHom.mem_ker] at h
    have h' : (t : K) - (t : K) ^ (2 ^ r) = 0 := h
    exact (sub_eq_zero.mp h').symm
  have hpos : 0 < Nat.card (Lmap r).range := Nat.card_pos
  rw [e3] at e2
  have : Nat.card (K ⧸ (Lmap r).range) = Nat.card (Lmap r).ker := by
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [mul_comm]; exact e1.symm.trans e2
  omega

theorem card_R : Nat.card R ≤ 7852 := by
  rw [Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_sigma, card_Q1, card_Q2]
  have : ∑ r : Fin 22, Nat.card (K ⧸ (Lmap (r.val + 1)).range) ≤ ∑ r : Fin 22, 2 :=
    Finset.sum_le_sum (fun r _ => card_Q3 _ (by have := r.2; omega))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  simp only [Nat.card_unique]
  omega

theorem card_conj : Nat.card (ConjClasses G) ≤ 7852 :=
  (Nat.card_le_card_of_surjective rep rep_surj).trans card_R


theorem A_mul (k1 k2 : ℕ) (b1 b2 : K) (i1 i2 : ℕ) :
    A k1 b1 i1 * A k2 b2 i2 = A (k1 + k2 * 2 ^ i1) (ζ ^ k1 * b2 ^ (2 ^ i1) + b1) (i2 + i1) :=
  Subtype.ext (aff_mul _ _ _ _ _ _)

noncomputable def T : Subgroup G where
  carrier := {x | ∃ w, x = A 0 w 0}
  one_mem' := ⟨0, A_zero.symm⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨b + a, ?_⟩
    rw [A_mul]; apply A_ext; intro v; simp
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    refine ⟨-a, ?_⟩
    symm
    apply eq_inv_of_mul_eq_one_right
    rw [A_mul, ← A_zero]; apply A_ext; intro v; simp

theorem A_tr_apply0 (w : K) : (A 0 w 0 : Equiv.Perm K) 0 = w := by simp [A_apply]

theorem card_T : Nat.card T = 2 ^ 23 := by
  have hb : Function.Bijective (fun w : K => (⟨A 0 w 0, w, rfl⟩ : T)) := by
    constructor
    · intro a b h
      have := congrArg (fun x : T => ((x : G) : Equiv.Perm K) 0) h
      simpa [A_tr_apply0] using this
    · rintro ⟨x, w, rfl⟩
      exact ⟨w, rfl⟩
  rw [← Nat.card_eq_of_bijective _ hb, cardK]

theorem A_pow (n : ℕ) : (A 1 0 0) ^ n = A n 0 0 := by
  induction n with
  | zero => rw [pow_zero, ← A_zero]
  | succ n ih => rw [pow_succ, ih, A_mul]; apply A_ext; intro v; simp

theorem zeta_ne_one : ζ ≠ 1 := by
  intro h
  have := zeta_order
  rw [h, orderOf_one] at this
  norm_num at this

theorem order_A1 : orderOf (A 1 0 0) = P := by
  apply orderOf_eq_prime
  · rw [A_pow, ← A_zero]; apply A_ext; intro v
    rw [(zeta_pow_eq_one_iff P).mpr dvd_rfl]; simp
  · intro h
    have := congrArg (fun x : G => (x : Equiv.Perm K) 1) h
    simp [A_apply] at this
    exact zeta_ne_one this

theorem P_dvd_index_T : P ∣ T.index := by
  have h1 := T.index_mul_card
  have h2 : P ∣ Nat.card G := order_A1 ▸ orderOf_dvd_natCard (A 1 0 0)
  rw [← h1, card_T] at h2
  exact (Nat.Coprime.pow_right 23 (by norm_num : Nat.Coprime P 2)).dvd_of_dvd_mul_right h2

-- core linear algebra
noncomputable def Lf (k i : ℕ) (v : K) : K := ζ ^ k * v ^ (2 ^ i)
noncomputable def Df (k i : ℕ) (s : K) : K := s - Lf k i s

theorem Lf_sub (k i : ℕ) (x y : K) : Lf k i (x - y) = Lf k i x - Lf k i y := by
  simp only [Lf, frob_sub]; ring

theorem Lf_iter_sub (k i n : ℕ) (x y : K) : (Lf k i)^[n] (x - y) = (Lf k i)^[n] x - (Lf k i)^[n] y := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Lf_sub]

theorem Df_pow2 (k i e : ℕ) (s : K) : (Df k i)^[2 ^ e] s = s - (Lf k i)^[2 ^ e] s := by
  induction e generalizing s with
  | zero => simp [Df]
  | succ e ih =>
    rw [pow_succ, mul_two, Function.iterate_add_apply, ih, ih, Lf_iter_sub, Function.iterate_add_apply]
    linear_combination ((Lf k i)^[2 ^ e] ((Lf k i)^[2 ^ e] s) - (Lf k i)^[2 ^ e] s) * two_zero

theorem Df_zero (k i : ℕ) : Df k i 0 = 0 := by simp [Df, Lf]

theorem Lf_iter_form (k i j : ℕ) : ∃ c : K, ∀ v, (Lf k i)^[j] v = c * v ^ (2 ^ (i * j)) := by
  induction j with
  | zero => exact ⟨1, fun v => by simp⟩
  | succ j ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨ζ ^ k * c ^ (2 ^ i), fun v => ?_⟩
    rw [Function.iterate_succ_apply', hc, Lf, mul_pow, ← pow_mul, ← pow_add, Nat.mul_succ]
    ring

theorem core (k i m : ℕ) (hm : ∀ s, (Df k i)^[m] s = 0) (v : K) : ζ ^ k * v ^ (2 ^ i) = v := by
  have h1 : ∀ s, (Df k i)^[2 ^ m] s = 0 := by
    intro s
    have hlt : m < 2 ^ m := Nat.lt_two_pow_self
    rw [show 2 ^ m = (2 ^ m - m) + m by omega, Function.iterate_add_apply, hm,
      Function.iterate_fixed (Df_zero k i)]
  have h2 : ∀ s, (Lf k i)^[2 ^ m] s = s := by
    intro s
    have := h1 s
    rw [Df_pow2] at this
    exact (sub_eq_zero.mp this).symm
  obtain ⟨c, hc⟩ := Lf_iter_form k i (2 ^ m)
  have hc1 : c = 1 := by
    have := h2 1
    rw [hc] at this
    simpa using this
  have h3 : (i * 2 ^ m) % 23 = 0 := by
    apply not_all_fixed
    intro w
    have := h2 w
    rw [hc, hc1, one_mul] at this
    exact this
  have h4 : 23 ∣ i := by
    have : 23 ∣ i * 2 ^ m := Nat.dvd_of_mod_eq_zero h3
    exact (Nat.Coprime.pow_right m (by norm_num : Nat.Coprime 23 2)).dvd_of_dvd_mul_right this
  have hfix : ∀ w : K, w ^ (2 ^ i) = w := by
    intro w; rw [powmod, Nat.mod_eq_zero_of_dvd h4]; simp
  have h5 : ∀ j w, (Lf k i)^[j] w = ζ ^ (k * j) * w := by
    intro j
    induction j with
    | zero => intro w; simp
    | succ j ih =>
      intro w
      rw [Function.iterate_succ_apply', ih, Lf, hfix, Nat.mul_succ, pow_add]
      ring
  have h6 : ζ ^ (k * 2 ^ m) = 1 := by
    have := h2 1
    rw [h5] at this
    simpa using this
  rw [zeta_pow_eq_one_iff] at h6
  have h7 : P ∣ k := (Nat.Coprime.pow_right m (by norm_num : Nat.Coprime P 2)).dvd_of_dvd_mul_right h6
  rw [(zeta_pow_eq_one_iff k).mpr h7, hfix, one_mul]

theorem comm_eq {a b c : G} (h : c * (b * a) = a * b) : a * b * a⁻¹ * b⁻¹ = c := by
  rw [← h]; group

theorem comm_tr (k : ℕ) (b : K) (i : ℕ) (u : K) :
    A 0 u 0 * A k b i * (A 0 u 0)⁻¹ * (A k b i)⁻¹ = A 0 (Df k i u) 0 := by
  apply comm_eq
  rw [A_mul, A_mul, A_mul]
  apply A_ext; intro v
  simp only [Df, Lf, pow_zero, pow_one, one_mul, zero_mul, add_zero, zero_add, frob_add]
  ring

theorem fit_le : OMA.S_arxiv_2307_05579.fittingSubgroup G ≤ T := by
  apply sSup_le
  rintro N ⟨hN, hnil⟩ x hx
  obtain ⟨k, b, i, rfl⟩ := G_cases x
  obtain ⟨n, hn⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries N).mp hnil
  have key : ∀ s : K, ∀ j, A 0 ((Df k i)^[j + 1] s) 0 ∈ N.lowerCentralSeries j := by
    intro s j
    induction j with
    | zero =>
      rw [Subgroup.lowerCentralSeries_zero, Function.iterate_one, ← comm_tr k b i s]
      exact N.mul_mem (hN.conj_mem _ hx _) (N.inv_mem hx)
    | succ j ih =>
      rw [Subgroup.lowerCentralSeries_succ, Function.iterate_succ_apply', ← comm_tr k b i]
      have := Subgroup.commutator_mem_commutator ih hx
      rwa [commutatorElement_def] at this
  have hD : ∀ s, (Df k i)^[n + 1] s = 0 := by
    intro s
    have := key s n
    rw [hn, Subgroup.mem_bot] at this
    have h0 := congrArg (fun x : G => (x : Equiv.Perm K) 0) this
    simpa [A_tr_apply0] using h0
  have e : A k b i = A 0 b 0 := A_ext (fun v => by rw [core k i (n + 1) hD v]; simp)
  exact ⟨b, e⟩

theorem P_dvd_fit : P ∣ (OMA.S_arxiv_2307_05579.fittingSubgroup G).index :=
  P_dvd_index_T.trans (Subgroup.index_dvd_of_le fit_le)

end Proof_S_arxiv_2307_05579

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2307_05579.main) := by
  intro h
  have h1 := h Proof_S_arxiv_2307_05579.G 178481 (by norm_num) Proof_S_arxiv_2307_05579.P_dvd_fit
  have h2 : (Nat.card (ConjClasses Proof_S_arxiv_2307_05579.G) : ℝ) ≤ 7852 := by
    exact_mod_cast Proof_S_arxiv_2307_05579.card_conj
  have hl : Real.logb 2 ((178481 : ℕ) : ℝ) < 18 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num),
      show (18 : ℝ) = ((18 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hl0 : 0 < Real.logb 2 ((178481 : ℕ) : ℝ) := Real.logb_pos (by norm_num) (by norm_num)
  rw [div_le_iff₀ hl0] at h1
  push_cast at h1 hl
  nlinarith
