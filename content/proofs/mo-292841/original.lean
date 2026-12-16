import OMAStatements.S_mo_292841
import Mathlib.NumberTheory.Wilson

namespace OMA.P_mo_292841

open OMA.S_mo_292841 Finset

private lemma neg_val_eq {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) :
    (-x).val = p - x.val := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hx0 : 0 < x.val := Nat.pos_of_ne_zero fun h => hx (ZMod.val_injective p (by simpa using h))
  have hlt : x.val < p := ZMod.val_lt x
  have h1 : ((-x).val + x.val) % p = 0 := by rw [← ZMod.val_add, neg_add_cancel, ZMod.val_zero]
  have hlt2 : (-x).val < p := ZMod.val_lt (-x)
  have hnx : 0 < (-x).val := Nat.pos_of_ne_zero fun h =>
    neg_ne_zero.mpr hx (ZMod.val_injective p (by simpa using h))
  have hsum : (-x).val + x.val = p := by
    rcases Nat.dvd_of_mod_eq_zero h1 with ⟨_ | _ | k, hk⟩ <;> nlinarith
  omega

private lemma neg_one_pow_eq {p : ℕ} (a b : ℕ) (h : a % 2 = b % 2) :
    (-1 : ZMod p) ^ a = (-1 : ZMod p) ^ b := by
  have hpow : ∀ n : ℕ, (-1 : ZMod p) ^ n = (-1 : ZMod p) ^ (n % 2) := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul]
    norm_num
  rw [hpow a, hpow b, h]

private lemma sum_mod_two_eq {α : Type*} (s : Finset α) (f g : α → ℕ)
    (h : ∀ x ∈ s, f x % 2 = g x % 2) :
    (∑ x ∈ s, f x) % 2 = (∑ x ∈ s, g x) % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod, Nat.add_mod (g a),
      h a (mem_insert_self a s), ih (fun x hx => h x (mem_insert_of_mem hx))]

theorem main_proof :
    ∀ (p : ℕ) [Fact (Nat.Prime p)], p % 4 = 1 →
      ∀ a : ZMod p, a ≠ 0 →
        (-a) ^ ((p - 1) / 4) =
          (-(↑(((p - 1) / 2).factorial) : ZMod p)) ^
            ((1 - legendreSym p a.val) / 2).toNat *
          (-1) ^ residueSum p a := by
  intro p hpInst hp4 a ha
  classical
  have hp : p.Prime := hpInst.out
  have hp2 : p ≠ 2 := by omega
  have hp_odd : p % 2 = 1 := by omega
  have hneg1_sq : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  have hsq_neg : ∀ x : ZMod p, IsSquare (-x) ↔ IsSquare x := fun x =>
    ⟨fun h => by rw [← neg_neg x, neg_eq_neg_one_mul]; exact hneg1_sq.mul h,
     fun h => by rw [neg_eq_neg_one_mul]; exact hneg1_sq.mul h⟩
  let Q : Finset (ZMod p) := Finset.univ.filter fun x => x ≠ 0 ∧ IsSquare x
  let N : Finset (ZMod p) := Finset.univ.filter fun x => x ≠ 0 ∧ ¬ IsSquare x
  let Q_odd : Finset (ZMod p) := Q.filter fun x => x.val % 2 = 1
  let N_odd : Finset (ZMod p) := N.filter fun x => x.val % 2 = 1
  let OddAll : Finset (ZMod p) := Finset.univ.filter fun x => x ≠ 0 ∧ x.val % 2 = 1
  -- Bijection range ((p-1)/2) ≃ Q via k ↦ (k + 1)^2
  have hQ_bij : ∀ x : ZMod p, x ∈ Q ↔ ∃ k ∈ Finset.range ((p - 1) / 2), ((k + 1 : ℕ) : ZMod p) ^ 2 = x := by
    intro x
    simp only [Q, mem_filter, mem_univ, true_and, mem_range]
    constructor
    · rintro ⟨hx0, y, rfl⟩
      have hy0 : y ≠ 0 := fun h => hx0 (by simp [h])
      have hypos : 0 < y.val := Nat.pos_of_ne_zero fun h => hy0 (ZMod.val_injective p (by simpa using h))
      have hylt : y.val < p := ZMod.val_lt y
      by_cases hle : y.val ≤ (p - 1) / 2
      · refine ⟨y.val - 1, by omega, ?_⟩
        rw [show y.val - 1 + 1 = y.val by omega, ZMod.natCast_zmod_val, sq]
      · refine ⟨(-y).val - 1, by rw [neg_val_eq hy0]; omega, ?_⟩
        have hny : 0 < (-y).val := by rw [neg_val_eq hy0]; omega
        rw [show (-y).val - 1 + 1 = (-y).val by omega, ZMod.natCast_zmod_val, sq, neg_mul_neg]
    · rintro ⟨k, hk, rfl⟩
      have hk0 : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        have := Nat.le_of_dvd (Nat.succ_pos k) ((ZMod.natCast_eq_zero_iff (k + 1) p).mp h0)
        omega
      exact ⟨pow_ne_zero 2 hk0, ⟨((k + 1 : ℕ) : ZMod p), sq _⟩⟩
  have hQ_inj : Set.InjOn (fun k : ℕ => ((k + 1 : ℕ) : ZMod p) ^ 2) (Finset.range ((p - 1) / 2)) := by
    intro k1 hk1 k2 hk2 heq
    rw [mem_coe, mem_range] at hk1 hk2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h | h
    · have h1 := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h1
      omega
    · have h0 : (((k1 + 1) + (k2 + 1) : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_add, h, neg_add_cancel]
      have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ p).mp h0)
      omega
  have hQ_img : (Finset.range ((p - 1) / 2)).image (fun k => ((k + 1 : ℕ) : ZMod p) ^ 2) = Q := by
    ext x; rw [mem_image, hQ_bij]
  have hQ_card : Q.card = (p - 1) / 2 := by
    rw [← hQ_img, Finset.card_image_of_injOn hQ_inj, Finset.card_range]
  have hN_card : N.card = (p - 1) / 2 := by
    have hdisj : Disjoint Q N := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.2
    have hunion : Q ∪ N = Finset.univ.erase 0 := by
      ext x; simp only [Q, N, mem_union, mem_filter, mem_univ, true_and, mem_erase]
      tauto
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_erase_of_mem (mem_univ _), card_univ, ZMod.card, hQ_card] at hcard
    omega
  -- Negation splits any negation-invariant set S (with 0 ∉ S) into S_odd and -S_odd
  have hsplit_neg : ∀ S : Finset (ZMod p), (∀ x ∈ S, x ≠ 0) → (∀ x ∈ S, -x ∈ S) →
      let S_odd := S.filter fun x => x.val % 2 = 1
      2 * S_odd.card = S.card ∧
      ∏ x ∈ S, x = (-1 : ZMod p) ^ S_odd.card * (∏ x ∈ S_odd, x) ^ 2 := by
    intro S hS0 hSneg S_odd
    let S_even := S.filter fun x => x.val % 2 ≠ 1
    have hbij : S_odd.image (fun x => -x) = S_even := by
      ext y
      simp only [S_odd, S_even, mem_image, mem_filter]
      constructor
      · rintro ⟨x, ⟨hxS, hxodd⟩, rfl⟩
        exact ⟨hSneg x hxS, by rw [neg_val_eq (hS0 x hxS)]; have := ZMod.val_lt x; omega⟩
      · rintro ⟨hyS, hyeven⟩
        refine ⟨-y, ⟨hSneg y hyS, ?_⟩, neg_neg y⟩
        rw [neg_val_eq (hS0 y hyS)]; have := ZMod.val_lt y; omega
    have hdisj : Disjoint S_odd S_even := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : S_odd ∪ S_even = S := by
      ext x; simp only [S_odd, S_even, mem_union, mem_filter]; tauto
    have heven_card : S_even.card = S_odd.card := by
      rw [← hbij, Finset.card_image_of_injective _ neg_injective]
    refine ⟨by rw [← hunion, Finset.card_union_of_disjoint hdisj, heven_card]; ring, ?_⟩
    rw [← hunion, Finset.prod_union hdisj, ← hbij, Finset.prod_image (fun _ _ _ _ h => neg_injective h),
      Finset.prod_neg, sq]
    ring
  obtain ⟨hQodd_c, hQ_prod⟩ := hsplit_neg Q (fun x hx => (mem_filter.mp hx).2.1)
    (fun x hx => mem_filter.mpr ⟨mem_univ _, neg_ne_zero.mpr (mem_filter.mp hx).2.1,
      (hsq_neg x).mpr (mem_filter.mp hx).2.2⟩)
  obtain ⟨hNodd_c, _⟩ := hsplit_neg N (fun x hx => (mem_filter.mp hx).2.1)
    (fun x hx => mem_filter.mpr ⟨mem_univ _, neg_ne_zero.mpr (mem_filter.mp hx).2.1,
      mt (hsq_neg x).mp (mem_filter.mp hx).2.2⟩)
  have hQodd_card : Q_odd.card = (p - 1) / 4 := by
    change 2 * Q_odd.card = Q.card at hQodd_c; omega
  have hNodd_card : N_odd.card = (p - 1) / 4 := by
    change 2 * N_odd.card = N.card at hNodd_c; omega
  -- Product of range ((p-1)/2) is ((p-1)/2)! and its square is -1
  have hprod_range : ∏ k ∈ Finset.range ((p - 1) / 2), ((k + 1 : ℕ) : ZMod p) =
      ((((p - 1) / 2).factorial : ℕ) : ZMod p) := by
    rw [← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  have hfac_sq : ((((p - 1) / 2).factorial : ℕ) : ZMod p) ^ 2 = -1 := by
    have hwil : (((p - 1).factorial : ℕ) : ZMod p) = -1 := ZMod.wilsons_lemma p
    have hsplit : (p - 1).factorial =
        (∏ k ∈ Finset.range ((p - 1) / 2), (k + 1)) *
        (∏ k ∈ Finset.range ((p - 1) / 2), (p - 1 - k)) := by
      rw [← Finset.prod_range_add_one_eq_factorial]
      have h1 : p - 1 = (p - 1) / 2 + (p - 1) / 2 := by omega
      conv_lhs => rw [h1, Finset.prod_range_add]
      congr 1
      refine Finset.prod_bij (fun k _ => (p - 1) / 2 - 1 - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [mem_range] at hk ⊢; omega
      · intro a ha b hb h; rw [mem_range] at ha hb; omega
      · intro k hk; rw [mem_range] at hk; exact ⟨(p - 1) / 2 - 1 - k, mem_range.mpr (by omega), by omega⟩
      · intro k hk; rw [mem_range] at hk; omega
    have hcast := congrArg (Nat.cast (R := ZMod p)) hsplit
    rw [hwil, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod, hprod_range] at hcast
    have hneg_prod : ∏ k ∈ Finset.range ((p - 1) / 2), ((p - 1 - k : ℕ) : ZMod p) =
        (-1 : ZMod p) ^ ((p - 1) / 2) * ((((p - 1) / 2).factorial : ℕ) : ZMod p) := by
      have hterm : ∀ k ∈ Finset.range ((p - 1) / 2),
          ((p - 1 - k : ℕ) : ZMod p) = -((k + 1 : ℕ) : ZMod p) := by
        intro k hk
        rw [mem_range] at hk
        rw [show p - 1 - k = p - (k + 1) by omega, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
      rw [Finset.prod_congr rfl hterm, Finset.prod_neg, Finset.card_range, hprod_range]
    rw [hneg_prod, neg_one_pow_eq ((p - 1) / 2) 0 (by omega), pow_zero, one_mul, ← sq] at hcast
    exact hcast.symm
  have hQ_prod_val : ∏ x ∈ Q, x = -1 := by
    rw [← hQ_img, Finset.prod_image (fun a ha b hb h => hQ_inj ha hb h), Finset.prod_pow,
      hprod_range, hfac_sq]
  -- Product of OddAll equals (-1)^((p-1)/4) * ((p-1)/2)!
  have h2_pow : (2 : ZMod p) ^ ((p - 1) / 2) = (-1 : ZMod p) ^ ((p - 1) / 4) := by
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
      have := hp.two_le; omega
    have hdiv : (p - 1) / 2 = p / 2 := by omega
    rw [hdiv]
    have h8 : p % 8 = 1 ∨ p % 8 = 5 := by omega
    rcases h8 with h1 | h5
    · have hsq2 : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inl h1)
      rw [(ZMod.euler_criterion p h2ne).mp hsq2, neg_one_pow_eq ((p - 1) / 4) 0 (by omega), pow_zero]
    · have hnsq2 : ¬ IsSquare (2 : ZMod p) := by
        rw [ZMod.exists_sq_eq_two_iff hp2]; omega
      have hpow2 : (2 : ZMod p) ^ (p / 2) = -1 := by
        rcases ZMod.pow_div_two_eq_neg_one_or_one p h2ne with h | h
        · exact absurd ((ZMod.euler_criterion p h2ne).mpr h) hnsq2
        · exact h
      rw [hpow2, neg_one_pow_eq ((p - 1) / 4) 1 (by omega), pow_one]
  have hOddAll_prod : ∏ x ∈ OddAll, x = (-1 : ZMod p) ^ ((p - 1) / 4) * ((((p - 1) / 2).factorial : ℕ) : ZMod p) := by
    have hbij : ∏ x ∈ OddAll, x = ∏ k ∈ Finset.range ((p - 1) / 2), (-((2 * (k + 1) : ℕ) : ZMod p)) := by
      symm
      refine Finset.prod_bij (fun k _ => -((2 * (k + 1) : ℕ) : ZMod p)) ?_ ?_ ?_ ?_
      · intro k hk
        rw [mem_range] at hk
        have h2k : ((2 * (k + 1) : ℕ) : ZMod p) ≠ 0 := by
          intro h0
          have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ p).mp h0)
          omega
        refine mem_filter.mpr ⟨mem_univ _, neg_ne_zero.mpr h2k, ?_⟩
        rw [neg_val_eq h2k, ZMod.val_natCast_of_lt (by omega)]
        omega
      · intro k1 hk1 k2 hk2 h
        rw [mem_range] at hk1 hk2
        have h1 := congrArg ZMod.val (neg_injective h)
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h1
        omega
      · intro y hy
        rcases mem_filter.mp hy with ⟨_, hy0, hyodd⟩
        have hylt : y.val < p := ZMod.val_lt y
        refine ⟨(p - y.val) / 2 - 1, mem_range.mpr (by omega), ?_⟩
        have h2eq : 2 * ((p - y.val) / 2 - 1 + 1) = p - y.val := by omega
        rw [h2eq, ← neg_val_eq hy0, ZMod.natCast_zmod_val, neg_neg]
      · intro _ _; rfl
    rw [hbij, Finset.prod_neg, Finset.card_range, neg_one_pow_eq ((p - 1) / 2) 0 (by omega),
      pow_zero, one_mul]
    simp_rw [Nat.cast_mul, Nat.cast_ofNat]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hprod_range, h2_pow]
  -- Relate prod N_odd to prod Q_odd
  have hQodd_prod_ne : ∏ x ∈ Q_odd, x ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun x hx => (mem_filter.mp (mem_filter.mp hx).1).2.1
  have hNodd_prod : ∏ y ∈ N_odd, y =
      -((((p - 1) / 2).factorial : ℕ) : ZMod p) * ∏ x ∈ Q_odd, x := by
    have hdisj : Disjoint Q_odd N_odd := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (mem_filter.mp (mem_filter.mp h2).1).2.2 (mem_filter.mp (mem_filter.mp h1).1).2.2
    have hunion : Q_odd ∪ N_odd = OddAll := by
      ext x; simp only [Q_odd, N_odd, OddAll, Q, N, mem_union, mem_filter, mem_univ, true_and]
      tauto
    have hprod_all : (∏ x ∈ Q_odd, x) * (∏ y ∈ N_odd, y) = ∏ x ∈ OddAll, x := by
      rw [← Finset.prod_union hdisj, hunion]
    have hQsq : (-1 : ZMod p) ^ ((p - 1) / 4) * (∏ x ∈ Q_odd, x) ^ 2 = -1 := by
      rw [← hQodd_card, ← hQ_prod, hQ_prod_val]
    have hcancel : (∏ x ∈ Q_odd, x) * (∏ y ∈ N_odd, y) =
        (∏ x ∈ Q_odd, x) * (-((((p - 1) / 2).factorial : ℕ) : ZMod p) * ∏ x ∈ Q_odd, x) := by
      rw [hprod_all, hOddAll_prod]
      have hsign : (-1 : ZMod p) ^ ((p - 1) / 4) * (-1 : ZMod p) ^ ((p - 1) / 4) = 1 := by
        rw [← pow_add, neg_one_pow_eq _ 0 (by omega), pow_zero]
      linear_combination ((((p - 1) / 2).factorial : ℕ) : ZMod p) *
        ((-1 : ZMod p) ^ ((p - 1) / 4) * hQsq - (∏ x ∈ Q_odd, x) ^ 2 * hsign)
    exact mul_left_cancel₀ hQodd_prod_ne hcancel
  -- Gauss lemma on Q_odd
  let cnt := (Q_odd.filter fun x => (a * x).val % 2 = 1).card
  have hres_mod : residueSum p a % 2 = cnt % 2 := by
    have hsum_Q : residueSum p a = ∑ x ∈ Q, x.val * (a * x).val := by
      unfold residueSum
      rw [← hQ_img, Finset.sum_image (fun x hx y hy h => hQ_inj hx hy h)]
    rw [hsum_Q]
    have hmod := sum_mod_two_eq Q (fun x => x.val * (a * x).val)
      (fun x => if x.val % 2 = 1 ∧ (a * x).val % 2 = 1 then 1 else 0) (fun x _ => by
        rw [Nat.mul_mod]; rcases Nat.mod_two_eq_zero_or_one x.val with h1 | h1 <;>
        rcases Nat.mod_two_eq_zero_or_one (a * x).val with h2 | h2 <;> simp [h1, h2])
    rw [hmod, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 2; ext x; simp only [Q_odd, mem_filter]; tauto
  let T : Finset (ZMod p) := if IsSquare a then Q_odd else N_odd
  have hTcard : T.card = (p - 1) / 4 := by dsimp [T]; split_ifs <;> assumption
  have hmul_mem : ∀ x ∈ Q_odd, (if (a * x).val % 2 = 1 then a * x else -(a * x)) ∈ T := by
    intro x hx
    rcases mem_filter.mp hx with ⟨hxQ, _⟩
    rcases mem_filter.mp hxQ with ⟨_, hx0, hxsq⟩
    have hax0 : a * x ≠ 0 := mul_ne_zero ha hx0
    have hsq_iff : IsSquare (a * x) ↔ IsSquare a := by
      rcases hxsq with ⟨c, rfl⟩
      have hc0 : c ≠ 0 := fun h => hx0 (by simp [h])
      exact ⟨fun ⟨d, hd⟩ => ⟨d * c⁻¹, by
        calc a = a * (c * c) * (c⁻¹ * c⁻¹) := by field_simp
          _ = d * d * (c⁻¹ * c⁻¹) := by rw [← hd]
          _ = d * c⁻¹ * (d * c⁻¹) := by ring⟩,
        fun h => h.mul ⟨c, rfl⟩⟩
    have hodd : (if (a * x).val % 2 = 1 then a * x else -(a * x)).val % 2 = 1 := by
      split_ifs with h
      · exact h
      · rw [neg_val_eq hax0]; have := ZMod.val_lt (a * x); omega
    have hne0 : (if (a * x).val % 2 = 1 then a * x else -(a * x)) ≠ 0 := by
      split_ifs; exact hax0; exact neg_ne_zero.mpr hax0
    have hsq_final : IsSquare (if (a * x).val % 2 = 1 then a * x else -(a * x)) ↔ IsSquare a := by
      split_ifs
      · exact hsq_iff
      · rw [hsq_neg]; exact hsq_iff
    dsimp only [T]
    by_cases hsa : IsSquare a
    · rw [if_pos hsa]; exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hne0, hsq_final.mpr hsa⟩, hodd⟩
    · rw [if_neg hsa]; exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hne0, fun h => hsa (hsq_final.mp h)⟩, hodd⟩
  have hmul_inj : Set.InjOn (fun x => if (a * x).val % 2 = 1 then a * x else -(a * x)) Q_odd := by
    intro x hx y hy heq
    have hxodd : x.val % 2 = 1 := (mem_filter.mp hx).2
    have hyodd : y.val % 2 = 1 := (mem_filter.mp hy).2
    have hy0 : y ≠ 0 := (mem_filter.mp (mem_filter.mp hy).1).2.1
    have hpm : a * x = a * y ∨ a * x = -(a * y) := by
      dsimp at heq
      split_ifs at heq
      · exact Or.inl heq
      · exact Or.inr heq
      · exact Or.inr (by linear_combination -heq)
      · exact Or.inl (neg_injective heq)
    rcases hpm with h | h
    · exact mul_left_cancel₀ ha h
    · exfalso
      have hxy : x = -y := mul_left_cancel₀ ha (by rw [h, mul_neg])
      have hval := congrArg ZMod.val hxy
      rw [neg_val_eq hy0] at hval
      have := ZMod.val_lt y
      omega
  have hmul_img : Q_odd.image (fun x => if (a * x).val % 2 = 1 then a * x else -(a * x)) = T :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hmul_mem)
      (by rw [Finset.card_image_of_injOn hmul_inj, hQodd_card, hTcard])
  have hprod_T : ∏ y ∈ T, y =
      (-1 : ZMod p) ^ ((p - 1) / 4 - cnt) * a ^ ((p - 1) / 4) * ∏ x ∈ Q_odd, x := by
    rw [← hmul_img, Finset.prod_image hmul_inj]
    have hfactor : ∀ x ∈ Q_odd, (if (a * x).val % 2 = 1 then a * x else -(a * x)) =
        (if (a * x).val % 2 = 1 then (1 : ZMod p) else -1) * (a * x) := fun x _ => by
      split_ifs <;> ring
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, hQodd_card, Finset.prod_ite, Finset.prod_const_one, one_mul,
      Finset.prod_const, mul_assoc]
    congr 2
    have hcnt_add : (Q_odd.filter fun x => (a * x).val % 2 = 1).card +
        (Q_odd.filter fun x => ¬ (a * x).val % 2 = 1).card = Q_odd.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
      congr 1; ext x; simp only [mem_union, mem_filter]; tauto
    rw [hQodd_card] at hcnt_add
    omega
  have hcnt_le : cnt ≤ (p - 1) / 4 := by
    rw [← hQodd_card]; exact Finset.card_filter_le _ _
  have hkey : (-a) ^ ((p - 1) / 4) * ∏ x ∈ Q_odd, x = (-1 : ZMod p) ^ residueSum p a * ∏ y ∈ T, y := by
    rw [hprod_T, neg_one_pow_eq (residueSum p a) cnt hres_mod, neg_eq_neg_one_mul a, mul_pow]
    have hsign : (-1 : ZMod p) ^ cnt * (-1 : ZMod p) ^ ((p - 1) / 4 - cnt) =
        (-1 : ZMod p) ^ ((p - 1) / 4) := by
      rw [← pow_add, show cnt + ((p - 1) / 4 - cnt) = (p - 1) / 4 by omega]
    linear_combination (a ^ ((p - 1) / 4) * ∏ x ∈ Q_odd, x) * hsign.symm
  have hleg : legendreSym p (a.val : ℤ) = if IsSquare a then 1 else -1 := by
    have ha_int : ((a.val : ℤ) : ZMod p) = a := by simp
    by_cases hsa : IsSquare a
    · rw [if_pos hsa]
      exact (legendreSym.eq_one_iff p (by rwa [ha_int])).mpr (by rwa [ha_int])
    · rw [if_neg hsa]
      exact (legendreSym.eq_neg_one_iff p).mpr (by rwa [ha_int])
  by_cases hsa : IsSquare a
  · rw [hleg, if_pos hsa]
    have hT_eq : T = Q_odd := if_pos hsa
    rw [hT_eq] at hkey
    have hexp : ((1 - (1 : ℤ)) / 2).toNat = 0 := by decide
    rw [hexp, pow_zero, one_mul]
    exact mul_right_cancel₀ hQodd_prod_ne hkey
  · rw [hleg, if_neg hsa]
    have hT_eq : T = N_odd := if_neg hsa
    rw [hT_eq, hNodd_prod] at hkey
    have hexp : ((1 - (-1 : ℤ)) / 2).toNat = 1 := by decide
    rw [hexp, pow_one]
    exact mul_right_cancel₀ hQodd_prod_ne (by linear_combination hkey)

end OMA.P_mo_292841

theorem OMA.solution : type_of% @OMA.S_mo_292841.main := OMA.P_mo_292841.main_proof
