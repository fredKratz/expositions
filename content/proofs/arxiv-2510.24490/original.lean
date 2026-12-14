/-
SPDX-License-Identifier: Apache-2.0
Formal statement by romechenko (upstream commit 9f9776e119fc60334441425b8caa28ea039cfdeb).
Proof from @aliuyar1234 (PR #184578, commit f8f9b1999cda7afdac18c72cb1bc86382e5a703f).
Source: https://github.com/lefttosolve2/open-math-agents/blob/f8f9b1999cda7afdac18c72cb1bc86382e5a703f/proofs/arxiv-2510.24490.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_arxiv_2510_24490

namespace KRRect

open OMA.S_arxiv_2510_24490

noncomputable def unity (d : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / d)

theorem unity_primitive {d : ℕ} (hd : 0 < d) : IsPrimitiveRoot (unity d) d :=
  Complex.isPrimitiveRoot_exp d hd.ne'

theorem power_order {d : ℕ} (hd : 0 < d) (j : ℕ) :
    IsPrimitiveRoot (unity d ^ j) (d / d.gcd j) := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  rw [(unity_primitive hd).isOfFinOrder hd.ne' |>.orderOf_pow, ← (unity_primitive hd).eq_orderOf]

theorem fourier_phase (d a j : ℕ) :
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * ((a*j : ℕ) : ℂ) / d) =
      ((unity d ^ a)⁻¹) ^ j := by
  rw [inv_pow, ← pow_mul, unity, ← Complex.exp_nat_mul, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

theorem residue_kernel {d a : ℕ} (hd : 0 < d) (ha : a < d) (e : ℕ) :
    (∑ j ∈ Finset.range d, ((unity d ^ a)⁻¹) ^ j * (unity d ^ j) ^ e) =
      if e % d = a then (d : ℂ) else 0 := by
  let z := unity d
  have hz : IsPrimitiveRoot z d := unity_primitive hd
  have hne : z ≠ 0 := Complex.exp_ne_zero _
  have eqpow : z ^ e = z ^ a ↔ e % d = a := by
    rw [hz.isOfFinOrder hd.ne' |>.pow_eq_pow_iff_modEq, ← hz.eq_orderOf]
    simp [Nat.ModEq, Nat.mod_eq_of_lt ha]
  change (∑ j ∈ Finset.range d, (z ^ a)⁻¹ ^ j * (z ^ j) ^ e) = _
  simp_rw [← pow_mul, Nat.mul_comm _ e, pow_mul z e, ← mul_pow]
  by_cases h : e % d = a
  · simp [eqpow.mpr h, h, hne]
  · have h1 : (z ^ a)⁻¹ * z ^ e ≠ 1 := by
      simpa [inv_mul_eq_one₀ (pow_ne_zero a hne), eq_comm] using mt eqpow.mp h
    have hpow : ((z ^ a)⁻¹ * z ^ e) ^ d = 1 := by
      rw [mul_pow, inv_pow, ← pow_mul, Nat.mul_comm a d, pow_mul, hz.pow_eq_one,
        ← pow_mul, Nat.mul_comm e d, pow_mul, hz.pow_eq_one]
      simp
    rw [if_neg h, geom_sum_eq h1, hpow]
    simp

theorem fourier_project {α : Type*} [Fintype α] {d a : ℕ} (hd : 0 < d) (ha : a < d)
    (e : α → ℕ) (w : α → ℂ) :
    (∑ t, if e t % d = a then w t else 0) =
      (∑ j ∈ Finset.range d, ((unity d ^ a)⁻¹) ^ j *
        ∑ t, (unity d ^ j) ^ e t * w t) / d := by
  apply (eq_div_iff (Nat.cast_ne_zero.mpr hd.ne')).2
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.sum_mul, residue_kernel hd ha]
  split <;> simp [mul_comm]

end KRRect

namespace KRRect

open OMA.S_arxiv_2510_24490

abbrev Words := List (Rectangle × List ℕ)

theorem charge_shift (q : ℂ) (u : Words) (i j : ℕ) (h : q ^ i = q ^ j) :
    q ^ semichargeFrom i u = q ^ semichargeFrom j u := by
  induction u generalizing i j with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t =>
      simp only [semichargeFrom, pow_add]
      rw [ih (i+1) (j+1) (by simp [pow_succ, h])]
      split <;> simp [pow_mul, h]

theorem charge_cut (q : ℂ) (u v : Words) (k : ℕ) (h : q ^ (k + u.length) = 1) :
    q ^ semichargeFrom (k+1) (u ++ v) =
      q ^ semichargeFrom (k+1) u * q ^ semichargeFrom 1 v := by
  induction u generalizing k with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at h
    simpa [semichargeFrom] using charge_shift q v (k+1) 1 (by simp [pow_succ,h])
  | cons a t ih =>
    cases t with
    | nil =>
      change q ^ (k+1) = 1 at h
      cases v with
      | nil => simp [semichargeFrom]
      | cons b v =>
        simp only [List.cons_append, List.nil_append, semichargeFrom, pow_add, pow_zero, one_mul]
        rw [charge_shift q (b::v) (k+1+1) 1 (by simp [pow_succ, h])]
        split <;> simp [pow_mul,h]
    | cons b t =>
      simp only [List.cons_append, semichargeFrom, pow_add]
      have h' : q ^ (k+1+(b::t).length) = 1 := by
        convert h using 2
        simp [Nat.add_comm,Nat.add_left_comm]
      rw [mul_assoc]
      exact congrArg (_ * ·) (ih (k+1) h')

noncomputable def weight {v : ℕ} {S : Rectangle} (x : Fin v → ℂ) (T : Filling v S) : ℂ := by
  classical
  exact if IsSemistandard T then ∏ r, ∏ c, x (T r c) else 0

noncomputable def draw {v : ℕ} (x : Fin v → ℂ) (L : List Rectangle) (f : Words → ℂ) : ℂ :=
  ∑ T : TensorFilling v L, (∏ j, weight x (T j)) * f (tensorWords T)

theorem draw_nil {v : ℕ} (x : Fin v → ℂ) (f : Words → ℂ) : draw x [] f = f [] := by
  simp [draw, tensorWords]

theorem draw_cons {v : ℕ} (x : Fin v → ℂ) (S : Rectangle) (L : List Rectangle)
    (f : Words → ℂ) :
    draw x (S::L) f = ∑ T : Filling v S, weight x T *
      draw x L (fun w => f ((S,rowWord T)::w)) := by
  classical
  let e := Fin.consEquiv (fun j : Fin (L.length+1) => Filling v ((S::L).get j))
  unfold draw
  refine (e.sum_comp (fun T : TensorFilling v (S::L) => (∏ j, weight x (T j)) * f (tensorWords T))).symm.trans ?_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro T _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro U _
  change (∏ j : Fin (L.length+1), weight x ((Fin.cons (α := fun j => Filling v ((S::L).get j)) T U) j)) * _ = _
  rw [Fin.prod_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ, mul_assoc]
  congr 2
  apply congrArg f
  change tensorWords (R := S::L) (Fin.cons T U) = _
  simp [tensorWords, List.finRange_succ, Function.comp_def]

theorem draw_append {v : ℕ} (x : Fin v → ℂ) (A B : List Rectangle) (f : Words → ℂ) :
    draw x (A++B) f = draw x A (fun u => draw x B (fun w => f (u++w))) := by
  induction A generalizing f with
  | nil => simp [draw_nil]
  | cons S A ih => simp only [List.cons_append, draw_cons, ih]

theorem draw_replicate {v : ℕ} (x : Fin v → ℂ) (S : Rectangle) (c : ℕ) (f : Words → ℂ) :
    draw x (List.replicate c S) f =
      ∑ T : Fin c → Filling v S, (∏ j, weight x (T j)) *
        f ((List.finRange c).map fun j => (S,rowWord (T j))) := by
  induction c generalizing f with
  | zero => simp [draw_nil]
  | succ c ih =>
    rw [List.replicate_succ, draw_cons]
    let e := Fin.consEquiv (fun _ : Fin (c+1) => Filling v S)
    refine Eq.trans ?_ (e.sum_comp _)
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro T _
    rw [ih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro U _
    simp [e,Fin.consEquiv,Fin.prod_univ_succ,List.finRange_succ,Function.comp_def,mul_assoc]

noncomputable def energySum {v : ℕ} (x : Fin v → ℂ) (q : ℂ) (A : List Rectangle) : ℂ :=
  draw x A (fun u => q ^ semichargeFrom 1 u)

theorem energy_append {v : ℕ} (x : Fin v → ℂ) (q : ℂ) (A B : List Rectangle)
    (h : q ^ A.length = 1) : energySum x q (A++B) = energySum x q A * energySum x q B := by
  unfold energySum
  rw [draw_append]
  unfold draw
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro T _
  simp_rw [charge_cut q (tensorWords T) _ 0 (by simpa [tensorWords] using h)]
  simp [Finset.mul_sum, mul_left_comm, mul_assoc]

theorem energy_nil {v : ℕ} (x : Fin v → ℂ) (q : ℂ) : energySum x q [] = 1 := by
  simp [energySum,draw_nil,semichargeFrom]

theorem energy_one {v : ℕ} (x : Fin v → ℂ) (q : ℂ) (S : Rectangle) :
    energySum x q [S] = rectangularSchur S x := by
  classical
  simp [energySum,draw_cons,draw_nil,semichargeFrom,weight,rectangularSchur]

theorem energy_replicate {v c : ℕ} (x : Fin v → ℂ) {q : ℂ} (hq : q ^ c = 1)
    (S : Rectangle) (b : ℕ) :
    energySum x q (List.replicate (b*c) S) = energySum x q (List.replicate c S) ^ b := by
  induction b with
  | zero => simp [energy_nil]
  | succ b ih =>
    rw [Nat.succ_mul, Nat.add_comm, List.replicate_add, energy_append, ih, pow_succ']
    simpa using hq

theorem energy_groups {ι : Type*} {v c : ℕ} (x : Fin v → ℂ) {q : ℂ} (hq : q ^ c = 1)
    (R : ι → Rectangle) (m : ι → ℕ) (hm : ∀ i, c ∣ m i) (l : List ι) :
    energySum x q (l.flatMap fun i => List.replicate (m i) (R i)) =
      (l.map fun i => energySum x q (List.replicate c (R i)) ^ (m i / c)).prod := by
  induction l with
  | nil => simp [energy_nil]
  | cons i l ih =>
    simp only [List.flatMap_cons, List.map_cons, List.prod_cons]
    have hm' := Nat.div_mul_cancel (hm i)
    rw [energy_append, ih, ← hm', energy_replicate x hq, hm']
    rw [List.length_replicate, ← hm', mul_comm, pow_mul,hq,one_pow]

end KRRect

namespace KRRect

open OMA.S_arxiv_2510_24490

private theorem gcd_list (l : List ℕ) (u : ℕ) :
    l.foldl Nat.gcd u ∣ u ∧ ∀ t ∈ l, l.foldl Nat.gcd u ∣ t := by
  induction l generalizing u with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h,h'⟩ := ih (u.gcd a)
    exact ⟨h.trans (Nat.gcd_dvd_left ..), fun t ht => (List.mem_cons.mp ht).elim
      (fun he => he ▸ h.trans (Nat.gcd_dvd_right ..)) (h' t)⟩

theorem gcd_dvd_m {k : ℕ} (m : Fin k → ℕ) (i : Fin k) : multiplicityGcd m ∣ m i :=
  (gcd_list _ 0).2 _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)

def BlockIdentity : Prop :=
  ∀ (R : Rectangle), 0 < R.1 → 0 < R.2 → ∀ c : ℕ, 2 ≤ c → ∀ q : ℂ,
    IsPrimitiveRoot q c → ∀ (v : ℕ) (x : Fin v → ℂ),
    energySum x q (List.replicate c R) = rectangularSchur R (fun b => x b ^ c)

def CharacterIdentity : Prop :=
  ∀ (L : List Rectangle) (d a v : ℕ) (x : Fin v → ℂ),
    componentCharacter L d a x = ∑ T : TensorFilling v L,
      if semichargeFrom 1 (tensorWords T) % d = a then ∏ j, weight x (T j) else 0

theorem outer_at (hstd : CharacterIdentity) {k v a : ℕ} (R : Fin k → Rectangle)
    (m : Fin k → ℕ) (ha : a < multiplicityGcd m) (x : Fin v → ℂ)
    (hblock : ∀ i c, 2 ≤ c → c ∣ multiplicityGcd m → ∀ q : ℂ, IsPrimitiveRoot q c →
      energySum x q (List.replicate c (R i)) = rectangularSchur (R i) (fun b => x b ^ c)) :
    componentCharacter (groupedShapes R m) (multiplicityGcd m) a x =
      cyclicPlethysm R m (multiplicityGcd m) a x := by
  let d := multiplicityGcd m
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le a) ha
  rw [hstd, fourier_project hd ha]
  unfold cyclicPlethysm
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [fourier_phase]
  congr 1
  let t := d.gcd j
  let c := d / t
  let q := unity d ^ j
  have ht : 0 < t := Nat.gcd_pos_of_pos_left j hd
  have htd : t ∣ d := Nat.gcd_dvd_left ..
  have hct : c*t = d := Nat.div_mul_cancel htd
  have hc : 0 < c := Nat.div_pos (Nat.le_of_dvd hd htd) ht
  have hq : IsPrimitiveRoot q c := power_order hd j
  have hcm (i : Fin k) : c ∣ m i := (Dvd.intro t hct).trans (gcd_dvd_m m i)
  change (∑ T : TensorFilling v (groupedShapes R m),
    q ^ semichargeFrom 1 (tensorWords T) * ∏ j, weight x (T j)) =
      (∏ i, rectangularSchur (R i) (fun b => x b ^ c) ^ (m i / d)) ^ t
  calc
    _ = energySum x q (groupedShapes R m) := by simp only [energySum,draw,mul_comm]
    _ = ∏ i, energySum x q (List.replicate c (R i)) ^ (m i / c) := by
      rw [Fin.prod_univ_def]
      exact energy_groups x hq.pow_eq_one R m hcm _
    _ = _ := by
      rw [← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro i _
      have hR : energySum x q (List.replicate c (R i)) =
          rectangularSchur (R i) (fun b => x b ^ c) := by
        by_cases h : c = 1
        · simp [h, energy_one]
        · exact hblock i c (by omega) (Dvd.intro t hct) q hq
      rw [hR, ← pow_mul]
      congr 1
      apply Nat.eq_of_mul_eq_mul_right hc
      rw [Nat.div_mul_cancel (hcm i), Nat.mul_assoc, Nat.mul_comm t c, hct,
        Nat.div_mul_cancel (gcd_dvd_m m i)]

theorem outer_reduction (hstd : CharacterIdentity) (hblock : BlockIdentity) :
    type_of% @OMA.S_arxiv_2510_24490.main := by
  intro k _ R m _ hm a ha v x
  exact outer_at hstd R m ha x fun i c hc _ q hq =>
    hblock (R i) (hm i).1 (hm i).2.1 c hc q hq v x

end KRRect

namespace KRRect

open OMA.S_arxiv_2510_24490
open scoped Classical

def singleBlockEnergy {v c : ℕ} {S : Rectangle} (T : Fin c → Filling v S) :=
  semichargeFrom 1 ((List.finRange c).map fun j => (S,rowWord (T j)))

theorem block_sum {v : ℕ} (x : Fin v → ℂ) (S : Rectangle) (q : ℂ) (c : ℕ) :
    energySum x q (List.replicate c S) =
      ∑ T : Fin c → Filling v S, if ∀ j, IsSemistandard (T j) then
        q ^ singleBlockEnergy T * ∏ j, ∏ r, ∏ b, x (T j r b) else 0 := by
  rw [energySum,draw_replicate]
  apply Finset.sum_congr rfl
  intro T _
  by_cases h : ∀ j, IsSemistandard (T j)
  · simp [weight,h,singleBlockEnergy,mul_comm]
  · obtain ⟨j,hj⟩ := Classical.not_forall.mp h
    have hz : (∏ i, weight x (T i)) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by simp [weight,hj])
    simp [h,hz]

private theorem no_filling {v : ℕ} {S : Rectangle} (hv : v < S.1) (hs : 0 < S.2)
    (T : Filling v S) : ¬ IsSemistandard T := by
  intro h
  let c : Fin S.2 := ⟨0,hs⟩
  have hh : StrictMono (fun r => T r c) := fun _ _ hab => h.2 _ _ c hab
  have := Fintype.card_le_of_injective _ hh.injective
  simp at this
  omega

theorem small_alphabet {v c : ℕ} {S : Rectangle} (hv : v < S.1) (hs : 0 < S.2)
    (hc : 0 < c) (x : Fin v → ℂ) (q : ℂ) :
    energySum x q (List.replicate c S) = rectangularSchur S (fun b => x b ^ c) := by
  rw [block_sum]
  have h (T : Fin c → Filling v S) : ¬ ∀ j, IsSemistandard (T j) :=
    fun ht => no_filling hv hs _ (ht ⟨0,hc⟩)
  simp only [if_neg (h _),Finset.sum_const_zero]
  simp [rectangularSchur,no_filling hv hs]

def PrimitiveRectangleIdentity : Prop :=
  ∀ (r s c : ℕ), 0 < r → 0 < s → 2 ≤ c → ∀ q : ℂ,
    q ^ c = 1 → (∀ j : ℕ, 0 < j → j < c → q ^ j ≠ 1) →
    ∀ (v : ℕ), r ≤ v → ∀ x : Fin v → ℂ,
      (∑ T : Fin c → Filling v (r,s), if ∀ j, IsSemistandard (T j) then
        q ^ singleBlockEnergy T * ∏ j, ∏ a, ∏ b, x (T j a b) else 0) =
      rectangularSchur (r,s) (fun b => x b ^ c)

theorem block_of_primitive (h : PrimitiveRectangleIdentity) : BlockIdentity := by
  rintro ⟨r,s⟩ hr hs c hc q hq v x
  by_cases hv : r ≤ v
  · rw [block_sum]
    exact h r s c hr hs hc q hq.pow_eq_one ((IsPrimitiveRoot.iff (by omega)).mp hq).2 v hv x
  · exact small_alphabet (Nat.lt_of_not_ge hv) hs (by omega) x q

end KRRect

namespace KRRect

open OMA.S_arxiv_2510_24490

def fiber (f : ℕ → ℕ) (z : ℕ) (u : List ℕ) := u.filter (fun b => f b == z)

def Stable (f : ℕ → ℕ) (u : List ℕ) := ∀ z, (fiber f z u).Pairwise (· ≤ ·)

private theorem fiber_append (f : ℕ → ℕ) (z : ℕ) (u v : List ℕ) :
    fiber f z (u++v) = fiber f z u ++ fiber f z v := List.filter_append u v

theorem bump_split (a : ℕ) (u : List ℕ) :
    ∃ p t, u = p ++ t ∧ (∀ b ∈ p, b ≤ a) ∧ (∀ b ∈ t.head?, a < b) := by
  induction u with
  | nil => exact ⟨[],[],by simp⟩
  | cons b u ih =>
    by_cases h : a < b
    · exact ⟨[], b::u, by simp [h]⟩
    · obtain ⟨p,t,rfl,hp,ht⟩ := ih
      exact ⟨b::p,t,rfl,by simpa only [List.mem_cons,forall_eq_or_imp] using And.intro (Nat.le_of_not_gt h) hp,ht⟩

theorem bump_prefix (a : ℕ) (p t : List ℕ) (hp : ∀ b ∈ p, b ≤ a) :
    bump a (p++t) = (p++(bump a t).1,(bump a t).2) := by
  induction p with
  | nil => simp
  | cons b p ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hp
    simp [bump, Nat.not_lt_of_ge hp.1, ih hp.2]

private theorem bump_stable {f : ℕ → ℕ} (hf : Monotone f) (a : ℕ) (u : List ℕ)
    (hu : u.Pairwise (· ≤ ·)) (ha : ∀ b ∈ u, f b = f a → b ≤ a) :
    let (u',o) := bump a u
    bump (f a) (u.map f) = (u'.map f,o.map f) ∧ u'.Pairwise (· ≤ ·) ∧
      ∀ z, fiber f z (o.toList ++ u') = fiber f z (u++[a]) := by
  obtain ⟨p,t,rfl,hp,ht⟩ := bump_split a u
  have hp' : ∀ b ∈ p.map f, b ≤ f a := by
    simpa using fun i hi => hf (hp i hi)
  rw [bump_prefix a p t hp,List.map_append,bump_prefix (f a) _ _ hp']
  cases t with
  | nil =>
    simp_all [bump,List.pairwise_append]
  | cons b t =>
    have hab : a < b := ht b (by simp)
    have hab' : f a < f b := lt_of_le_of_ne (hf hab.le) (fun h => hab.not_ge (ha b (by simp) h.symm))
    obtain ⟨hps,hbt,_⟩ := List.pairwise_append.mp hu
    obtain ⟨hb,hts⟩ := List.pairwise_cons.mp hbt
    simp only [List.map_cons,bump,if_pos hab,if_pos hab',List.map_append,Option.map_some,
      true_and,Option.toList_some,List.singleton_append]
    refine ⟨List.pairwise_append.mpr ⟨hps,List.pairwise_cons.mpr
      ⟨fun i hi => hab.le.trans (hb i hi),hts⟩,?_⟩,?_⟩
    · intro i hi j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hp i hi
      · exact (hp i hi).trans (hab.le.trans (hb j hj))
    · intro z
      by_cases hza : f a = z
      · have hbz : f b ≠ z := by omega
        have htz : fiber f z t = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro i hi
          have := hf (hb i hi)
          simp only [beq_iff_eq]
          omega
        unfold fiber at htz
        simp [fiber,hza,hbz,htz]
      · by_cases hzb : f b = z
        · have hpz : fiber f z p = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro i hi
            have := hf (hp i hi)
            simp only [beq_iff_eq]
            omega
          unfold fiber at hpz
          simp [fiber,hza,hzb,hpz]
        · simp [fiber,hza,hzb]

theorem bump_sorted (a : ℕ) (u : List ℕ) (hu : u.Pairwise (· ≤ ·)) :
    (bump a u).1.Pairwise (· ≤ ·) := by
  have hh := bump_stable monotone_id a u hu (fun _ _ h => le_of_eq h)
  obtain ⟨r,o,h⟩ : ∃ r o, bump a u = (r,o) := ⟨_,_,rfl⟩
  rw [h] at hh ⊢
  exact hh.2.1

def reading : List (List ℕ) → List ℕ
  | [] => []
  | r :: rs => reading rs ++ r

private theorem stable_left {f : ℕ → ℕ} {u v : List ℕ} (h : Stable f (u++v)) : Stable f u :=
  fun z => (List.pairwise_append.mp (fiber_append f z u v ▸ h z)).1

private theorem insert_stable {f : ℕ → ℕ} (hf : Monotone f) (a : ℕ) (rows : List (List ℕ))
    (hs : ∀ u ∈ rows, u.Pairwise (· ≤ ·)) (ha : Stable f (reading rows ++ [a])) :
    rowInsert (f a) (rows.map (List.map f)) = (rowInsert a rows).map (List.map f) ∧
      (∀ u ∈ rowInsert a rows, u.Pairwise (· ≤ ·)) ∧ ∀ z,
      fiber f z (reading (rowInsert a rows)) = fiber f z (reading rows ++ [a]) := by
  induction rows generalizing a with
  | nil => simp [rowInsert,reading]
  | cons u rs ih =>
    have hu := bump_stable hf a u (hs u (by simp)) (by
      intro b hb he
      have hh := ha (f a)
      rw [fiber_append,List.pairwise_append] at hh
      apply hh.2.2 b _ a _
      · simp [fiber,reading,hb,he]
      · simp [fiber])
    obtain ⟨r,o,h⟩ : ∃ r o, bump a u = (r,o) := ⟨_,_,rfl⟩
    rw [h] at hu
    obtain ⟨hm,hsr,hz⟩ := hu
    have hrs : ∀ t ∈ rs, t.Pairwise (· ≤ ·) := fun t ht => hs t (by simp [ht])
    have he (z : ℕ) : fiber f z (reading rs ++ (o.toList ++ r)) =
        fiber f z (reading (u::rs) ++ [a]) := by
      rw [reading,List.append_assoc,fiber_append, hz, ← fiber_append]
    cases o with
    | none =>
      simpa [rowInsert,h,hm,reading,hsr,hrs] using
        (show (∀ t ∈ rs, t.Pairwise (· ≤ ·)) ∧
          ∀ z, fiber f z (reading rs ++ r) = fiber f z ((reading rs ++ u) ++ [a]) from
            ⟨hrs, fun z => by simpa [reading] using he z⟩)
    | some b =>
      have h' : Stable f ((reading rs ++ [b]) ++ r) := by
        intro z
        simpa only [List.append_assoc,List.singleton_append,Option.toList_some] using
          (he z ▸ ha z : (fiber f z (reading rs ++ ((some b).toList ++ r))).Pairwise (· ≤ ·))
      obtain ⟨hbm,hbs,hbz⟩ := ih b hrs (stable_left h')
      simp only [rowInsert,h,hm,Option.map_some,List.map_cons,List.mem_cons,forall_eq_or_imp]
      refine ⟨by rw [hbm],⟨hsr,hbs⟩,?_⟩
      intro z
      rw [reading,fiber_append,hbz,← fiber_append,List.append_assoc]
      exact he z

theorem insertion_destandardize {f : ℕ → ℕ} (hf : Monotone f) (u : List ℕ)
    (hu : Stable f u) :
    (u.map f).foldl (fun rows a => rowInsert a rows) [] =
      (u.foldl (fun rows a => rowInsert a rows) []).map (List.map f) := by
  suffices H : ∀ rows : List (List ℕ), (∀ r ∈ rows, r.Pairwise (· ≤ ·)) →
      Stable f (reading rows ++ u) →
      (u.map f).foldl (fun rs a => rowInsert a rs) (rows.map (List.map f)) =
      (u.foldl (fun rs a => rowInsert a rs) rows).map (List.map f) by
    exact H [] (by simp) (by simpa [reading] using hu)
  clear hu
  induction u with
  | nil => simp
  | cons a u ih =>
    intro rows hs h
    have ha : Stable f ((reading rows ++ [a]) ++ u) := by simpa [List.append_assoc] using h
    obtain ⟨hm,hs',hz⟩ := insert_stable hf a rows hs (stable_left ha)
    simp only [List.map_cons,List.foldl_cons,hm]
    apply ih _ hs'
    intro z
    rw [fiber_append,hz,← fiber_append]
    exact ha z

theorem localCharge_destandardize {f : ℕ → ℕ} (hf : Monotone f) (height : ℕ)
    (u v : List ℕ) (h : Stable f (u++v)) :
    localCharge height (u.map f) (v.map f) = localCharge height u v := by
  simp only [localCharge, ← List.map_append, insertion_destandardize hf _ h,
    ← List.map_drop, List.map_map]
  simp [Function.comp_def]

def insertWord (rows : List (List ℕ)) (u : List ℕ) :=
  u.foldl (fun rs a => rowInsert a rs) rows

private theorem sweep (p u v : List ℕ) (rows : List (List ℕ))
    (h : List.Forall₂ (· < ·) u v) (hs : (p++u).Pairwise (· ≤ ·)) :
    insertWord ((p++v)::rows) u = (p++u)::insertWord rows v := by
  induction h generalizing p rows with
  | nil => simp [insertWord]
  | @cons a b u v hab huv ih =>
    have hp : ∀ i ∈ p, i ≤ a := fun i hi => (List.pairwise_append.mp hs).2.2 i hi a (by simp)
    have hb := bump_prefix a p (b::v) hp
    simp only [bump,if_pos hab] at hb
    change insertWord (rowInsert a ((p++b::v)::rows)) u = (p++a::u)::insertWord (rowInsert b rows) v
    rw [rowInsert,hb]
    simpa [List.append_assoc] using ih (p++[a]) (rowInsert b rows) (by simpa [List.append_assoc] using hs)

theorem append_sorted_row (p u : List ℕ) (hs : (p++u).Pairwise (· ≤ ·)) :
    insertWord [p] u = [p++u] := by
  induction u generalizing p with
  | nil => simp [insertWord]
  | cons a u ih =>
    have hp : ∀ i ∈ p, i ≤ a := fun i hi => (List.pairwise_append.mp hs).2.2 i hi a (by simp)
    have hb : bump a p = (p++[a],none) := by simpa [bump] using bump_prefix a p [] hp
    change insertWord (rowInsert a [p]) u = _
    rw [rowInsert,hb]
    simpa [List.append_assoc] using ih (p++[a]) (by simpa [List.append_assoc] using hs)

private theorem insert_above (r : List ℕ) (rs : List (List ℕ))
    (hs : ∀ u ∈ r::rs, u.Pairwise (· ≤ ·) ∧ u ≠ [])
    (hc : (r::rs).Pairwise (List.Forall₂ (· < ·))) :
    insertWord rs r = r::rs := by
  induction rs generalizing r with
  | nil =>
    cases r with
    | nil => exact False.elim ((hs [] (by simp)).2 rfl)
    | cons a u =>
      exact append_sorted_row [a] u (hs (a::u) (by simp)).1
  | cons t ts ih =>
    have ht := List.pairwise_cons.mp hc
    have hh := sweep [] r t ts (ht.1 t (by simp)) (hs r (by simp)).1
    rw [ih t (fun u hu => hs u (List.mem_cons_of_mem _ hu)) ht.2] at hh
    exact hh

theorem read_rect (rs : List (List ℕ))
    (hs : ∀ u ∈ rs, u.Pairwise (· ≤ ·) ∧ u ≠ [])
    (hc : rs.Pairwise (List.Forall₂ (· < ·))) :
    insertWord [] (reading rs) = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change insertWord [] (reading rs ++ r) = _
    rw [show insertWord [] (reading rs ++ r) = insertWord (insertWord [] (reading rs)) r from
      List.foldl_append, ih (fun u hu => hs u (List.mem_cons_of_mem _ hu)) (List.pairwise_cons.mp hc).2]
    exact insert_above r rs hs hc

theorem rowWord_inserts {v : ℕ} {S : Rectangle} (T : Filling v S) (h : IsSemistandard T)
    (hw : 0 < S.2) : insertWord [] (rowWord T) =
      (List.finRange S.1).map (fun r => (List.finRange S.2).map (fun c => (T r c).val)) := by
  let row (r : Fin S.1) := (List.finRange S.2).map (fun c => (T r c).val)
  have read_eq (l : List (Fin S.1)) : reading (l.map row) = l.reverse.flatMap row := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [reading,ih]
  change insertWord [] ((List.finRange S.1).reverse.flatMap row) = _
  rw [← read_eq]
  apply read_rect
  · intro u hu
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hu
    constructor
    · apply List.pairwise_map.mpr
      exact (List.sortedLT_finRange _).pairwise.imp fun hij => h.1 _ _ _ hij.le
    · intro he
      have := congrArg List.length he
      simp [row] at this
      omega
  · apply List.pairwise_map.mpr
    apply (List.sortedLT_finRange _).pairwise.imp
    intro r s hrs
    simp only [row,List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
    exact fun c _ => h.2 r s c hrs

end KRRect

namespace KRRect

open OMA.S_arxiv_2510_24490

inductive Above : List ℕ → List ℕ → Prop
  | nil (u) : Above u []
  | cons {x y u v} : x < y → Above u v → Above (x::u) (y::v)

theorem bump_bounds (a : ℕ) (r : List ℕ) :
    (bump a r).1 ≠ [] ∧ ∀ b ∈ (bump a r).2,
      a < b ∧ ∃ x t, (bump a r).1 = x::t ∧ x < b := by
  induction r with
  | nil => simp [bump]
  | cons x r ih =>
    by_cases h : a < x
    · simp [bump,h]
    · simp only [bump,if_neg h]
      refine ⟨by simp,?_⟩
      intro b hb
      obtain ⟨hab,_⟩ := ih.2 b hb
      exact ⟨hab,x,_,rfl,(Nat.le_of_not_gt h).trans_lt hab⟩

private theorem above_after {r s : List ℕ} (hrs : Above r s) (a : ℕ) :
    Above (bump a r).1 s ∧ ∀ b ∈ (bump a r).2, Above (bump a r).1 (bump b s).1 := by
  induction hrs with
  | nil r =>
    refine ⟨.nil _,?_⟩
    intro b hb
    obtain ⟨x,t,hx,hxb⟩ := ((bump_bounds a r).2 b hb).2
    rw [hx]
    exact .cons hxb (.nil _)
  | @cons x y r s hxy hrs ih =>
    by_cases h : a < x
    · simp only [bump,if_pos h,Option.mem_def,Option.some.injEq,forall_eq']
      exact ⟨.cons (h.trans hxy) hrs, by simpa [bump,hxy] using Above.cons h hrs⟩
    · simp only [bump,if_neg h]
      refine ⟨.cons hxy ih.1,?_⟩
      intro b hb
      by_cases hby : b < y
      · have hxb := (Nat.le_of_not_gt h).trans_lt ((bump_bounds a r).2 b hb).1
        simpa [bump,hby] using Above.cons hxb ih.1
      · simpa [bump,hby] using Above.cons hxy (ih.2 b hb)

theorem bump_path {r s : List ℕ} (hrs : Above r s) (a b : ℕ) (hb : b ∈ (bump a r).2) :
    s.findIdx (fun y => decide (b < y)) ≤ r.findIdx (fun x => decide (a < x)) := by
  induction hrs with
  | nil => simp
  | @cons x y r s hxy _ ih =>
    by_cases h : a < x
    · simp [bump,h] at hb
      subst b
      simp [List.findIdx_cons,h,hxy]
    · have h' : b ∈ (bump a r).2 := by simpa [bump,h] using hb
      by_cases hby : b < y
      · simp [List.findIdx_cons,hby]
      · simpa [List.findIdx_cons,h,hby] using ih h'

def Tableau : List (List ℕ) → Prop
  | [] => True
  | r :: rs => r ≠ [] ∧ r.Pairwise (· ≤ ·) ∧ (∀ s ∈ rs.head?, Above r s) ∧ Tableau rs

theorem tableau_insert (a : ℕ) (rs : List (List ℕ)) (ht : Tableau rs) :
    Tableau (rowInsert a rs) := by
  induction rs generalizing a with
  | nil => simp [rowInsert,Tableau]
  | cons r rs ih =>
    obtain ⟨_,hs,hab,ht⟩ := ht
    obtain ⟨u,o,hu⟩ : ∃ u o, bump a r = (u,o) := ⟨_,_,rfl⟩
    have hu' := (bump_bounds a r).1
    have hsort := bump_sorted a r hs
    rw [hu] at hu' hsort
    rw [rowInsert,hu]
    refine ⟨hu',hsort,?_,?_⟩
    · cases o with
      | none =>
        intro s hs
        simpa [hu] using (above_after (hab s hs) a).1
      | some b =>
        have hb : b ∈ (bump a r).2 := by simp [hu]
        cases rs with
        | nil =>
          obtain ⟨x,t,hx,hxb⟩ := ((bump_bounds a r).2 b hb).2
          simp [hu] at hx
          subst u
          simpa [rowInsert] using Above.cons hxb (Above.nil t)
        | cons s rs =>
          have hh := (above_after (hab s (by simp)) a).2 b hb
          simpa [rowInsert,hu] using hh
    · cases o with
      | none => exact ht
      | some b => exact ih b ht

theorem insertion_tableau (w : List ℕ) : Tableau (insertWord [] w) := by
  suffices hh : ∀ rs, Tableau rs → Tableau (insertWord rs w) from hh [] trivial
  induction w with
  | nil => exact fun _ h => h
  | cons a t ih => exact fun rs h => ih _ (tableau_insert a rs h)

end KRRect

namespace KRRect

open OMA.S_arxiv_2510_24490

def low (n : ℕ) (u : List ℕ) := u.filter (fun a => decide (a < n))

def restrictRows (n : ℕ) : List (List ℕ) → List (List ℕ)
  | [] => []
  | r :: rs => if low n r = [] then [] else low n r :: restrictRows n rs

private theorem high_bump {n a : ℕ} (h : n ≤ a) (r : List ℕ) :
    low n (bump a r).1 = low n r ∧ ∀ b ∈ (bump a r).2, n ≤ b := by
  induction r with
  | nil => simp [bump,low,Nat.not_lt_of_ge h]
  | cons x r ih =>
    by_cases hx : a < x
    · simp [bump,hx,low,Nat.not_lt_of_ge h,Nat.not_lt_of_ge (h.trans hx.le),h.trans hx.le]
    · simp [bump,hx,low,List.filter_cons] at ih ⊢
      exact ⟨by rw [ih.1],ih.2⟩

private theorem high_insert {n a : ℕ} (h : n ≤ a) (rs : List (List ℕ)) :
    restrictRows n (rowInsert a rs) = restrictRows n rs := by
  induction rs generalizing a with
  | nil => simp [rowInsert,restrictRows,low,Nat.not_lt_of_ge h]
  | cons r rs ih =>
    obtain ⟨hh,hb⟩ := high_bump h r
    rw [rowInsert]
    simp only [restrictRows,hh]
    cases he : (bump a r).2 with
    | none => rfl
    | some b => rw [ih (hb b (by simp [he]))]

private theorem low_bump {n a : ℕ} (h : a < n) (r : List ℕ) (hs : r.Pairwise (· ≤ ·)) :
    bump a (low n r) =
      (low n (bump a r).1,(bump a r).2.filter (fun b => decide (b < n))) := by
  induction r with
  | nil => simp [low,bump,h]
  | cons x r ih =>
    obtain ⟨hsx,hsr⟩ := List.pairwise_cons.mp hs
    by_cases hxn : x < n
    · by_cases hx : a < x
      · simp [low,bump,h,hx,hxn,Option.filter]
      · simpa [low,bump,hx,hxn] using congrArg (fun (t : List ℕ × Option ℕ) => (x::t.1,t.2)) (ih hsr)
    · have hnil : low n r = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro i hi
        have := hsx i hi
        simp only [decide_eq_true_eq]
        omega
      have hx : a < x := by omega
      unfold low at hnil
      simp [low,bump,h,hx,hxn,hnil,Option.filter]

theorem low_above {r s : List ℕ} (h : Above r s) (n : ℕ) (hn : low n r = []) :
    low n s = [] := by
  induction h with
  | nil => rfl
  | cons hxy _ ih =>
    unfold low at hn ⊢
    simp only [List.filter_eq_nil_iff,List.mem_cons,forall_eq_or_imp,decide_eq_true_eq] at hn ⊢
    refine ⟨by omega,?_⟩
    have hh := ih (List.filter_eq_nil_iff.mpr (by simpa using hn.2))
    simpa [low] using hh

theorem low_insert {n a : ℕ} (h : a < n) (rs : List (List ℕ)) (ht : Tableau rs) :
    restrictRows n (rowInsert a rs) = rowInsert a (restrictRows n rs) := by
  induction rs generalizing a with
  | nil => simp [restrictRows,rowInsert,low,h]
  | cons r rs ih =>
    obtain ⟨_,hs,hab,ht⟩ := ht
    obtain ⟨u,o,hu⟩ : ∃ u o, bump a r = (u,o) := ⟨_,_,rfl⟩
    have hh := low_bump h r hs
    rw [hu] at hh
    have hn : low n u ≠ [] := by simpa [hh] using (bump_bounds a (low n r)).1
    rw [rowInsert,hu]
    simp only [restrictRows,if_neg hn]
    by_cases hr : low n r = []
    · have hrs : restrictRows n rs = [] := by
        cases rs with
        | nil => rfl
        | cons s rs => simp [restrictRows,low_above (hab s (by simp)) n hr]
      simp only [hr,if_true,rowInsert] at hh ⊢
      change ([a],none) = (_,_) at hh
      obtain ⟨hrow,ho⟩ := Prod.mk.inj hh
      rw [← hrow]
      cases o with
      | none => simp [hrs]
      | some b =>
        have hb : n ≤ b := by by_contra! h'; simp [Option.filter,h'] at ho
        simp [high_insert hb,hrs]
    · rw [if_neg hr,rowInsert,hh]
      congr 1
      cases o with
      | none => rfl
      | some b =>
        by_cases hb : b < n
        · simpa [Option.filter,hb] using ih hb ht
        · simpa [Option.filter,hb] using high_insert (Nat.le_of_not_gt hb) rs

theorem restrict_insertion (n : ℕ) (w : List ℕ) :
    restrictRows n (insertWord [] w) = insertWord [] (low n w) := by
  suffices hh : ∀ rs, Tableau rs → restrictRows n (insertWord rs w) =
      insertWord (restrictRows n rs) (low n w) from hh [] trivial
  induction w with
  | nil => intros; rfl
  | cons a w ih =>
    intro rs ht
    change restrictRows n (insertWord (rowInsert a rs) w) = _
    rw [ih _ (tableau_insert a rs ht)]
    by_cases ha : a < n
    · rw [low_insert ha rs ht]
      simp [low,ha,insertWord]
    · rw [high_insert (Nat.le_of_not_gt ha)]
      simp [low,ha]

end KRRect

namespace KRRect

open OMA.S_arxiv_2510_24490

private def cut (j : ℕ) (u : List ℕ) := (low j u).length

private def below (j : ℕ) : Option ℕ → ℕ
  | none => 0
  | some a => if a < j then 1 else 0

private def mark (j : ℕ) (o : Option ℕ) := if o = some j then 1 else 0

private theorem below_succ (j : ℕ) (o : Option ℕ) :
    below (j+1) o = below j o + mark j o := by
  cases o with
  | none => rfl
  | some a => simp only [below,mark,Option.some.injEq]; split_ifs <;> omega

private theorem cut_cons (j a : ℕ) (u : List ℕ) :
    cut j (a::u) = cut j u + below j (some a) := by
  by_cases h : a < j <;> simp [cut,low,below,h]

private theorem cut_step (j : ℕ) (u : List ℕ) :
    cut j u ≤ cut (j+1) u ∧ (cut j u < cut (j+1) u ↔ j ∈ u) := by
  induction u with
  | nil => simp [cut,low]
  | cons x u ih =>
    rw [cut_cons,cut_cons,below_succ]
    simp only [mark,Option.some.injEq,List.mem_cons]
    rw [← ih.2]
    have := ih.1
    split_ifs <;> omega

private theorem bump_balance (j a : ℕ) (r : List ℕ) :
    cut j (bump a r).1 + below j (bump a r).2 = cut j r + below j (some a) := by
  induction r with
  | nil => by_cases h : a < j <;> simp [bump,below,cut,low,h]
  | cons x r ih =>
    by_cases h : a < x
    · simp [bump,h,cut_cons,Nat.add_right_comm]
    · simp only [bump,if_neg h,cut_cons]
      omega

private theorem bump_hits {a j : ℕ} (h : a < j) (r : List ℕ)
    (hs : r.Pairwise (· ≤ ·)) (hj : j ∈ r) (ho : below j (bump a r).2 = 0) :
    (bump a r).2 = some j := by
  induction r with
  | nil => simp at hj
  | cons x r ih =>
    obtain ⟨hx,hr⟩ := List.pairwise_cons.mp hs
    by_cases hb : a < x
    · simp only [bump,if_pos hb,below] at ho ⊢
      have h' : x ≤ j := (List.mem_cons.mp hj).elim (fun e => e.ge) (hx j)
      split at ho <;> simp_all
      omega
    · simp only [bump,if_neg hb] at ho ⊢
      exact ih hr ((List.mem_cons.mp hj).resolve_left (by omega)) ho

private theorem row_cell (a j : ℕ) (r : List ℕ) (hs : r.Pairwise (· ≤ ·)) :
    cut (j+1) (bump a r).1 =
      max (cut (j+1) r) (cut j (bump a r).1) + mark j (some a) ∧
    mark j (bump a r).2 + cut j r =
      min (cut (j+1) r) (cut j (bump a r).1) := by
  have bal := bump_balance j a r
  have bal' := bump_balance (j+1) a r
  rw [below_succ,below_succ] at bal'
  obtain ⟨hle,hm⟩ := cut_step j r
  have hits := bump_hits (a := a) (j := j)
  have bd := (bump_bounds a r).2
  cases he : (bump a r).2 with
  | none =>
    have hh := fun (ha : a < j) (hj : j ∈ r) =>
      hits ha r hs hj (by simp [he,below])
    simp only [he,below,mark,Option.some.injEq,reduceCtorEq,if_false] at *
    rw [← hm] at hh
    by_cases h : a < j
    · have hzero : cut (j+1) r = cut j r := le_antisymm (Nat.le_of_not_gt (hh h)) hle
      split_ifs at * <;> omega
    · split_ifs at * <;> omega
  | some b =>
    have hb := (bd b (by simp [he])).1
    have hh := fun (ha : a < j) (hj : j ∈ r) (hjb : j ≤ b) =>
      hits ha r hs hj (by simp [he,below,Nat.not_lt_of_ge hjb])
    have hmemb : b ∈ r := by
      clear * - he
      induction r with
      | nil => simp [bump] at he
      | cons x r ih =>
        by_cases h : a < x
        · simpa [bump,h] using Or.inl (show b = x by simpa [bump,h] using he.symm)
        · exact List.mem_cons_of_mem _ (ih (by simpa [bump,h] using he))
    simp only [he,below,mark,Option.some.injEq] at *
    by_cases hbj : b = j
    · subst b
      have := hm.mpr hmemb
      split_ifs at * <;> omega
    · rw [← hm] at hh
      by_cases h : a < j ∧ j ≤ b
      · have hk : ¬ cut j r < cut (j+1) r := fun hk => hbj (hh h.1 hk h.2)
        split_ifs at * <;> omega
      · split_ifs at * <;> omega

private def push : Option ℕ → List (List ℕ) → List (List ℕ)
  | none, rs => rs
  | some a, rs => rowInsert a rs

private def pass : Option ℕ → List ℕ → List ℕ × Option ℕ
  | none, r => (r, none)
  | some a, r => bump a r

private theorem push_head (o : Option ℕ) (rs : List (List ℕ)) :
    (push o rs).headD [] = (pass o (rs.headD [])).1 := by
  cases o <;> cases rs <;> rfl

private theorem push_tail (o : Option ℕ) (rs : List (List ℕ)) :
    (push o rs).tail = push (pass o (rs.headD [])).2 rs.tail := by
  cases o with
  | none => rfl
  | some a =>
    cases rs with
    | nil => rfl
    | cons r rs => simp only [push,rowInsert,pass,List.tail_cons,List.headD_cons]; cases (bump a r).2 <;> rfl

private def part (j : ℕ) (rs : List (List ℕ)) : ℕ → ℕ
  | 0 => cut j (rs.headD [])
  | k+1 => part j rs.tail k

private theorem head_sorted {rs : List (List ℕ)} (hs : Tableau rs) :
    (rs.headD []).Pairwise (· ≤ ·) := by
  cases rs with
  | nil => simp
  | cons r rs => exact hs.2.1

private theorem tail_tableau {rs : List (List ℕ)} (hs : Tableau rs) : Tableau rs.tail := by
  cases rs with
  | nil => trivial
  | cons r rs => exact hs.2.2.2

private theorem top_cell (o : Option ℕ) (rs : List (List ℕ)) (hs : Tableau rs) (j : ℕ) :
    part (j+1) (push o rs) 0 = max (part (j+1) rs 0) (part j (push o rs) 0) + mark j o ∧
    mark j (pass o (rs.headD [])).2 + part j rs 0 =
      min (part (j+1) rs 0) (part j (push o rs) 0) := by
  simp only [part,push_head]
  cases o with
  | some a => exact row_cell a j _ (head_sorted hs)
  | none =>
    have := (cut_step j (rs.headD [])).1
    simp only [pass,mark,reduceCtorEq,if_false,Nat.add_zero,Nat.zero_add,max_eq_left this,min_eq_right this,and_self]

private theorem lower_cell (o : Option ℕ) (rs : List (List ℕ)) (hs : Tableau rs) (j k : ℕ) :
    part (j+1) (push o rs) (k+1) + part j rs k =
      max (part (j+1) rs (k+1)) (part j (push o rs) (k+1)) +
      min (part (j+1) rs k) (part j (push o rs) k) := by
  induction k generalizing o rs with
  | zero =>
    have h := (top_cell o rs hs j).2
    have h' := (top_cell (pass o (rs.headD [])).2 rs.tail (tail_tableau hs) j).1
    simp only [part,push_tail] at h h' ⊢
    omega
  | succ k ih =>
    simpa only [part,push_tail] using ih (pass o (rs.headD [])).2 rs.tail (tail_tableau hs)

/-- Row lengths of the prefix insertion tableau restricted to letters below the cutoff,
with missing rows assigned length zero. -/
def growth (w : List ℕ) (i j k : ℕ) : ℕ := part j (insertWord [] (w.take i)) k

private theorem prefix_step (w : List ℕ) (i : ℕ) :
    insertWord [] (w.take (i+1)) = push w[i]? (insertWord [] (w.take i)) := by
  rw [List.take_add_one]
  unfold insertWord
  rw [List.foldl_append]
  cases w[i]? <;> rfl

theorem growth_cell_zero (w : List ℕ) (i j : ℕ) :
    growth w (i+1) (j+1) 0 = max (growth w i (j+1) 0) (growth w (i+1) j 0) +
      (if w[i]? = some j then 1 else 0) := by
  simpa only [growth,prefix_step,mark] using
    (top_cell w[i]? _ (insertion_tableau (w.take i)) j).1

theorem growth_cell_succ (w : List ℕ) (i j k : ℕ) :
    growth w (i+1) (j+1) (k+1) + growth w i j k =
      max (growth w i (j+1) (k+1)) (growth w (i+1) j (k+1)) +
      min (growth w i (j+1) k) (growth w (i+1) j k) := by
  simpa only [growth,prefix_step] using
    lower_cell w[i]? _ (insertion_tableau (w.take i)) j k

private theorem part_nil (j k : ℕ) : part j [] k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

private theorem part_zero (rs : List (List ℕ)) (k : ℕ) : part 0 rs k = 0 := by
  induction k generalizing rs with
  | zero => simp [part,cut,low]
  | succ k ih => exact ih rs.tail

theorem growth_left (w : List ℕ) (j k : ℕ) : growth w 0 j k = 0 := part_nil j k

theorem growth_bottom (w : List ℕ) (i k : ℕ) : growth w i 0 k = 0 := part_zero _ k

theorem growth_transpose {w u : List ℕ} (ht : ∀ i j : ℕ, w[i]? = some j ↔ u[j]? = some i)
    (i j k : ℕ) : growth w i j k = growth u j i k := by
  induction i generalizing j k with
  | zero => rw [growth_left,growth_bottom]
  | succ i hi =>
    induction j generalizing k with
    | zero => rw [growth_bottom,growth_left]
    | succ j hj =>
      cases k with
      | zero =>
        rw [growth_cell_zero,growth_cell_zero,hi,hj,max_comm]
        simp only [ht]
      | succ k =>
        have h := growth_cell_succ w i j k
        rw [hi,hi,hi,hj,hj,max_comm,min_comm,← growth_cell_succ] at h
        exact Nat.add_right_cancel h

def permWord {n : ℕ} (p : Equiv.Perm (Fin n)) := List.ofFn (fun i => (p i).val)

private theorem perm_entry {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : ℕ) :
    (permWord p)[i]? = some j ↔ ∃ (hi : i < n) (hj : j < n), p ⟨i,hi⟩ = ⟨j,hj⟩ := by
  simp only [permWord,List.getElem?_ofFn]
  split
  next hi =>
    simp only [Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨hi,(p ⟨i,hi⟩).isLt,rfl⟩
    · rintro ⟨_,_,h⟩
      exact congrArg Fin.val h
  next hi => simp [hi]

theorem growth_inverse {n : ℕ} (p : Equiv.Perm (Fin n)) (i j k : ℕ) :
    growth (permWord p) i j k = growth (permWord p.symm) j i k := by
  apply growth_transpose
  intro i j
  rw [perm_entry,perm_entry]
  constructor
  · rintro ⟨hi,hj,h⟩
    exact ⟨hj,hi,p.symm_apply_eq.mpr h.symm⟩
  · rintro ⟨hj,hi,h⟩
    exact ⟨hi,hj,p.eq_symm_apply.mp h.symm⟩

/-- Reading the local rule backwards recovers the interior from two outer edges. -/
theorem growth_from_edges {w u : List ℕ} {n m : ℕ}
    (hn : ∀ j k, growth w n j k = growth u n j k)
    (hm : ∀ i k, growth w i m k = growth u i m k)
    {i j : ℕ} (hi : i ≤ n) (hj : j ≤ m) (k : ℕ) :
    growth w i j k = growth u i j k := by
  induction hi using Nat.decreasingInduction generalizing j k with
  | self => exact hn _ _
  | of_succ i hi ih =>
    induction hj using Nat.decreasingInduction generalizing k with
    | self => exact hm _ _
    | of_succ j hj jh =>
      have h := growth_cell_succ w i j k
      rw [ih (by omega),jh,jh,ih (by omega),ih (by omega),← growth_cell_succ] at h
      exact Nat.add_left_cancel h

/-- Length of the zero-indexed row, extended by zeros past the last row. -/
def shapeRow (rs : List (List ℕ)) : ℕ → ℕ
  | 0 => (rs.headD []).length
  | k+1 => shapeRow rs.tail k

private theorem shape_nil (k : ℕ) : shapeRow [] k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

private theorem empty_below (j : ℕ) (rs : List (List ℕ)) (ht : Tableau rs)
    (he : low j (rs.headD []) = []) (k : ℕ) : part j rs k = 0 := by
  induction k generalizing rs with
  | zero => simp only [part,cut,he,List.length_nil]
  | succ k ih =>
    cases rs with
    | nil => exact part_nil _ _
    | cons r rs =>
      cases rs with
      | nil => exact part_nil _ _
      | cons s rs => exact ih _ ht.2.2.2 (low_above (ht.2.2.1 s (by simp)) j he)

private theorem part_restrict (j : ℕ) (rs : List (List ℕ)) (ht : Tableau rs) (k : ℕ) :
    part j rs k = shapeRow (restrictRows j rs) k := by
  induction rs generalizing k with
  | nil => exact (part_nil j k).trans (shape_nil k).symm
  | cons r rs ih =>
    by_cases h : low j r = []
    · rw [empty_below j _ ht h k]
      simp [restrictRows,h,shape_nil]
    · cases k with
      | zero => simp [part,cut,restrictRows,h,shapeRow]
      | succ k => simpa only [part,List.tail_cons,restrictRows,if_neg h,shapeRow] using ih ht.2.2.2 k

/-- The restricted shape counts, in each original row, exactly its letters
strictly below the cutoff. -/
theorem restricted_row_width {v : ℕ} {S : Rectangle} (T : Filling v S)
    (ht : IsSemistandard T) (hs : 0 < S.2) (j : ℕ) (i : Fin S.1) :
    shapeRow (insertWord [] (low j (rowWord T))) i.val =
      (low j ((List.finRange S.2).map (fun b => (T i b).val))).length := by
  rw [← restrict_insertion,← part_restrict _ _ (insertion_tableau _),rowWord_inserts _ ht hs]
  have hh (t : List (List ℕ)) (k : ℕ) : part j t k = cut j (t[k]?.getD []) := by
    induction k generalizing t with
    | zero => cases t <;> rfl
    | succ k ih => cases t with
      | nil => exact ih []
      | cons u us => exact ih us
  rw [hh]
  simp [cut]

theorem growth_shape (w : List ℕ) (i j k : ℕ) :
    growth w i j k = shapeRow (insertWord [] (low j (w.take i))) k := by
  rw [growth,part_restrict _ _ (insertion_tableau _),restrict_insertion]

/-- A recording tableau encoded by the successive shapes after each input letter. -/
def recordingChain (w : List ℕ) (i k : ℕ) := shapeRow (insertWord [] (w.take i)) k

private theorem perm_bound {n : ℕ} (p : Equiv.Perm (Fin n)) (i : ℕ) :
    low n ((permWord p).take i) = (permWord p).take i := by
  apply List.filter_eq_self.mpr
  intro a ha
  have hh := List.mem_of_mem_take ha
  obtain ⟨b,hb⟩ := List.mem_ofFn.mp hh
  simp only [decide_eq_true_eq]
  exact hb ▸ (p b).isLt

private theorem growth_record {n : ℕ} (p : Equiv.Perm (Fin n)) (i k : ℕ) :
    growth (permWord p) i n k = recordingChain (permWord p) i k := by
  rw [growth_shape,perm_bound,recordingChain]

private theorem growth_insert {n : ℕ} (p : Equiv.Perm (Fin n)) (j k : ℕ) :
    growth (permWord p) n j k = shapeRow (restrictRows j (insertWord [] (permWord p))) k := by
  rw [growth_shape,← restrict_insertion]
  rw [List.take_of_length_le (by simp [permWord])]

/-- The recording chain of a permutation is the chain of shapes of its
inverse insertion tableau as its letters are admitted in order. -/
theorem recording_inverse {n : ℕ} (p : Equiv.Perm (Fin n)) (i k : ℕ) :
    recordingChain (permWord p) i k =
      shapeRow (restrictRows i (insertWord [] (permWord p.symm))) k := by
  rw [← growth_record,growth_inverse,growth_insert]

theorem rsk_pair_injective {n : ℕ} {p q : Equiv.Perm (Fin n)}
    (hp : insertWord [] (permWord p) = insertWord [] (permWord q))
    (hq : recordingChain (permWord p) = recordingChain (permWord q)) : p = q := by
  have hn (j k : ℕ) : growth (permWord p) n j k = growth (permWord q) n j k := by
    rw [growth_insert,growth_insert,hp]
  have hm (i k : ℕ) : growth (permWord p) i n k = growth (permWord q) i n k := by
    rw [growth_record,growth_record,hq]
  have eqv {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) := growth_from_edges hn hm hi hj
  ext a
  let b := p a
  have he : (permWord p)[a.val]? = some b.val := (perm_entry ..).mpr ⟨a.isLt,b.isLt,rfl⟩
  have h := growth_cell_zero (permWord p) a.val b.val
  rw [eqv a.isLt b.isLt,eqv a.isLt.le b.isLt,eqv a.isLt b.isLt.le,he,if_pos rfl] at h
  have h' := growth_cell_zero (permWord q) a.val b.val
  have hc := Nat.add_left_cancel (h.symm.trans h')
  have hq' : (permWord q)[a.val]? = some b.val := by split_ifs at hc; simp_all
  obtain ⟨_,_,hb⟩ := (perm_entry ..).mp hq'
  exact congrArg Fin.val hb.symm

private theorem cut_count (j : ℕ) (u : List ℕ) :
    cut (j+1) u = cut j u + u.count j := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [cut_cons,cut_cons,below_succ,ih,List.count_cons]
    by_cases h : a = j <;> simp [mark,h] <;> omega

private theorem head_of_parts {rs ts : List (List ℕ)} (hr : Tableau rs) (ht : Tableau ts)
    (he : ∀ j k, part j rs k = part j ts k) : rs.headD [] = ts.headD [] := by
    apply List.Perm.eq_of_pairwise' (head_sorted hr) (head_sorted ht)
    apply List.perm_iff_count.mpr
    intro j
    have e := he j 0
    have e' := he (j+1) 0
    simp only [part,cut_count] at e e'
    exact Nat.add_left_cancel (e ▸ e')

private theorem rows_of_parts {rs ts : List (List ℕ)} (hr : Tableau rs) (ht : Tableau ts)
    (he : ∀ j k, part j rs k = part j ts k) : rs = ts := by
  induction rs generalizing ts with
  | nil =>
    have hh := head_of_parts hr ht he
    cases ts with
    | nil => rfl
    | cons t ts => exact False.elim (ht.1 hh.symm)
  | cons r rs ih =>
    have hh := head_of_parts hr ht he
    cases ts with
    | nil => exact False.elim (hr.1 hh)
    | cons t ts =>
      exact congrArg₂ List.cons hh (ih hr.2.2.2 ht.2.2.2 (fun j k => he j (k+1)))

/-- The subtableau below the maximum and the full shape determine all entries. -/
theorem low_insertion_ext (n : ℕ) {u v : List ℕ}
    (hu : ∀ a ∈ u, a ≤ n) (hv : ∀ a ∈ v, a ≤ n)
    (hl : insertWord [] (low n u) = insertWord [] (low n v))
    (hs : ∀ k, shapeRow (insertWord [] u) k = shapeRow (insertWord [] v) k) :
    insertWord [] u = insertWord [] v := by
  apply rows_of_parts (insertion_tableau _) (insertion_tableau _)
  intro j k
  rw [part_restrict _ _ (insertion_tableau _),part_restrict _ _ (insertion_tableau _),
    restrict_insertion,restrict_insertion]
  by_cases hj : j ≤ n
  · have hh (w : List ℕ) : low j (low n w) = low j w := by
      unfold low
      simp only [List.filter_filter]
      congr 1
      funext a
      by_cases h : a < j
      · simp [h,lt_of_lt_of_le h hj]
      · simp [h]
    have H := congrArg (restrictRows j) hl
    rw [restrict_insertion,restrict_insertion,hh,hh] at H
    exact congrArg (fun t => shapeRow t k) H
  · have hh (w : List ℕ) (hb : ∀ a ∈ w, a ≤ n) : low j w = w :=
      List.filter_eq_self.mpr fun a ha => decide_eq_true (lt_of_le_of_lt (hb a ha) (by omega))
    rw [hh u hu,hh v hv]
    exact hs k

theorem inverse_of_recording {n : ℕ} {p q : Equiv.Perm (Fin n)}
    (he : recordingChain (permWord p) = recordingChain (permWord q)) :
    insertWord [] (permWord p.symm) = insertWord [] (permWord q.symm) := by
  apply rows_of_parts (insertion_tableau _) (insertion_tableau _)
  intro j k
  have H (a : Equiv.Perm (Fin n)) : part j (insertWord [] (permWord a.symm)) k =
      recordingChain (permWord a) j k := by
    rw [← growth_record,growth_inverse,growth,List.take_of_length_le (by simp [permWord])]
  rw [H,H,he]

private def sparsePrefix (f : ℕ → Option ℕ) : ℕ → List ℕ
  | 0 => []
  | i+1 => sparsePrefix f i ++ (f i).toList

private def sparsePart (f : ℕ → Option ℕ) (i j k : ℕ) := part j (insertWord [] (sparsePrefix f i)) k

private theorem sparse_step (f : ℕ → Option ℕ) (i : ℕ) :
    insertWord [] (sparsePrefix f (i+1)) = push (f i) (insertWord [] (sparsePrefix f i)) := by
  simp only [sparsePrefix,insertWord,List.foldl_append]
  cases f i <;> rfl

private theorem sparse_top (f : ℕ → Option ℕ) (i j : ℕ) :
    sparsePart f (i+1) (j+1) 0 = max (sparsePart f i (j+1) 0) (sparsePart f (i+1) j 0) +
      mark j (f i) := by
  simpa only [sparsePart,sparse_step] using (top_cell (f i) _ (insertion_tableau (sparsePrefix f i)) j).1

private theorem sparse_lower (f : ℕ → Option ℕ) (i j k : ℕ) :
    sparsePart f (i+1) (j+1) (k+1) + sparsePart f i j k =
      max (sparsePart f i (j+1) (k+1)) (sparsePart f (i+1) j (k+1)) +
      min (sparsePart f i (j+1) k) (sparsePart f (i+1) j k) := by
  simpa only [sparsePart,sparse_step] using lower_cell (f i) _ (insertion_tableau (sparsePrefix f i)) j k

private theorem sparse_transpose {f g : ℕ → Option ℕ}
    (ht : ∀ i j, f i = some j ↔ g j = some i) (i j k : ℕ) :
    sparsePart f i j k = sparsePart g j i k := by
  induction i generalizing j k with
  | zero => exact (part_nil j k).trans (part_zero _ k).symm
  | succ i hi =>
    induction j generalizing k with
    | zero => exact (part_zero _ k).trans (part_nil _ k).symm
    | succ j hj =>
      cases k with
      | zero => rw [sparse_top,sparse_top,hi,hj,max_comm]; simp only [mark,ht]
      | succ k =>
        have h := sparse_lower f i j k
        rw [hi,hi,hi,hj,hj,max_comm,min_comm,← sparse_lower] at h
        exact Nat.add_right_cancel h

private theorem sparse_drop (w : List ℕ) (l i : ℕ) :
    sparsePrefix (fun a => if l ≤ a then w[a]? else none) i = (w.take i).drop l := by
  induction i with
  | zero => simp [sparsePrefix]
  | succ i ih =>
    rw [sparsePrefix,ih,List.take_add_one]
    by_cases hl : l ≤ i
    · by_cases hi : i < w.length
      · rw [if_pos hl,List.drop_append_of_le_length (by simp; omega)]
      · simp [hl,List.getElem?_eq_none (by omega : w.length ≤ i)]
    · rw [if_neg hl]
      have hlen : (w[i]?.toList).length ≤ 1 := by cases w[i]? <;> simp
      simp only [Option.toList_none,List.append_nil]
      rw [List.drop_of_length_le (by simp; omega),List.drop_of_length_le (by
        simp only [List.length_append,List.length_take]; omega)]

private theorem sparse_filter (w : List ℕ) (l i : ℕ) :
    sparsePrefix (fun j => w[j]?.filter (fun a => decide (l ≤ a))) i =
      (w.take i).filter (fun a => decide (l ≤ a)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [sparsePrefix,ih,List.take_add_one,List.filter_append]
    cases w[i]? with
    | none => rfl
    | some a => by_cases h : l ≤ a <;> simp [Option.filter,h]

def intervalWord (l h : ℕ) (w : List ℕ) := w.filter (fun a => decide (l ≤ a ∧ a < h))

/-- The shape of a segment of positions equals the shape obtained by restricting
the inverse word to the same interval of values. Both keep the original ranks. -/
theorem segment_inverse_shape {n : ℕ} (p : Equiv.Perm (Fin n)) (l h k : ℕ) :
    shapeRow (insertWord [] (((permWord p).take h).drop l)) k =
      shapeRow (insertWord [] (intervalWord l h (permWord p.symm))) k := by
  let f (i : ℕ) := if l ≤ i then (permWord p)[i]? else none
  let g (j : ℕ) := (permWord p.symm)[j]?.filter (fun a => decide (l ≤ a))
  have eqv (i j : ℕ) : (permWord p)[i]? = some j ↔ (permWord p.symm)[j]? = some i := by
    rw [perm_entry,perm_entry]
    exact ⟨fun ⟨hi,hj,h⟩ => ⟨hj,hi,p.symm_apply_eq.mpr h.symm⟩,
      fun ⟨hj,hi,h⟩ => ⟨hi,hj,p.eq_symm_apply.mp h.symm⟩⟩
  have ht (i j : ℕ) : f i = some j ↔ g j = some i := by
    rw [show g j = _ from rfl,Option.filter_eq_some_iff]
    by_cases hi : l ≤ i <;> simp [f,hi,eqv]
  have H := sparse_transpose ht h n k
  simp only [sparsePart,f,g,sparse_drop,sparse_filter] at H
  rw [part_restrict _ _ (insertion_tableau _),restrict_insertion,
    part_restrict _ _ (insertion_tableau _),restrict_insertion] at H
  have hb : low n (((permWord p).take h).drop l) = ((permWord p).take h).drop l := by
    apply List.filter_eq_self.mpr
    intro a ha
    obtain ⟨b,hb⟩ := List.mem_ofFn.mp (List.mem_of_mem_take (List.mem_of_mem_drop ha))
    simpa only [decide_eq_true_eq,← hb] using (p b).isLt
  rw [hb,List.take_of_length_le (l := permWord p.symm) (i := n) (by simp [permWord])] at H
  simpa [low,intervalWord,List.filter_filter,Bool.and_comm] using H

end KRRect

namespace KRRect

open OMA.S_arxiv_2510_24490

/-- In a reverse bump, replace the rightmost entry smaller than the incoming letter. -/
private inductive Raise (x : ℕ) : List ℕ → List ℕ → ℕ → Prop
  | here {a r} : a < x → (∀ b ∈ r, x ≤ b) → Raise x (a::r) (x::r) a
  | next {a r t b} : Raise x r t b → Raise x (a::r) (a::t) b

private theorem Raise.mem {x a : ℕ} {r t : List ℕ} (h : Raise x r t a) : a ∈ r := by
  induction h with
  | here => simp
  | next _ ih => exact List.mem_cons_of_mem _ ih

private theorem Raise.bound {x a k : ℕ} {r t : List ℕ} (h : Raise x r t a)
    (hk : ∀ b ∈ r, k ≤ b) : ∀ b ∈ t, k ≤ b := by
  induction h with
  | here ha _ =>
    simp only [List.mem_cons,forall_eq_or_imp] at hk ⊢
    exact ⟨hk.1.trans ha.le,hk.2⟩
  | next _ ih =>
    simp only [List.mem_cons,forall_eq_or_imp] at hk ⊢
    exact ⟨hk.1,ih hk.2⟩

private theorem Raise.replay {x a : ℕ} {r t : List ℕ} (h : Raise x r t a)
    (hs : r.Pairwise (· ≤ ·)) :
    bump a t = (r,some x) ∧ t.Pairwise (· ≤ ·) ∧ t.length = r.length := by
  induction h with
  | here ha hr => exact ⟨by simp [bump,ha],List.pairwise_cons.mpr ⟨hr,(List.pairwise_cons.mp hs).2⟩,rfl⟩
  | next h ih =>
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp hs
    obtain ⟨he,hp,hl⟩ := ih ht
    exact ⟨by simp [bump,Nat.not_lt_of_ge (hh _ h.mem),he],
      List.pairwise_cons.mpr ⟨h.bound hh,hp⟩,by simp [hl]⟩

private theorem can_raise (x : ℕ) (u : List ℕ) (hu : ∃ a ∈ u, a < x) :
    ∃ t a, Raise x u t a := by
  induction u with
  | nil => simp at hu
  | cons z u ih =>
    by_cases h : ∃ a ∈ u, a < x
    · obtain ⟨t,a,ht⟩ := ih h
      exact ⟨_,a,.next ht⟩
    · push Not at h
      obtain ⟨a,ha,hax⟩ := hu
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨_,_,.here hax h⟩
      · exact False.elim (hax.not_ge (h a ha))

private theorem Raise.above {x a : ℕ} {r t s : List ℕ} (h : Raise x r t a)
    (ha : Above r s) (hs : ∀ b ∈ s, x < b) : Above t s := by
  induction h generalizing s with
  | here =>
    cases ha with
    | nil => exact .nil _
    | cons _ ht => exact .cons (hs _ (by simp)) ht
  | next _ ih =>
    cases ha with
    | nil => exact .nil _
    | cons h ht => exact .cons h (ih ht (fun _ hb => hs _ (List.mem_cons_of_mem _ hb)))

private theorem reverse_above (x : ℕ) (u s : List ℕ) (hs : s.Pairwise (· ≤ ·))
    (ha : Above u (bump x s).1) : ∃ t a, Raise x u t a ∧ Above t s := by
  induction s generalizing u with
  | nil =>
    change Above u [x] at ha
    cases ha with
    | cons hz _ =>
      obtain ⟨t,a,h⟩ := can_raise x _ ⟨_,List.mem_cons_self,hz⟩
      exact ⟨t,a,h,.nil _⟩
  | cons b s ih =>
    by_cases hb : x < b
    · simp only [bump,if_pos hb] at ha
      cases ha with
      | cons hz ht =>
        obtain ⟨t,a,h⟩ := can_raise x _ ⟨_,List.mem_cons_self,hz⟩
        refine ⟨t,a,h,h.above (.cons (hz.trans hb) ht) ?_⟩
        exact fun z hz => (List.mem_cons.mp hz).elim (fun e => e ▸ hb)
          (fun he => hb.trans_le ((List.pairwise_cons.mp hs).1 _ he))
    · simp only [bump,if_neg hb] at ha
      cases ha with
      | cons hz ht =>
        obtain ⟨t,a,h,h'⟩ := ih _ (List.pairwise_cons.mp hs).2 ht
        exact ⟨_,a,.next h,.cons hz h'⟩

private theorem above_len {u v : List ℕ} (h : Above u v) : v.length ≤ u.length := by
  induction h with
  | nil => simp
  | cons _ _ ih => simpa using ih

private theorem above_trim (p : List ℕ) (a : ℕ) (s : List ℕ)
    (ha : Above (p++[a]) s) (hl : s.length ≤ p.length) : Above p s := by
  induction p generalizing s with
  | nil => simpa using (show s = [] by simpa using hl) ▸ Above.nil []
  | cons b p ih =>
    cases ha with
    | nil => exact .nil _
    | cons h ht => exact .cons h (ih _ ht (by simpa using hl))

private theorem tableau_above {r : List ℕ} {rs : List (List ℕ)} (h : Tableau (r::rs)) :
    Above r (rs.headD []) := by
  cases rs with
  | nil => exact .nil _
  | cons s rs => exact h.2.2.1 s (by simp)

private theorem tableau_cons {r : List ℕ} {rs : List (List ℕ)} (hr : r ≠ [])
    (hp : r.Pairwise (· ≤ ·)) (ha : Above r (rs.headD [])) (ht : Tableau rs) :
    Tableau (r::rs) := by
  refine ⟨hr,hp,?_,ht⟩
  cases rs with
  | nil => simp
  | cons s rs => simpa only [List.head?_cons,Option.mem_some_iff,forall_eq'] using (show Above r s from ha)

theorem bump_size (a : ℕ) (r : List ℕ) :
    (bump a r).1.length = r.length + (if (bump a r).2 = none then 1 else 0) := by
  induction r with
  | nil => rfl
  | cons x r ih =>
    by_cases h : a < x
    · simp [bump,h]
    · simp only [bump,if_neg h,List.length_cons,ih]
      omega

private theorem insert_head (x : ℕ) (rs : List (List ℕ)) :
    (rowInsert x rs).headD [] = (bump x (rs.headD [])).1 := by cases rs <;> rfl

/-- Add one cell at an outside corner. In the top-row case the old row must
still be long enough to contain the row below it. -/
inductive ShapeCover : List ℕ → List ℕ → Prop
  | bottom : ShapeCover [] [1]
  | top {s : ℕ} {l : List ℕ} : 0 < s → l.headD 0 ≤ s → ShapeCover (s::l) ((s+1)::l)
  | lower {s : ℕ} {l t : List ℕ} : ShapeCover l t → ShapeCover (s::l) (s::t)

private theorem shape_head (T : List (List ℕ)) :
    (T.map List.length).headD 0 = (T.headD []).length := by cases T <;> rfl

theorem insertion_cover (a : ℕ) (rs : List (List ℕ)) (hr : Tableau rs) :
    ShapeCover (rs.map List.length) ((rowInsert a rs).map List.length) := by
  induction rs generalizing a with
  | nil => exact .bottom
  | cons r rs ih =>
    obtain ⟨v,o,hb⟩ : ∃ v o, bump a r = (v,o) := ⟨_,_,rfl⟩
    have hl := bump_size a r
    rw [hb] at hl
    rw [rowInsert,hb]
    cases o with
    | none =>
      simpa only [List.map_cons,hl,if_true] using
        ShapeCover.top (List.length_pos_iff.mpr hr.1)
          (show (rs.map List.length).headD 0 ≤ r.length by
            rw [shape_head]; exact above_len (tableau_above hr))
    | some b =>
      simpa only [List.map_cons,hl,reduceCtorEq,if_false,Nat.add_zero] using
        ShapeCover.lower (s := r.length) (ih b hr.2.2.2)

theorem undo_corner {l l' : List ℕ} (h : ShapeCover l l') (T : List (List ℕ))
    (ht : Tableau T) (he : T.map List.length = l') :
    ∃ b U, Tableau U ∧ U.map List.length = l ∧ rowInsert b U = T := by
  induction h generalizing T with
  | bottom =>
    obtain ⟨u,T,rfl⟩ := List.exists_cons_of_ne_nil (show T ≠ [] by rintro rfl; simp at he)
    simp only [List.map_cons,List.cons.injEq,List.map_eq_nil_iff] at he
    obtain ⟨hu,rfl⟩ := he
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp hu
    exact ⟨b,[],trivial,rfl,rfl⟩
  | @top s l hpos hle =>
    obtain ⟨u,T,rfl⟩ := List.exists_cons_of_ne_nil (show T ≠ [] by rintro rfl; simp at he)
    obtain ⟨hu,rfl⟩ := List.cons.inj he
    obtain ⟨p,b,hpb⟩ : ∃ p b, u = p++[b] :=
      ⟨_,_,(List.dropLast_concat_getLast ht.1).symm⟩
    subst u
    have hp : p.length = s := by simpa using hu
    have hpn : p ≠ [] := by rintro rfl; simp_all
    rw [shape_head] at hle
    have ha := above_trim p b _ (tableau_above ht) (hp ▸ hle)
    obtain ⟨hs,_,hbound⟩ := List.pairwise_append.mp ht.2.1
    have hbp : bump b p = (p++[b],none) := by
      simpa [bump] using bump_prefix b p [] (fun z hz => hbound z hz b (by simp))
    exact ⟨b,p::T,tableau_cons hpn hs ha ht.2.2.2,by simp [hp],by simp [rowInsert,hbp]⟩
  | lower _ ih =>
    obtain ⟨u,T,rfl⟩ := List.exists_cons_of_ne_nil (show T ≠ [] by rintro rfl; simp at he)
    obtain ⟨hu,hT⟩ := List.cons.inj he
    obtain ⟨x,U,hU,hshape,hins⟩ := ih T ht.2.2.2 hT
    have ha := tableau_above ht
    rw [← hins,insert_head] at ha
    have hs : (U.headD []).Pairwise (· ≤ ·) := by
      cases U with
      | nil => simp
      | cons v U => exact hU.2.1
    obtain ⟨t,z,hz,hab⟩ := reverse_above x _ _ hs ha
    obtain ⟨hbt,hst,hlen⟩ := hz.replay ht.2.1
    have htn : t ≠ [] := fun he => ht.1 (List.length_eq_zero_iff.mp (by rw [← hlen,he]; rfl))
    exact ⟨z,t::U,tableau_cons htn hst hab hU,by simp [hlen,hu,hshape],
      by simp [rowInsert,hbt,hins]⟩

/-- All shapes along the upper boundary, in insertion order. -/
def shapeChain (w : List ℕ) (i : ℕ) := (insertWord [] (w.take i)).map List.length

theorem realize_recording (C : ℕ → List ℕ) (h0 : C 0 = []) (n : ℕ)
    (hc : ∀ i < n, ShapeCover (C i) (C (i+1))) (T : List (List ℕ)) (ht : Tableau T)
    (he : T.map List.length = C n) : ∃ w : List ℕ, w.length = n ∧ insertWord [] w = T ∧
      ∀ i ≤ n, shapeChain w i = C i := by
  induction n generalizing T with
  | zero =>
    rw [h0,List.map_eq_nil_iff] at he
    subst T
    refine ⟨[],rfl,rfl,?_⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    exact h0.symm
  | succ n ih =>
    obtain ⟨b,U,hU,hshape,hins⟩ := undo_corner (hc n (by omega)) T ht he
    obtain ⟨w,hlen,hw,hC⟩ := ih (fun i hi => hc i (by omega)) U hU hshape
    have hlast : insertWord [] (w++[b]) = T := by simp [insertWord,List.foldl_append] at hw ⊢; rwa [hw]
    refine ⟨w++[b],by simp [hlen],hlast,?_⟩
    intro i hi
    by_cases h : i ≤ n
    · simpa only [shapeChain,List.take_append_of_le_length (hlen ▸ h)] using hC i h
    · obtain rfl : i = n+1 := by omega
      unfold shapeChain
      rw [List.take_of_length_le (by simp [hlen]),hlast,he]

private theorem bump_perm (a : ℕ) (u : List ℕ) :
    ((bump a u).2.toList ++ (bump a u).1).Perm (a::u) := by
  induction u with
  | nil => exact .refl _
  | cons x u ih =>
    by_cases h : a < x
    · simpa only [bump,if_pos h,Option.toList_some,List.singleton_append] using List.Perm.swap a x u
    · simp only [bump,if_neg h]
      exact List.perm_middle.trans ((ih.cons x).trans (.swap a x u))

private theorem insert_perm (a : ℕ) (T : List (List ℕ)) :
    (reading (rowInsert a T)).Perm (reading T ++ [a]) := by
  induction T generalizing a with
  | nil => exact .refl _
  | cons r rs ih =>
    obtain ⟨v,o,hb⟩ : ∃ v o, bump a r = (v,o) := ⟨_,_,rfl⟩
    have h := (bump_perm a r).trans (List.perm_append_singleton a r).symm
    rw [hb] at h
    rw [rowInsert,hb,reading,reading,List.append_assoc]
    cases o with
    | none => exact h.append_left _
    | some b =>
      exact ((ih b).append_right v).trans (by simpa only [List.append_assoc,Option.toList_some] using h.append_left (reading rs))

theorem reading_insertion_perm (w : List ℕ) : (reading (insertWord [] w)).Perm w := by
  suffices hh : ∀ T, (reading (insertWord T w)).Perm (reading T ++ w) from hh []
  induction w with
  | nil => intro T; simp [insertWord]
  | cons a w ih =>
    intro T
    exact (ih (rowInsert a T)).trans (by simpa only [List.append_assoc,List.singleton_append] using ((insert_perm a T).append_right w))

theorem permWord_of_perm {w : List ℕ} {n : ℕ} (h : w.Perm (List.range n)) :
    ∃ p : Equiv.Perm (Fin n), permWord p = w := by
  have hl : w.length = n := by simpa using h.length_eq
  have hn := h.nodup_iff.mpr List.nodup_range
  let f (i : Fin n) : Fin n :=
    ⟨w[i.val]'(hl ▸ i.isLt),List.mem_range.mp (h.mem_iff.mp (List.getElem_mem ..))⟩
  have hf : Function.Injective f := fun _ _ he => Fin.ext (hn.getElem_inj_iff.mp (congrArg Fin.val he))
  refine ⟨Equiv.ofBijective f ⟨hf,Finite.injective_iff_surjective.mp hf⟩,?_⟩
  apply List.ext_getElem (by simp [permWord,hl])
  intro i hi hi'
  simp only [permWord,List.getElem_ofFn]
  rfl

theorem shapeRow_eq (rs ts : List (List ℕ)) (he : rs.map List.length = ts.map List.length)
    (k : ℕ) : shapeRow rs k = shapeRow ts k := by
  induction k generalizing rs ts with
  | zero => simpa only [shapeRow,← shape_head] using congrArg (List.headD · 0) he
  | succ k ih => exact ih rs.tail ts.tail (by simpa using congrArg List.tail he)

/-- Permutation RSK in shape-chain coordinates. Every standard insertion tableau
and compatible recording chain come from exactly one permutation. -/
theorem permutation_rsk {n : ℕ} (T : List (List ℕ)) (ht : Tableau T)
    (hlabels : (reading T).Perm (List.range n)) (C : ℕ → List ℕ) (h0 : C 0 = [])
    (hc : ∀ i < n, ShapeCover (C i) (C (i+1))) (he : T.map List.length = C n) :
    ∃! p : Equiv.Perm (Fin n), insertWord [] (permWord p) = T ∧
      ∀ i ≤ n, shapeChain (permWord p) i = C i := by
  obtain ⟨w,_,hw,hC⟩ := realize_recording C h0 n hc T ht he
  have h := reading_insertion_perm w
  rw [hw] at h
  obtain ⟨p,rfl⟩ := permWord_of_perm (h.symm.trans hlabels)
  refine ⟨p,⟨hw,hC⟩,?_⟩
  rintro q ⟨hq,hqC⟩
  apply rsk_pair_injective (hq.trans hw.symm)
  funext i k
  by_cases hi : i ≤ n
  · exact shapeRow_eq _ _ ((hqC i hi).trans (hC i hi).symm) k
  · have hh (t : Equiv.Perm (Fin n)) : (permWord t).take i = permWord t :=
      List.take_of_length_le (by simpa only [permWord,List.length_ofFn] using (by omega : n ≤ i))
    simp only [recordingChain,hh,hq,hw]

/-- Reversibility also gives uniqueness for unrestricted finite words with ties. -/
theorem word_pair_injective {u v : List ℕ}
    (hp : insertWord [] u = insertWord [] v) (hq : shapeChain u = shapeChain v) : u = v := by
  have he := (reading_insertion_perm u).symm.trans (hp ▸ reading_insertion_perm v)
  have hl := he.length_eq
  let m := u.sum + 1
  have hb (a : ℕ) (ha : a ∈ u) : a < m := by
    suffices h : ∀ t : List ℕ, a ∈ t → a ≤ t.sum from Nat.lt_succ_of_le (h u ha)
    intro t
    induction t with
    | nil => simp
    | cons b t ih => simp only [List.mem_cons,List.sum_cons]; rintro (rfl | h) <;> first | omega | exact (ih h).trans (by omega)
  have hcut (w : List ℕ) (hw : ∀ a ∈ w, a < m) (i : ℕ) : low m (w.take i) = w.take i :=
    List.filter_eq_self.mpr (fun a ha => decide_eq_true (hw a (List.mem_of_mem_take ha)))
  have hn (j k : ℕ) : growth u u.length j k = growth v u.length j k := by
    simp only [growth_shape,← restrict_insertion,List.take_length]
    rw [hl,List.take_length,hp]
  have hm (i k : ℕ) : growth u i m k = growth v i m k := by
    rw [growth_shape,growth_shape,hcut u hb,hcut v (fun a ha => hb a (he.mem_iff.mpr ha))]
    exact shapeRow_eq _ _ (congrFun hq i) k
  apply List.ext_getElem hl
  intro i hi hi'
  let j := u[i]
  have hj : j < m := hb j (List.getElem_mem ..)
  have e {i' j' : ℕ} (h : i' ≤ u.length) (h' : j' ≤ m) := growth_from_edges hn hm h h'
  have h := growth_cell_zero u i j
  rw [e hi hj,e hi.le hj,e hi hj.le,List.getElem?_eq_getElem hi,if_pos rfl] at h
  have h' := Nat.add_left_cancel (h.symm.trans (growth_cell_zero v i j))
  rw [List.getElem?_eq_getElem hi'] at h'
  split_ifs at h' with hh
  exact (Option.some.inj hh).symm

end KRRect

namespace KRRect

open OMA.S_arxiv_2510_24490

private theorem sweep_take (p u v : List ℕ) (rows : List (List ℕ))
    (h : List.Forall₂ (· < ·) u v) (hs : (p++u).Pairwise (· ≤ ·)) (j : ℕ) :
    insertWord ((p++v)::rows) (u.take j) =
      (p++u.take j ++ v.drop j)::insertWord rows (v.take j) := by
  induction h generalizing p rows j with
  | nil => simp [insertWord]
  | @cons a b u v hab huv ih =>
    cases j with
    | zero => simp [insertWord]
    | succ j =>
      have hp : ∀ i ∈ p, i ≤ a := fun i hi => (List.pairwise_append.mp hs).2.2 i hi a (by simp)
      have hb := bump_prefix a p (b::v) hp
      simp only [bump,if_pos hab] at hb
      change insertWord (rowInsert a ((p++b::v)::rows)) (u.take j) =
        (p++(a::u.take j) ++ v.drop j)::insertWord (rowInsert b rows) (v.take j)
      rw [rowInsert,hb]
      simpa only [List.append_assoc,List.singleton_append] using
        ih (p++[a]) (rowInsert b rows) (by simpa [List.append_assoc] using hs) j

private theorem sweep_shape (r : List ℕ) (rs : List (List ℕ)) (j : ℕ) (hj : 0 < j)
    (hs : ∀ u ∈ r::rs, u.Pairwise (· ≤ ·) ∧ u ≠ [])
    (hc : (r::rs).Pairwise (List.Forall₂ (· < ·))) :
    (insertWord rs (r.take j)).map List.length = rs.map List.length ++ [min j r.length] := by
  induction rs generalizing r with
  | nil =>
    cases r with
    | nil => exact False.elim ((hs [] (by simp)).2 rfl)
    | cons a r =>
      cases j with
      | zero => omega
      | succ j =>
        change (insertWord [[a]] (r.take j)).map List.length = _
        rw [append_sorted_row [a] (r.take j) (by
          exact (hs (a::r) (by simp)).1.sublist (List.Sublist.cons_cons _ (List.take_sublist ..)))]
        simp [Nat.succ_min_succ]
  | cons t ts ih =>
    have ht := List.pairwise_cons.mp hc
    have hrt := ht.1 t (by simp)
    have h := sweep_take [] r t ts hrt (hs r (by simp)).1 j
    simp only [List.nil_append] at h
    rw [h,List.map_cons,ih t (fun u hu => hs u (List.mem_cons_of_mem _ hu)) ht.2]
    simp [hrt.length_eq]
    omega

/-- At each new input row, one new bottom row grows one cell at a time. -/
def rectangleChain (s : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | d+1, i => if i ≤ d*s then rectangleChain s d i else
      List.replicate d s ++ [min (i-d*s) s]

private theorem prefix_shape (s : ℕ) (rs : List (List ℕ))
    (hs : ∀ u ∈ rs, u.Pairwise (· ≤ ·) ∧ u ≠ [] ∧ u.length = s)
    (hc : rs.Pairwise (List.Forall₂ (· < ·))) (i : ℕ) :
    (insertWord [] ((reading rs).take i)).map List.length = rectangleChain s rs.length i := by
  induction rs with
  | nil => simp [reading,insertWord,rectangleChain]
  | cons r rs ih =>
    have ht := List.pairwise_cons.mp hc
    have htail := fun u (hu : u ∈ rs) => hs u (List.mem_cons_of_mem r hu)
    have lens : rs.map List.length = List.replicate rs.length s := by
      apply List.eq_replicate_iff.mpr
      exact ⟨by simp, by simpa using fun u hu => (htail u hu).2.2⟩
    have len : (reading rs).length = rs.length * s := by
      suffices hh : ∀ t : List (List ℕ), (reading t).length = (t.map List.length).sum by
        simp [hh,lens]
      intro t
      induction t with
      | nil => rfl
      | cons a t ih' => simp [reading,ih',Nat.add_comm]
    simp only [List.length_cons,rectangleChain,reading]
    split
    next hi => rw [List.take_append_of_le_length (len ▸ hi)]; exact ih htail ht.2
    next hi =>
      rw [List.take_append,List.take_of_length_le (by omega : (reading rs).length ≤ i),len]
      rw [show ∀ u v : List ℕ, insertWord [] (u++v) = insertWord (insertWord [] u) v from
        fun _ _ => List.foldl_append,read_rect rs (fun u hu => ⟨(htail u hu).1,(htail u hu).2.1⟩) ht.2]
      rw [sweep_shape _ _ _ (by omega) (fun u hu => ⟨(hs u hu).1,(hs u hu).2.1⟩) hc,lens,
        (hs r (by simp)).2.2]

theorem rowWord_recording {v : ℕ} {S : Rectangle} (T : Filling v S) (h : IsSemistandard T)
    (hw : 0 < S.2) (i : ℕ) :
    (insertWord [] ((rowWord T).take i)).map List.length = rectangleChain S.2 S.1 i := by
  let row (r : Fin S.1) := (List.finRange S.2).map (fun c => (T r c).val)
  have read_eq (l : List (Fin S.1)) : reading (l.map row) = l.reverse.flatMap row := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [reading,ih]
  change (insertWord [] (((List.finRange S.1).reverse.flatMap row).take i)).map List.length = _
  rw [← read_eq]
  have hs : ∀ u ∈ (List.finRange S.1).map row, u.Pairwise (· ≤ ·) ∧ u ≠ [] ∧ u.length = S.2 := by
    intro u hu
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hu
    refine ⟨List.pairwise_map.mpr ((List.sortedLT_finRange _).pairwise.imp
      (fun hij => h.1 _ _ _ hij.le)),?_,by simp [row]⟩
    intro he
    have := congrArg List.length he
    simp [row] at this
    omega
  have hc : ((List.finRange S.1).map row).Pairwise (List.Forall₂ (· < ·)) := by
    apply List.pairwise_map.mpr
    apply (List.sortedLT_finRange _).pairwise.imp
    intro r s hrs
    simp only [row,List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
    exact fun c _ => h.2 r s c hrs
  simpa only [List.length_map,List.length_finRange] using prefix_shape _ _ hs hc i

private theorem rect_forall₂ {r s : List ℕ} (h : Above r s) (he : r.length = s.length) :
    List.Forall₂ (· < ·) r s := by
  induction h with
  | nil u => have hh : u = [] := List.length_eq_zero_iff.mp he; rw [hh]; exact .nil
  | cons h _ ih => exact .cons h (ih (Nat.succ.inj he))

theorem rect_tableau {s : ℕ} (T : List (List ℕ)) (ht : Tableau T)
    (hl : ∀ u ∈ T, u.length = s) :
    (∀ u ∈ T, u.Pairwise (· ≤ ·) ∧ u ≠ [] ∧ u.length = s) ∧
      T.Pairwise (List.Forall₂ (· < ·)) := by
  induction T with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨hrow,hcol⟩ := ih ht.2.2.2 (fun u hu => hl u (List.mem_cons_of_mem _ hu))
    constructor
    · simpa only [List.mem_cons,forall_eq_or_imp] using And.intro ⟨ht.2.1,ht.1,hl r (by simp)⟩ hrow
    · apply List.pairwise_cons.mpr
      refine ⟨?_,hcol⟩
      cases rs with
      | nil => simp
      | cons t ts =>
        have hrt := rect_forall₂ (ht.2.2.1 t (by simp)) ((hl r (by simp)).trans (hl t (by simp)).symm)
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hrt
        · have htu := (List.pairwise_cons.mp hcol).1 u hu
          apply List.forall₂_of_length_eq_of_get (hrt.length_eq.trans htu.length_eq)
          intro i hr hu'
          exact (hrt.get hr (hrt.length_eq ▸ hr)).trans (htu.get _ hu')

/-- The fixed chain recognizes the literal reading word of its rectangular
insertion tableau, including for words that have repeated letters. -/
theorem rectangle_word_recognition (r s : ℕ) (hs : 0 < s) (w : List ℕ) (hl : w.length = r*s)
    (hc : ∀ i, shapeChain w i = rectangleChain s r i) :
    let T := insertWord [] w
    T.map List.length = List.replicate r s ∧ w = reading T := by
  let T := insertWord [] w
  have finalShape : rectangleChain s r (r*s) = List.replicate r s := by
    cases r with
    | zero => rfl
    | succ r =>
      simp only [rectangleChain,Nat.succ_mul,if_neg (by omega : ¬ r*s+s ≤ r*s)]
      simp [List.replicate_succ']
  have hshape : T.map List.length = List.replicate r s := by
    have hh := hc w.length
    rw [shapeChain,List.take_length,hl,finalShape] at hh
    exact hh
  have hlen : T.length = r := by simpa using congrArg List.length hshape
  have ht := insertion_tableau w
  obtain ⟨hr,hh⟩ := rect_tableau T ht (fun u hu => by
    have hu' := List.mem_map_of_mem (f := List.length) hu
    rw [hshape] at hu'
    exact (List.mem_replicate.mp hu').2)
  refine ⟨hshape,word_pair_injective (read_rect T (fun u hu => ⟨(hr u hu).1,(hr u hu).2.1⟩) hh).symm ?_⟩
  funext i
  exact (hc i).trans (hlen ▸ (prefix_shape s T hr hh i).symm)

end KRRect

namespace KRRect

open OMA.S_arxiv_2510_24490

abbrev Cell (L : List Rectangle) :=
  (j : Fin L.length) × (Fin (L.get j).1 × Fin (L.get j).2)

def cells (L : List Rectangle) : List (Cell L) :=
  (List.finRange L.length).flatMap fun j =>
    (List.finRange (L.get j).1).reverse.flatMap fun r =>
      (List.finRange (L.get j).2).map fun c => ⟨j,r,c⟩

abbrev area (L : List Rectangle) := (L.map fun S => S.1 * S.2).sum

private def before {L : List Rectangle} (a b : Cell L) :=
  a.1.val < b.1.val ∨ a.1.val = b.1.val ∧ (b.2.1.val < a.2.1.val ∨
    a.2.1.val = b.2.1.val ∧ a.2.2.val < b.2.2.val)

private theorem cells_order (L : List Rectangle) : (cells L).Pairwise before := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro j _
    apply List.pairwise_flatMap.mpr
    constructor
    · intro r _
      apply List.pairwise_map.mpr
      exact (List.sortedLT_finRange _).pairwise.imp fun h => Or.inr ⟨rfl,Or.inr ⟨rfl,h⟩⟩
    · apply List.pairwise_reverse.mpr
      apply (List.sortedLT_finRange _).pairwise.imp
      intro r s h a ha b hb
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      exact Or.inr ⟨rfl,Or.inl h⟩
  · apply (List.sortedLT_finRange _).pairwise.imp
    intro i j h a ha b hb
    obtain ⟨_,_,hm⟩ := List.mem_flatMap.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hm
    obtain ⟨_,_,hm⟩ := List.mem_flatMap.mp hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hm
    exact Or.inl h

theorem cells_length (L : List Rectangle) : (cells L).length = area L := by
  simp [cells,List.length_flatMap, List.sum_replicate, area, ← List.ofFn_eq_map]
  congr 1
  apply List.ext_getElem <;> simp

noncomputable def cellAt (L : List Rectangle) : Fin (area L) ≃ Cell L :=
  (finCongr (cells_length L).symm).trans <|
    List.Nodup.getEquivOfForallMemList (cells L)
      ((cells_order L).imp fun {a b} h he => by subst b; simp [before] at h)
      (by rintro ⟨j,r,c⟩; simp [cells])

theorem positions {L : List Rectangle} (a b : Cell L) :
    (cellAt L).symm a < (cellAt L).symm b ↔ before a b := by
  have H (i j : Fin (area L)) (h : i < j) : before (cellAt L i) (cellAt L j) :=
    List.pairwise_iff_get.mp (cells_order L) _ _ h
  constructor
  · intro h
    simpa using H _ _ h
  · intro h
    by_contra! hh
    rcases hh.eq_or_lt with he | hl
    · have he' := (cellAt L).symm.injective he
      subst b
      simp [before] at h
    · have hb : before b a := by simpa using H _ _ hl
      unfold before at h hb
      omega

theorem row_position {L : List Rectangle} (j : Fin L.length) (r : Fin (L.get j).1)
    {c d : Fin (L.get j).2} (h : c < d) :
    (cellAt L).symm ⟨j,r,c⟩ < (cellAt L).symm ⟨j,r,d⟩ :=
  (positions ..).2 (Or.inr ⟨rfl,Or.inr ⟨rfl,h⟩⟩)

theorem column_position {L : List Rectangle} (j : Fin L.length) {r s : Fin (L.get j).1}
    (h : r < s) (c : Fin (L.get j).2) :
    (cellAt L).symm ⟨j,s,c⟩ < (cellAt L).symm ⟨j,r,c⟩ :=
  (positions ..).2 (Or.inr ⟨rfl,Or.inl h⟩)

def readCell {v : ℕ} {L : List Rectangle} (T : TensorFilling v L) (a : Cell L) := T a.1 a.2.1 a.2.2

noncomputable def asWord {v : ℕ} (L : List Rectangle) : TensorFilling v L ≃ (Fin (area L) → Fin v) where
  toFun T := readCell T ∘ cellAt L
  invFun w j r c := w ((cellAt L).symm ⟨j,r,c⟩)
  left_inv T := by funext j r c
                   exact congrArg (readCell T) ((cellAt L).apply_symm_apply ⟨j,r,c⟩)
  right_inv w := by funext i; simp [readCell]

theorem total_word {v : ℕ} {L : List Rectangle} (T : TensorFilling v L) :
    (tensorWords T).flatMap Prod.snd = List.ofFn (fun i => ((asWord L T) i).val) := by
  have hh : (tensorWords T).flatMap Prod.snd = (cells L).map (fun a => (readCell T a).val) := by
    simp [tensorWords,cells,rowWord,readCell,List.map_flatMap, List.flatMap_map,Function.comp_def]
  rw [hh]
  apply List.ext_getElem
  · simp [cells_length]
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_ofFn]
    rfl

end KRRect

namespace KRRect

open OMA.S_arxiv_2510_24490

def Compatible {n v : ℕ} (p : Equiv.Perm (Fin n)) (f : Fin n → Fin v) :=
  Monotone f ∧ ∀ i j, i < j → f i = f j → p.symm i < p.symm j

theorem compatible_sort {n v : ℕ} (p : Equiv.Perm (Fin n)) (f : Fin n → Fin v) :
    Compatible p f ↔ p.symm = Tuple.sort (f ∘ p) := by
  simp [Tuple.eq_sort_iff,Compatible,Function.comp_def]

theorem rank_idx {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    (List.ofFn fun j => (p j).val).idxOf i.val = (p.symm i).val := by
  let l := List.ofFn (fun j => (p j).val)
  have hn : l.Nodup := List.nodup_ofFn_ofInjective (Fin.val_injective.comp p.injective)
  have hi : (p.symm i).val < l.length := by simp [l]
  simpa [l] using hn.idxOf_getElem (p.symm i).val hi

theorem rank_allowed {n v : ℕ} (p : Equiv.Perm (Fin n)) (f : Fin n → Fin v) :
    (Monotone f ∧ ∀ i j : Fin n, j.val = i.val + 1 →
      (List.ofFn fun b => (p b).val).idxOf j.val < (List.ofFn fun b => (p b).val).idxOf i.val →
        f i < f j) ↔ Compatible p f := by
  simp only [rank_idx]
  constructor
  · rintro ⟨hm,h⟩
    refine ⟨hm,?_⟩
    let key (i : Fin n) : Fin v ×ₗ Fin n := toLex (f i,p.symm i)
    have hs : StrictMono key := by
      cases n with
      | zero => intro i; exact Fin.elim0 i
      | succ n =>
        apply Fin.strictMono_iff_lt_succ.mpr
        intro i
        apply Prod.Lex.toLex_lt_toLex.mpr
        by_cases he : f i.castSucc = f i.succ
        · right
          refine ⟨he,?_⟩
          apply lt_of_le_of_ne _ (fun h' => (Fin.castSucc_lt_succ (i := i)).ne (p.symm.injective h'))
          by_contra! hh
          exact he.not_lt (h _ _ rfl hh)
        · exact Or.inl (lt_of_le_of_ne (hm (Fin.castSucc_lt_succ (i := i)).le) he)
    intro i j hij he
    exact ((Prod.Lex.toLex_lt_toLex.mp (hs hij)).resolve_left he.not_lt).2
  · rintro ⟨hm,ht⟩
    refine ⟨hm,fun i j hj hp => ?_⟩
    have hij : i < j := Fin.mk_lt_mk.mpr (by omega)
    exact lt_of_le_of_ne (hm hij.le) (fun he => (ht _ _ hij he).not_gt hp)

noncomputable def rankReindex {n v : ℕ} (p : Equiv.Perm (Fin n)) :
    (Fin n → Fin v) ≃ (Fin n → Fin v) where
  toFun f := f ∘ p
  invFun w := w ∘ p.symm
  left_inv f := by funext i; simp
  right_inv w := by funext i; simp

theorem sum_ranked {n v : ℕ} (G : (Fin n → Fin v) → ℂ) :
    ∑ w, G w = ∑ p : Equiv.Perm (Fin n), ∑ f : Fin n → Fin v,
      (by classical exact if Compatible p f then G (f ∘ p) else 0 : ℂ) := by
  classical
  calc
    _ = ∑ w, ∑ p : Equiv.Perm (Fin n), if p = (Tuple.sort w).symm then G w else 0 := by simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      refine ((rankReindex p).sum_comp _).symm.trans ?_
      apply Finset.sum_congr rfl
      intro f _
      have he (q : Equiv.Perm (Fin n)) : p = q.symm ↔ p.symm = q :=
        ⟨fun h => by simp [h], fun h => by simpa using congrArg Equiv.symm h⟩
      simp [compatible_sort,rankReindex,he]

def extendRanks {n v : ℕ} (f : Fin n → Fin v) (i : ℕ) : ℕ :=
  if hi : i < n then (f ⟨i,hi⟩).val else v

theorem extend_mono {n v : ℕ} {f : Fin n → Fin v} (h : Monotone f) :
    Monotone (extendRanks f) := by
  intro i j hij
  unfold extendRanks
  split <;> split
  · exact h (show (⟨i,_⟩ : Fin n) ≤ ⟨j,_⟩ from hij)
  · exact (f _).isLt.le
  · omega
  · rfl

theorem stable_rank_word {n v : ℕ} {p : Equiv.Perm (Fin n)} {f : Fin n → Fin v}
    (h : Compatible p f) : Stable (extendRanks f) (List.ofFn fun i => (p i).val) := by
  intro z
  apply List.pairwise_filter.mpr
  rw [List.pairwise_ofFn]
  intro i j hij hi hj
  simp [extendRanks] at hi hj
  by_contra! hh
  have ht := h.2 (p j) (p i) hh (Fin.ext (hj.trans hi.symm))
  exact hij.not_gt (by simpa using ht)

end KRRect

namespace KRRect

open OMA.S_arxiv_2510_24490

inductive KnuthMove : List ℕ → List ℕ → Prop
  | first {x y z : ℕ} : x ≤ y → y < z → KnuthMove [x,z,y] [z,x,y]
  | second {x y z : ℕ} : x < y → y ≤ z → KnuthMove [y,x,z] [y,z,x]

private def feed (r : List ℕ) : List ℕ → List ℕ × List ℕ
  | [] => (r,[])
  | a::w =>
    let (t,o) := bump a r
    let (u,v) := feed t w
    (u,o.toList ++ v)

private theorem insert_feed (r : List ℕ) (rs : List (List ℕ)) (w : List ℕ) :
    insertWord (r::rs) w = (feed r w).1 :: insertWord rs (feed r w).2 := by
  induction w generalizing r rs with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨t,o,hb⟩ : ∃ t o, bump a r = (t,o) := ⟨_,_,rfl⟩
    change insertWord (rowInsert a (r::rs)) w = _
    rw [rowInsert,hb]
    cases o <;> simpa only [feed,hb,Option.toList_some,Option.toList_none,List.nil_append,
      List.singleton_append,insertWord,List.foldl_cons] using ih t _

theorem bump_members (a : ℕ) (r : List ℕ) :
    a ∈ (bump a r).1 ∧ (∀ b ∈ (bump a r).1, b = a ∨ b ∈ r) ∧
    ∀ b ∈ (bump a r).2, b ∈ r := by
  induction r with
  | nil => simp [bump]
  | cons x r ih =>
    by_cases h : a < x
    · simp [bump,h]
      grind
    · simp only [bump,if_neg h,List.mem_cons] at *
      grind

theorem bump_min (a : ℕ) (r : List ℕ) (hs : r.Pairwise (· ≤ ·))
    {b : ℕ} (hm : b ∈ r) (hab : a < b) : ∃ c ∈ (bump a r).2, c ≤ b := by
  induction r with
  | nil => simp at hm
  | cons x r ih =>
    obtain ⟨hx,ht⟩ := List.pairwise_cons.mp hs
    by_cases h : a < x
    · refine ⟨x,by simp [bump,h],?_⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · rfl
      · exact hx b hm
    · simpa only [bump,if_neg h] using ih ht ((List.mem_cons.mp hm).resolve_left (by omega))

private theorem feed_prefix (p r w : List ℕ) (hp : ∀ a ∈ w, ∀ b ∈ p, b ≤ a) :
    feed (p++r) w = (p++(feed r w).1,(feed r w).2) := by
  induction w generalizing r with
  | nil => rfl
  | cons a w ih =>
    simp only [feed,bump_prefix a p r (hp a (by simp)),ih _ (fun b hb => hp b (by simp [hb]))]

private def Neighbors (u v : List ℕ) := u = v ∨ KnuthMove u v ∨ KnuthMove v u

private theorem first_feed {x y z : ℕ} (hxy : x ≤ y) (hyz : y < z) (r : List ℕ)
    (hs : r.Pairwise (· ≤ ·)) :
    (feed r [x,z,y]).1 = (feed r [z,x,y]).1 ∧
    Neighbors (feed r [x,z,y]).2 (feed r [z,x,y]).2 := by
  obtain ⟨p,t,rfl,hp,ht⟩ := bump_split x r
  have H (a : ℕ) (h : x ≤ a) (b : ℕ) (hb : b ∈ p) := (hp b hb).trans h
  rw [feed_prefix p t _ (by simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq];
                            exact ⟨hp,H z (by omega),H y hxy⟩),
      feed_prefix p t _ (by simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq];
                            exact ⟨H z (by omega),hp,H y hxy⟩)]
  have hs' := (List.pairwise_append.mp hs).2.1
  cases t with
  | nil => simp [feed,bump,Neighbors,Nat.not_lt_of_ge hxy,hyz,show ¬ z < x by omega,show x < z by omega]
  | cons a t =>
    have hxa := ht a (by simp)
    obtain ⟨ha,hst⟩ := List.pairwise_cons.mp hs'
    by_cases haz : a ≤ z
    · obtain ⟨u,o,ho⟩ : ∃ u o, bump z t = (u,o) := ⟨_,_,rfl⟩
      have hm := bump_members z t
      have hu := bump_sorted z t hst
      rw [ho] at hm hu
      obtain ⟨b,hb,hbz⟩ := bump_min y u hu hm.1 hyz
      have hba := (bump_members y u).2.2 b hb
      have hab : a ≤ b := (hm.2.1 b hba).elim (fun h => h ▸ haz) (ha b)
      have hb' : (bump y u).2 = some b := hb
      have ho' := (bump_bounds z t).2
      rw [ho] at ho'
      simp only [feed,bump,hxa,if_pos,if_neg (Nat.not_lt_of_ge haz),ho,
        if_neg (by omega : ¬ z < x),if_neg (Nat.not_lt_of_ge hxy),hb',Option.toList_some,
        List.singleton_append,List.append_nil,true_and]
      cases o with
      | none => exact Or.inl rfl
      | some c => exact Or.inr (Or.inl (.first hab (hbz.trans_lt (ho' c (by simp)).1)))
    · have hza : z < a := by omega
      cases t with
      | nil =>
        simp [feed,bump,Neighbors,hxa,hza,hyz,show x < z by omega,show ¬ z < x by omega,
          Nat.not_lt_of_ge hxy]
      | cons b t =>
        have hab := ha b (by simp)
        have hzb : z < b := by omega
        have hyb : y < b := by omega
        simp only [feed,bump,hxa,hza,hyz,show x < z by omega,hzb,hyb,if_pos,
          if_neg (by omega : ¬ z < x),if_neg (Nat.not_lt_of_ge hxy),Option.toList_some,
          List.singleton_append,List.append_nil,true_and]
        exact Or.inr (Or.inr (.second hza hab))

private theorem second_feed {x y z : ℕ} (hxy : x < y) (hyz : y ≤ z) (r : List ℕ)
    (hs : r.Pairwise (· ≤ ·)) :
    (feed r [y,x,z]).1 = (feed r [y,z,x]).1 ∧
    Neighbors (feed r [y,x,z]).2 (feed r [y,z,x]).2 := by
  obtain ⟨u,o,ho⟩ : ∃ u o, bump y r = (u,o) := ⟨_,_,rfl⟩
  have hm := bump_members y r
  have hu := bump_sorted y r hs
  rw [ho] at hm hu
  obtain ⟨b,hb,hby⟩ := bump_min x u hu hm.1 hxy
  obtain ⟨p,t,rfl,hp,ht⟩ := bump_split x u
  rw [bump_prefix _ _ _ hp] at hb
  cases t with
  | nil => simp [bump] at hb
  | cons a t =>
    have hxa := ht a (by simp)
    simp only [bump,if_pos hxa,Option.mem_some_iff] at hb
    subst b
    have haz : a ≤ z := hby.trans hyz
    have hxz : x ≤ z := hxy.le.trans hyz
    obtain ⟨v,e,he⟩ : ∃ v e, bump z t = (v,e) := ⟨_,_,rfl⟩
    simp only [feed,ho]
    rw [show bump x (p++a::t) = (p++x::t,some a) by
          simp [bump_prefix _ _ _ hp,bump,hxa],
        show bump z (p++x::t) = (p++x::v,e) by
          simp [bump_prefix _ _ _ (fun b hb => (hp b hb).trans hxz),bump,Nat.not_lt_of_ge hxz,he],
        show bump z (p++a::t) = (p++a::v,e) by
          simp [bump_prefix _ _ _ (fun b hb => (hp b hb).trans hxz),bump,Nat.not_lt_of_ge haz,he],
        show bump x (p++a::v) = (p++x::v,some a) by
          simp [bump_prefix _ _ _ hp,bump,hxa]]
    cases e with
    | none => exact ⟨rfl,Or.inl (by simp)⟩
    | some d =>
      have hd : d ∈ (bump z t).2 := by simp [he]
      have hzd := ((bump_bounds z t).2 d hd).1
      have hdt := (bump_members z t).2.2 d hd
      have hdr := (hm.2.1 d (by simp [hdt])).resolve_left (by omega)
      obtain ⟨c,hc,hcd⟩ := bump_min y r hs hdr (by omega)
      have hyc := ((bump_bounds y r).2 c hc).1
      rw [ho] at hc
      have heq : o = some c := hc
      subst o
      exact ⟨rfl,Or.inr (Or.inl (.second (hby.trans_lt hyc) hcd))⟩

private theorem insert_move {w v : List ℕ} (h : KnuthMove w v) (rs : List (List ℕ))
    (hs : Tableau rs) : insertWord rs w = insertWord rs v := by
  induction rs generalizing w v with
  | nil =>
    cases h with
    | first hxy hyz => simp [insertWord,rowInsert,bump,hyz,Nat.not_lt_of_ge hxy,
        show ¬ _ < _ from Nat.not_lt_of_ge (hxy.trans hyz.le),hxy.trans_lt hyz]
    | second hxy hyz => simp [insertWord,rowInsert,bump,hxy,Nat.not_lt_of_ge hyz,
        Nat.not_lt_of_ge (hxy.le.trans hyz)]
  | cons r rs ih =>
    have h' : (feed r w).1 = (feed r v).1 ∧ Neighbors (feed r w).2 (feed r v).2 := by
      cases h with
      | first hxy hyz => exact first_feed hxy hyz r hs.2.1
      | second hxy hyz => exact second_feed hxy hyz r hs.2.1
    rw [insert_feed,insert_feed,h'.1]
    congr 1
    rcases h'.2 with he | hm | hm
    · rw [he]
    · exact ih hm hs.2.2.2
    · exact (ih hm hs.2.2.2).symm

theorem knuth_insertion {w v : List ℕ} (h : KnuthMove w v) (p t : List ℕ) :
    insertWord [] (p++w++t) = insertWord [] (p++v++t) := by
  have hh := insert_move h _ (insertion_tableau p)
  unfold insertWord at *
  simp only [List.foldl_append]
  rw [hh]

inductive KnuthEq : List ℕ → List ℕ → Prop
  | refl (w) : KnuthEq w w
  | symm {u v} : KnuthEq u v → KnuthEq v u
  | trans {u v w} : KnuthEq u v → KnuthEq v w → KnuthEq u w
  | step {u v} (h : KnuthMove u v) (p t : List ℕ) : KnuthEq (p++u++t) (p++v++t)

theorem KnuthEq.inserts {u v : List ℕ} (h : KnuthEq u v) :
    insertWord [] u = insertWord [] v := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | step h p t => exact knuth_insertion h p t

theorem KnuthEq.context {u v : List ℕ} (h : KnuthEq u v) (p t : List ℕ) :
    KnuthEq (p++u++t) (p++v++t) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | step hm q s => simpa only [List.append_assoc] using KnuthEq.step hm (p++q) (s++t)

private theorem slide_small (x y : ℕ) (u : List ℕ) (hxy : x < y) (hs : (y::u).Pairwise (· ≤ ·)) :
    KnuthEq ((y::u)++[x]) (y::x::u) := by
  induction u generalizing y with
  | nil => exact .refl _
  | cons z u ih =>
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp hs
    have hyz := hh z (by simp)
    have h := (ih z (hxy.trans_le hyz) ht).context [y] []
    simp only [List.append_nil,List.singleton_append] at h
    exact h.trans
      ((KnuthEq.step (.second hxy hyz) [] u).symm)

private theorem slide_large (x y : ℕ) (p : List ℕ) (hxy : x < y)
    (hs : (p++[x]).Pairwise (· ≤ ·)) :
    KnuthEq (p++[y,x]) (y::(p++[x])) := by
  induction p with
  | nil => exact .refl _
  | cons a p ih =>
    obtain ⟨ha,hp⟩ := List.pairwise_cons.mp hs
    have h := (ih hp).context [a] []
    cases p with
    | nil => exact KnuthEq.step (.first (ha x (by simp)) hxy) [] []
    | cons b p =>
      have hbx := (List.pairwise_cons.mp hp).1 x (by simp)
      exact (by simpa using h : KnuthEq (a::b::(p++[y,x])) (a::y::b::(p++[x]))).trans
        (.step (.first (ha b (by simp)) (hbx.trans_lt hxy)) [] (p++[x]))

private theorem bump_eqv (a : ℕ) (r : List ℕ) (hs : r.Pairwise (· ≤ ·)) :
    KnuthEq (r++[a]) ((bump a r).2.toList ++ (bump a r).1) := by
  obtain ⟨p,t,rfl,hp,ht⟩ := bump_split a r
  rw [bump_prefix _ _ _ hp]
  cases t with
  | nil => simpa [bump] using KnuthEq.refl (p++[a])
  | cons b t =>
    have hab := ht b (by simp)
    obtain ⟨hs',hs'',_⟩ := List.pairwise_append.mp hs
    have h1 := (slide_small a b t hab hs'').context p []
    have h2 := (slide_large a b p hab (by simpa [List.pairwise_append,hs'] using hp)).context [] t
    simpa [bump,hab,List.append_assoc] using h1.trans (by simpa [List.append_assoc] using h2)

private theorem read_insert (a : ℕ) (rs : List (List ℕ)) (ht : Tableau rs) :
    KnuthEq (reading rs ++ [a]) (reading (rowInsert a rs)) := by
  induction rs generalizing a with
  | nil => exact .refl _
  | cons r rs ih =>
    obtain ⟨t,o,hb⟩ : ∃ t o, bump a r = (t,o) := ⟨_,_,rfl⟩
    have h := (bump_eqv a r ht.2.1).context (reading rs) []
    rw [hb] at h
    rw [rowInsert,hb]
    cases o with
    | none => simpa [reading,List.append_assoc] using h
    | some b =>
      exact (by simpa [reading,List.append_assoc] using h :
        KnuthEq (reading (r::rs)++[a]) ((reading rs++[b])++t)).trans
        (by simpa [reading] using (ih b ht.2.2.2).context [] t)

theorem word_reading (w : List ℕ) : KnuthEq w (reading (insertWord [] w)) := by
  suffices hh : ∀ rs, Tableau rs → KnuthEq (reading rs ++ w) (reading (insertWord rs w)) from hh [] trivial
  induction w with
  | nil => intro rs _; simpa [insertWord] using KnuthEq.refl (reading rs)
  | cons a w ih =>
    intro rs ht
    exact (by simpa [List.append_assoc] using (read_insert a rs ht).context [] w :
      KnuthEq (reading rs ++ a::w) (reading (rowInsert a rs) ++ w)).trans
      (ih _ (tableau_insert a rs ht))

theorem knuth_iff_insertion (u v : List ℕ) : KnuthEq u v ↔ insertWord [] u = insertWord [] v := by
  refine ⟨KnuthEq.inserts,fun he => ?_⟩
  have h := word_reading u
  rw [he] at h
  exact h.trans (word_reading v).symm

private theorem filter_move {u v : List ℕ} (hm : KnuthMove u v) (l h : ℕ) :
    KnuthEq (intervalWord l h u) (intervalWord l h v) := by
  cases hm with
  | @first x y z hxy hyz =>
    by_cases hx : l ≤ x ∧ x < h <;> by_cases hy : l ≤ y ∧ y < h <;> by_cases hz : l ≤ z ∧ z < h <;>
      simp only [intervalWord,List.filter_cons,List.filter_nil,decide_eq_true_eq,hx,hy,hz] <;>
      first | exact .refl _ | exact .step (.first hxy hyz) [] [] | omega
  | @second x y z hxy hyz =>
    by_cases hx : l ≤ x ∧ x < h <;> by_cases hy : l ≤ y ∧ y < h <;> by_cases hz : l ≤ z ∧ z < h <;>
      simp only [intervalWord,List.filter_cons,List.filter_nil,decide_eq_true_eq,hx,hy,hz] <;>
      first | exact .refl _ | exact .step (.second hxy hyz) [] [] | omega

theorem interval_insertion {u v : List ℕ} (he : insertWord [] u = insertWord [] v) (l h : ℕ) :
    insertWord [] (intervalWord l h u) = insertWord [] (intervalWord l h v) := by
  apply KnuthEq.inserts
  have hm := (knuth_iff_insertion u v).mpr he
  clear he
  induction hm with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | step h' p t => simpa only [intervalWord,List.filter_append] using
      (filter_move h' l h).context (intervalWord l h p) (intervalWord l h t)

theorem segment_recording {n : ℕ} {p q : Equiv.Perm (Fin n)}
    (he : recordingChain (permWord p) = recordingChain (permWord q)) (l d : ℕ) :
    recordingChain (((permWord p).drop l).take d) =
      recordingChain (((permWord q).drop l).take d) := by
  funext i k
  simp only [recordingChain,List.take_take,List.take_drop,segment_inverse_shape]
  rw [interval_insertion (inverse_of_recording he)]

theorem lengths_of_shape {T U : List (List ℕ)} (ht : Tableau T) (hu : Tableau U)
    (he : ∀ k, shapeRow T k = shapeRow U k) : T.map List.length = U.map List.length := by
  induction T generalizing U with
  | nil =>
    cases U with
    | nil => rfl
    | cons u U => exact False.elim (hu.1 (List.length_eq_zero_iff.mp (he 0).symm))
  | cons t T ih =>
    cases U with
    | nil => exact False.elim (ht.1 (List.length_eq_zero_iff.mp (he 0)))
    | cons u U => exact congrArg₂ List.cons (he 0) (ih ht.2.2.2 hu.2.2.2 (fun k => he (k+1)))

theorem adjacent_charge_of_recording {n : ℕ} {p q : Equiv.Perm (Fin n)}
    (he : recordingChain (permWord p) = recordingChain (permWord q)) (l h r : ℕ)
    {A B A' B' : List ℕ}
    (hp : A++B = ((permWord p).take h).drop l)
    (hq : A'++B' = ((permWord q).take h).drop l) : localCharge r A B = localCharge r A' B' := by
  have hh (k : ℕ) : shapeRow (insertWord [] (A++B)) k = shapeRow (insertWord [] (A'++B')) k := by
    rw [hp,hq,segment_inverse_shape,segment_inverse_shape,interval_insertion (inverse_of_recording he)]
  have hs := lengths_of_shape (insertion_tableau _) (insertion_tableau _) hh
  simpa only [localCharge,insertWord,List.map_drop] using congrArg (fun t : List ℕ => (t.drop r).sum) hs

private theorem append_row_tail (p u : List ℕ) (rs : List (List ℕ)) (hs : (p++u).Pairwise (· ≤ ·)) :
    insertWord (p::rs) u = (p++u)::rs := by
  induction u generalizing p with
  | nil => simp [insertWord]
  | cons a u ih =>
    have hp : ∀ i ∈ p, i ≤ a := fun i hi => (List.pairwise_append.mp hs).2.2 i hi a (by simp)
    have hb : bump a p = (p++[a],none) := by simpa [bump] using bump_prefix a p [] hp
    change insertWord (rowInsert a (p::rs)) u = _
    rw [rowInsert,hb]
    simpa [List.append_assoc] using ih (p++[a]) (by simpa [List.append_assoc] using hs)

private theorem sweep_straight (p u v : List ℕ) (rs : List (List ℕ)) (ha : Above u v)
    (hs : (p++u).Pairwise (· ≤ ·)) :
    insertWord ((p++v)::rs) u = (p++u)::insertWord rs v := by
  induction ha generalizing p rs with
  | nil => simpa [insertWord] using append_row_tail p _ rs hs
  | @cons a b u v hab _ ih =>
    have hp : ∀ i ∈ p, i ≤ a := fun i hi => (List.pairwise_append.mp hs).2.2 i hi a (by simp)
    have hb := bump_prefix a p (b::v) hp
    simp only [bump,if_pos hab] at hb
    change insertWord (rowInsert a ((p++b::v)::rs)) u = (p++a::u)::insertWord (rowInsert b rs) v
    rw [rowInsert,hb]
    simpa [List.append_assoc] using ih (p++[a]) (rowInsert b rs) (by simpa [List.append_assoc] using hs)

private theorem insert_above_straight (r : List ℕ) (rs : List (List ℕ)) (ht : Tableau (r::rs)) :
    insertWord rs r = r::rs := by
  induction rs generalizing r with
  | nil =>
    cases r with
    | nil => exact False.elim (ht.1 rfl)
    | cons a u => exact append_row_tail [a] u [] ht.2.1
  | cons t ts ih =>
    have h := sweep_straight [] r t ts (ht.2.2.1 t (by simp)) ht.2.1
    rw [ih t ht.2.2.2] at h
    exact h

theorem straight_word_inserts (T : List (List ℕ)) (ht : Tableau T) : insertWord [] (reading T) = T := by
  induction T with
  | nil => rfl
  | cons r rs ih =>
    change insertWord [] (reading rs ++ r) = _
    rw [show insertWord [] (reading rs ++ r) = insertWord (insertWord [] (reading rs)) r from
      List.foldl_append,ih ht.2.2.2,insert_above_straight _ _ ht]

end KRRect

namespace KRRect

open OMA.S_arxiv_2510_24490

theorem KnuthEq.perm {u v : List ℕ} (h : KnuthEq u v) : u.Perm v :=
  (reading_insertion_perm u).symm.trans (h.inserts ▸ reading_insertion_perm v)

theorem KnuthEq.reverse {u v : List ℕ} (h : KnuthEq u v) (hu : u.Nodup) :
    KnuthEq u.reverse v.reverse := by
  induction h with
  | refl => exact .refl _
  | symm h ih => exact (ih (h.perm.nodup_iff.mpr hu)).symm
  | trans h _ ih ih' => exact (ih hu).trans (ih' (h.perm.nodup_iff.mp hu))
  | step h p t =>
    have hh := (List.nodup_append.mp (List.nodup_append.mp hu).1).2.1
    cases h with
    | first hxy hyz =>
      simp only [List.nodup_cons,List.mem_cons,not_or] at hh
      simpa [List.reverse_append,List.append_assoc] using
        (KnuthEq.step (.second (lt_of_le_of_ne hxy hh.1.2.1) hyz.le) t.reverse p.reverse).symm
    | second hxy hyz =>
      simp only [List.nodup_cons,List.mem_cons,not_or] at hh
      simpa [List.reverse_append,List.append_assoc] using
        (KnuthEq.step (.first hxy.le (lt_of_le_of_ne hyz hh.1.2.1)) t.reverse p.reverse).symm

/-- Adjoin a rightmost column to the existing rows, creating rows as needed. -/
def addColumn (T : List (List ℕ)) : List ℕ → List (List ℕ)
  | [] => T
  | a::c => (T.headD [] ++ [a]) :: addColumn T.tail c

private def Fits (T : List (List ℕ)) : List ℕ → Prop
  | [] => True
  | a::c => (∀ b ∈ T.headD [], b ≤ a) ∧ Fits T.tail c

private theorem fits_tail (T : List (List ℕ)) (a : ℕ) (u : List ℕ)
    (hs : (a::u).Pairwise (· < ·)) (hf : Fits T (a::u)) : Fits T u := by
  induction u generalizing a T with
  | nil => trivial
  | cons b u ih => exact ⟨fun z hz => (hf.1 z hz).trans ((List.pairwise_cons.mp hs).1 _ (by simp)).le,
      ih _ _ (List.pairwise_cons.mp hs).2 hf.2⟩

private theorem insert_column_step (T : List (List ℕ)) (a : ℕ) (u : List ℕ)
    (hs : (a::u).Pairwise (· < ·)) (hf : Fits T (a::u)) :
    rowInsert a (addColumn T u) = addColumn T (a::u) := by
  induction u generalizing a T with
  | nil =>
    cases T with
    | nil => rfl
    | cons r rs =>
      have hh := bump_prefix a r [] hf.1
      simp [rowInsert,addColumn,show bump a r = (r++[a],none) by simpa [bump] using hh]
  | cons b u ih =>
    have hab := (List.pairwise_cons.mp hs).1 b (by simp)
    rw [addColumn,rowInsert,bump_prefix _ _ _ hf.1]
    simp only [bump,if_pos hab,addColumn]
    rw [ih _ _ (List.pairwise_cons.mp hs).2 hf.2]
    rfl

private theorem insert_column (T : List (List ℕ)) (c : List ℕ)
    (hs : c.Pairwise (· < ·)) (hf : Fits T c) :
    insertWord T c.reverse = addColumn T c := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    rw [List.reverse_cons,show insertWord T (c.reverse++[a]) = rowInsert a (insertWord T c.reverse) by
      simp [insertWord,List.foldl_append],ih (List.pairwise_cons.mp hs).2 (fits_tail _ _ _ hs hf)]
    exact insert_column_step _ _ _ hs hf

/-- Each new column is at most as tall as the previous one, and its entries are
weakly larger than the corresponding entries of its predecessor. -/
inductive LeftColumn : List ℕ → List ℕ → Prop
  | nil (u) : LeftColumn u []
  | cons {x y u v} : x ≤ y → LeftColumn u v → LeftColumn (x::u) (y::v)

private theorem fits_next {u v : List ℕ} (h : LeftColumn u v) (T : List (List ℕ)) (hf : Fits T u) :
    Fits (addColumn T u) v := by
  induction h generalizing T with
  | nil => trivial
  | cons h _ ih =>
    refine ⟨?_,ih T.tail hf.2⟩
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact (hf.1 b hb).trans h
    · exact (List.mem_singleton.mp hb) ▸ h

/-- Interpret the input lists as consecutive columns and return their rows. -/
def transposeRows (cs : List (List ℕ)) := cs.foldl addColumn []

private theorem insert_columns_aux (T : List (List ℕ)) (cs : List (List ℕ))
    (hf : ∀ c ∈ cs.head?, Fits T c) (hs : ∀ c ∈ cs, c.Pairwise (· < ·))
    (ha : cs.IsChain LeftColumn) :
    insertWord T (cs.flatMap List.reverse) = cs.foldl addColumn T := by
  induction cs generalizing T with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons,show ∀ u v : List ℕ, insertWord T (u++v) = insertWord (insertWord T u) v from
      fun _ _ => List.foldl_append,insert_column _ _ (hs c (by simp)) (hf c (by simp))]
    apply ih
    · intro d hd
      exact fits_next ((List.isChain_cons.mp ha).1 d hd) _ (hf c (by simp))
    · exact fun d hd => hs d (List.mem_cons_of_mem _ hd)
    · exact (List.isChain_cons.mp ha).2

theorem column_word_inserts (cs : List (List ℕ)) (hs : ∀ c ∈ cs, c.Pairwise (· < ·))
    (ha : cs.IsChain LeftColumn) :
    insertWord [] (cs.flatMap List.reverse) = transposeRows cs := by
  apply insert_columns_aux _ _ _ hs ha
  intro c hc
  clear hc
  induction c with
  | nil => trivial
  | cons _ _ ih => exact ⟨by simp,ih⟩

private theorem transpose_reading (T : List (List ℕ)) (ht : Tableau T) (hn : (reading T).Nodup) :
    insertWord [] (reading T).reverse = transposeRows T := by
  have hw (rs : List (List ℕ)) : (reading rs).reverse = rs.flatMap List.reverse := by
    induction rs with
    | nil => rfl
    | cons r rs ih => simp [reading,ih]
  rw [hw]
  apply column_word_inserts
  · induction T with
    | nil => simp
    | cons r rs ih =>
      obtain ⟨hn',hr,_⟩ := List.nodup_append.mp hn
      simp only [List.mem_cons,forall_eq_or_imp]
      exact ⟨(r.pairwise_iff_getElem.mpr (fun i j hi hj hij =>
        lt_of_le_of_ne ((List.pairwise_iff_getElem.mp ht.2.1) i j hi hj hij)
          (fun he => hij.ne (hr.getElem_inj_iff.mp he)))),ih ht.2.2.2 hn'⟩
  · induction T with
    | nil => simp
    | cons r rs ih =>
      apply List.isChain_cons.mpr
      refine ⟨fun s hs => ?_,ih ht.2.2.2 (List.nodup_append.mp hn).1⟩
      have hh := ht.2.2.1 s hs
      clear * - hh
      induction hh with
      | nil => exact .nil _
      | cons h _ ih' => exact .cons h.le ih'

theorem reversal_insertion (w : List ℕ) (hn : w.Nodup) :
    insertWord [] w.reverse = transposeRows (insertWord [] w) := by
  rw [((word_reading w).reverse hn).inserts]
  exact transpose_reading _ (insertion_tableau _) ((reading_insertion_perm w).nodup_iff.mpr hn)

private def addHeight (s : List ℕ) : ℕ → List ℕ
  | 0 => s
  | k+1 => (s.headD 0 + 1)::addHeight s.tail k

private theorem column_shape (T : List (List ℕ)) (u : List ℕ) :
    (addColumn T u).map List.length = addHeight (T.map List.length) u.length := by
  induction u generalizing T with
  | nil => rfl
  | cons a u ih =>
    cases T <;> simp [addColumn,addHeight,ih]

private theorem transposed_shape (T : List (List ℕ)) :
    (transposeRows T).map List.length = (T.map List.length).foldl addHeight [] := by
  suffices hh : ∀ rs : List (List ℕ), (T.foldl addColumn rs).map List.length =
      (T.map List.length).foldl addHeight (rs.map List.length) from hh []
  induction T with
  | nil => intro _; rfl
  | cons r rs ih =>
    intro rows
    simp [ih,column_shape]

private def wordShape (w : List ℕ) := (insertWord [] w).map List.length

private theorem reverse_shape_congr {u v : List ℕ} (hu : u.Nodup) (hv : v.Nodup)
    (he : wordShape u = wordShape v) : wordShape u.reverse = wordShape v.reverse := by
  simp only [wordShape,reversal_insertion u hu,reversal_insertion v hv,transposed_shape]
  unfold wordShape at he
  rw [he]

private theorem inverse_shape {n : ℕ} (p : Equiv.Perm (Fin n)) :
    wordShape (permWord p) = wordShape (permWord p.symm) := by
  apply lengths_of_shape (insertion_tableau _) (insertion_tableau _)
  intro k
  have hh (t : Equiv.Perm (Fin n)) : growth (permWord t) n n k = shapeRow (insertWord [] (permWord t)) k := by
    have hb : low n (permWord t) = permWord t := List.filter_eq_self.mpr (by
      intro a ha
      obtain ⟨b,rfl⟩ := List.mem_ofFn.mp ha
      simp)
    rw [growth_shape,List.take_of_length_le (by simp [permWord]),hb]
  rw [← hh,← hh,growth_inverse]

private theorem word_rev {n : ℕ} (p : Equiv.Perm (Fin n)) :
    permWord (Fin.revPerm.trans p) = (permWord p).reverse := by
  apply List.ext_getElem (by simp [permWord])
  intro i hi hi'
  simp [permWord,List.getElem_reverse,Fin.rev,Nat.sub_sub,Nat.add_comm]

private theorem word_nodup {n : ℕ} (p : Equiv.Perm (Fin n)) : (permWord p).Nodup :=
  List.nodup_ofFn_ofInjective (Fin.val_injective.comp p.injective)

theorem permutation_revcomp_shape {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (insertWord [] (permWord (p.trans Fin.revPerm)).reverse).map List.length =
      (insertWord [] (permWord p)).map List.length := by
  have hc : wordShape (permWord (p.trans Fin.revPerm)) = wordShape (permWord p).reverse := by
    rw [inverse_shape (p.trans Fin.revPerm)]
    change wordShape (permWord (Fin.revPerm.trans p.symm)) = _
    rw [word_rev]
    exact reverse_shape_congr (word_nodup _) (word_nodup _) (inverse_shape p).symm
  simpa only [wordShape,List.reverse_reverse] using reverse_shape_congr (word_nodup _) (List.nodup_reverse.mpr (word_nodup p)) hc

private theorem embed_shape {m n : ℕ} (f : Fin m → Fin n) (hf : StrictMono f)
    (p : Equiv.Perm (Fin m)) :
    wordShape (List.ofFn (fun i => (f (p i)).val)) = wordShape (permWord p) := by
  have hc : Compatible p f := ⟨hf.monotone, fun _ _ hab he => False.elim ((hf hab).ne he)⟩
  have hh := insertion_destandardize (extend_mono hf.monotone) _ (stable_rank_word hc)
  have he : (permWord p).map (extendRanks f) = List.ofFn (fun i => (f (p i)).val) := by
    simp [permWord,List.map_ofFn,Function.comp_def,extendRanks]
  change insertWord [] ((permWord p).map (extendRanks f)) = (insertWord [] (permWord p)).map _ at hh
  rw [he] at hh
  simp [wordShape,hh,Function.comp_def]

def revcomp (n : ℕ) (w : List ℕ) := (w.map (fun x => n-(x+1))).reverse

theorem revcomp_shape (n : ℕ) (w : List ℕ) (hn : w.Nodup) (hb : ∀ a ∈ w, a < n) :
    (insertWord [] (revcomp n w)).map List.length = (insertWord [] w).map List.length := by
  let v (i : Fin w.length) : Fin n := ⟨w[i.val],hb _ (List.getElem_mem ..)⟩
  let s := Tuple.sort v
  let f := v ∘ s
  have hvi : Function.Injective v := fun _ _ h => Fin.ext (hn.getElem_inj_iff.mp (congrArg Fin.val h))
  have hf : StrictMono f := (Tuple.monotone_sort v).strictMono_of_injective (hvi.comp s.injective)
  let g (i : Fin w.length) := (f i.rev).rev
  have hg : StrictMono g := fun _ _ h => Fin.rev_lt_rev.mpr (hf (Fin.rev_lt_rev.mpr h))
  let p := s.symm
  let t := Fin.revPerm.trans (p.trans Fin.revPerm)
  have he : List.ofFn (fun i => (f (p i)).val) = w := by
    simp [f,p,v,Function.comp_def]
  have he' : List.ofFn (fun i => (g (t i)).val) = revcomp n w := by
    apply List.ext_getElem (by simp [revcomp])
    intro i hi hi'
    simp [revcomp,g,t,f,p,v,Function.comp_def,List.getElem_reverse,Nat.sub_sub,Nat.add_comm]
  change wordShape (revcomp n w) = wordShape w
  rw [← he',embed_shape _ hg]
  apply Eq.trans _ ((embed_shape f hf p).symm.trans (congrArg wordShape he))
  rw [show permWord t = (permWord (p.trans Fin.revPerm)).reverse from word_rev _]
  exact permutation_revcomp_shape p

private theorem revcomp_append (n : ℕ) (u v : List ℕ) :
    revcomp n (u++v) = revcomp n v ++ revcomp n u := by simp [revcomp]

theorem revcomp_twice (n : ℕ) (w : List ℕ) (hb : ∀ a ∈ w, a < n) :
    revcomp n (revcomp n w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have hh := revcomp_append n (revcomp n w) [n-(a+1)]
    rw [show revcomp n (a::w) = revcomp n w ++ [n-(a+1)] by simp [revcomp],hh,
      ih (fun b hm => hb b (List.mem_cons_of_mem _ hm))]
    have ha := hb a (by simp)
    simp [revcomp,show n-(n-(a+1)+1) = a by omega]

theorem KnuthEq.revcomp {u v : List ℕ} (hm : KnuthEq u v) (n : ℕ) (hb : ∀ a ∈ u, a < n) :
    KnuthEq (KRRect.revcomp n u) (KRRect.revcomp n v) := by
  induction hm with
  | refl => exact .refl _
  | symm h ih => exact (ih (fun a ha => hb a (h.perm.mem_iff.mp ha))).symm
  | trans h _ ih ih' => exact (ih hb).trans (ih' (fun a ha => hb a (h.perm.mem_iff.mpr ha)))
  | step h p t =>
    rw [revcomp_append,revcomp_append,revcomp_append,revcomp_append]
    cases h with
    | @first x y z hxy hyz =>
      have hz := hb z (by simp)
      have h := KnuthEq.step (.second (by omega : n-(z+1) < n-(y+1)) (by omega : n-(y+1) ≤ n-(x+1)))
        (KRRect.revcomp n t) (KRRect.revcomp n p)
      simpa [KRRect.revcomp,List.append_assoc] using h
    | @second x y z hxy hyz =>
      have hz := hb z (by simp)
      have h := KnuthEq.step (.first (by omega : n-(z+1) ≤ n-(y+1)) (by omega : n-(y+1) < n-(x+1)))
        (KRRect.revcomp n t) (KRRect.revcomp n p)
      simpa [KRRect.revcomp,List.append_assoc] using h

/-- Rectify a rotated and complemented straight tableau by inserting its word. -/
def evacuate (n : ℕ) (T : List (List ℕ)) := insertWord [] (revcomp n (reading T))

theorem evacuate_shape (n : ℕ) (T : List (List ℕ)) (ht : Tableau T)
    (hn : (reading T).Nodup) (hb : ∀ a ∈ reading T, a < n) :
    (evacuate n T).map List.length = T.map List.length := by
  rw [evacuate,revcomp_shape n _ hn hb,straight_word_inserts _ ht]

theorem evacuate_twice (n : ℕ) (T : List (List ℕ)) (ht : Tableau T) (hb : ∀ a ∈ reading T, a < n) :
    evacuate n (evacuate n T) = T := by
  have hh (a : ℕ) (ha : a ∈ revcomp n (reading T)) : a < n := by
    obtain ⟨b,hb',rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
    have := hb b hb'
    change n-(b+1) < n
    omega
  have h := ((word_reading _).revcomp n hh).inserts
  rw [revcomp_twice n _ hb,straight_word_inserts _ ht] at h
  exact h.symm

/-- For a fixed standard straight tableau, there is exactly one rotated
straight filling (encoded by its unrotated, complemented rows) rectifying to it. -/
theorem rotated_rectification {n : ℕ} (T : List (List ℕ)) (ht : Tableau T)
    (hn : (reading T).Nodup) (hb : ∀ a ∈ reading T, a < n) :
    ∃! U : List (List ℕ), Tableau U ∧ U.map List.length = T.map List.length ∧
      (∀ a ∈ reading U, a < n) ∧ (reading U).Perm (revcomp n (reading T)) ∧ evacuate n U = T := by
  have he := reading_insertion_perm (revcomp n (reading T))
  have hU : ∀ a ∈ reading (evacuate n T), a < n := by
    intro a ha
    obtain ⟨b,hb',rfl⟩ := List.mem_map.mp (List.mem_reverse.mp (he.mem_iff.mp ha))
    have := hb b hb'
    change n-(b+1) < n
    omega
  refine ⟨evacuate n T,⟨insertion_tableau _,evacuate_shape n T ht hn hb,hU,he,evacuate_twice n T ht hb⟩,?_⟩
  rintro U ⟨ht',_,hb',_,h⟩
  rw [← h,evacuate_twice n U ht' hb']

end KRRect

namespace KRRect

open OMA.S_arxiv_2510_24490

/-- The second tableau has one additional letter at the right end of row k. -/
inductive Extra (m : ℕ) : ℕ → List (List ℕ) → List (List ℕ) → Prop
  | bottom : Extra m 0 [] [[m]]
  | top {u rs} : Extra m 0 (u::rs) ((u++[m])::rs)
  | lower {u rs ts k} : Extra m k rs ts → Extra m (k+1) (u::rs) (u::ts)

private def Bounded (m : ℕ) (T : List (List ℕ)) := ∀ u ∈ T, ∀ b ∈ u, b < m

theorem reading_mem (a : ℕ) (T : List (List ℕ)) :
    a ∈ reading T ↔ ∃ u ∈ T, a ∈ u := by
  induction T with
  | nil => simp [reading]
  | cons r rs ih => simp [reading,ih,or_comm]

private theorem bounded_insertWord (m : ℕ) (w : List ℕ) (hb : ∀ a ∈ w, a < m) :
    Bounded m (insertWord [] w) := fun r hr _ ha =>
  hb _ ((reading_insertion_perm w).mem_iff.mp ((reading_mem ..).mpr ⟨r,hr,ha⟩))

private theorem extra_insert_max (m : ℕ) (T : List (List ℕ)) (ht : Bounded m T) :
    Extra m 0 T (rowInsert m T) := by
  cases T with
  | nil => exact .bottom
  | cons r rs =>
    have h : bump m r = (r++[m],none) := by
      simpa [bump] using bump_prefix m r [] (fun b hb => (ht r (by simp) b hb).le)
    simpa [rowInsert,h] using (Extra.top (m := m) (u := r) (rs := rs))

private theorem bump_extra (a m : ℕ) (ha : a < m) (r : List ℕ) :
    bump a (r++[m]) = match bump a r with
      | (u,none) => (u,some m)
      | (u,some b) => (u++[m],some b) := by
  induction r with
  | nil => simp [bump,ha]
  | cons x r ih =>
    by_cases h : a < x
    · simp [bump,h]
    · simp only [List.cons_append,bump,if_neg h,ih]
      cases he : bump a r with
      | mk u o => cases o <;> rfl

private theorem Extra.insert {m k : ℕ} {T U : List (List ℕ)} (h : Extra m k T U)
    (ht : Bounded m T) (a : ℕ) (ha : a < m) :
    ∃ j, k ≤ j ∧ j ≤ k+1 ∧ Extra m j (rowInsert a T) (rowInsert a U) := by
  induction h generalizing a with
  | bottom =>
    exact ⟨1,by omega,by omega,by simpa [rowInsert,bump,ha] using
      (Extra.lower (u := [a]) (Extra.bottom (m := m)))⟩
  | @top u rs =>
    obtain ⟨v,o,he⟩ : ∃ v o, bump a u = (v,o) := ⟨_,_,rfl⟩
    have hh := bump_extra a m ha u
    rw [he] at hh
    cases o with
    | none =>
      exact ⟨1,by omega,by omega,by simpa only [rowInsert,he,hh] using
        (Extra.lower (u := v) (extra_insert_max m rs (fun r hr => ht r (List.mem_cons_of_mem _ hr))))⟩
    | some b =>
      exact ⟨0,by omega,by omega,by simpa only [rowInsert,he,hh] using
        (Extra.top (m := m) (u := v) (rs := rowInsert b rs))⟩
  | @lower u rs ts k h ih =>
    obtain ⟨v,o,he⟩ : ∃ v o, bump a u = (v,o) := ⟨_,_,rfl⟩
    cases o with
    | none => exact ⟨_,le_rfl,by omega,by simpa only [rowInsert,he] using Extra.lower (u := v) h⟩
    | some b =>
      have hm := (bump_members a u).2.2 b (by simp [he])
      obtain ⟨j,hj,hj',hh⟩ := ih (fun r hr => ht r (List.mem_cons_of_mem _ hr))
        b (ht u (by simp) b hm)
      exact ⟨j+1,by omega,by omega,by simpa only [rowInsert,he] using Extra.lower (u := v) hh⟩

theorem erase_max_suffix (m : ℕ) (w t : List ℕ) (hb : ∀ a ∈ w++t, a < m) :
    ∃ k ≤ t.length, Extra m k (insertWord [] (w++t)) (insertWord [] (w++[m]++t)) := by
  induction t using List.reverseRecOn with
  | nil =>
    have hh := extra_insert_max m _ (bounded_insertWord m w (by simpa using hb))
    exact ⟨0,le_rfl,by simpa [insertWord,List.foldl_append] using hh⟩
  | append_singleton t a ih =>
    have h' : ∀ b ∈ w++t, b < m := fun b h => hb b (by
      rw [← List.append_assoc]; exact List.mem_append_left _ h)
    obtain ⟨k,hk,h⟩ := ih h'
    obtain ⟨j,_,hj,hj'⟩ := h.insert (bounded_insertWord m _ h') a (hb a (by simp))
    exact ⟨j,by simp; omega,by simpa [insertWord,List.foldl_append] using hj'⟩

theorem Extra.drop_eq {m k : ℕ} {T U : List (List ℕ)} (h : Extra m k T U) {r : ℕ} (hk : k < r) :
    U.drop r = T.drop r := by
  induction h generalizing r with
  | bottom => cases r <;> simp_all
  | top => cases r <;> simp_all
  | lower _ ih => cases r with
    | zero => omega
    | succ r => exact ih (by omega)

theorem erase_max_charge (m r : ℕ) (u v t : List ℕ) (hb : ∀ a ∈ u++v++t, a < m)
    (ht : t.length < r) : localCharge r u (v++[m]++t) = localCharge r u (v++t) := by
  obtain ⟨k,hk,hh⟩ := erase_max_suffix m (u++v) t hb
  simpa only [localCharge,insertWord,List.append_assoc] using
    congrArg (fun T : List (List ℕ) => (T.map List.length).sum) (hh.drop_eq (lt_of_le_of_lt hk ht))

private def weightedCharge {c : ℕ} (S : Rectangle) (i : ℕ) (T : Fin c → List ℕ) :=
  semichargeFrom i (List.ofFn (fun j => (S,T j)))

private theorem weighted_succ {c : ℕ} (S : Rectangle) (i : ℕ) (T : Fin (c+2) → List ℕ) :
    weightedCharge S i T = i * localCharge S.1 (T 0) (T 1) +
      weightedCharge S (i+1) (fun j => T j.succ) := by
  unfold weightedCharge
  rw [List.ofFn_succ,List.ofFn_succ (f := fun j : Fin (c+1) => (S,T j.succ))]
  simp only [semichargeFrom]
  rfl

private theorem weighted_shift (c b : ℕ) (S : Rectangle) (T U : Fin (c+1) → List ℕ)
    (k : Fin (c+1) → ℕ)
    (h : ∀ j : Fin c, localCharge S.1 (U j.castSucc) (U j.succ) + k j.castSucc =
      localCharge S.1 (T j.castSucc) (T j.succ) + k j.succ) :
    weightedCharge S (b+1) U + b*k 0 + ∑ j, k j =
      weightedCharge S (b+1) T + (b+1+c)*k (Fin.last c) := by
  induction c generalizing b with
  | zero =>
    simp [weightedCharge,List.ofFn_succ,semichargeFrom,Nat.add_mul]
  | succ c ih =>
    have H := ih (b+1) (fun j => T j.succ) (fun j => U j.succ) (fun j => k j.succ)
      (fun j => h j.succ)
    have h0 := congrArg (fun z : ℕ => (b+1)*z) (h 0)
    rw [weighted_succ,weighted_succ,Fin.sum_univ_succ]
    change (b+1)*(localCharge S.1 (U 0) (U 1) + k 0) =
      (b+1)*(localCharge S.1 (T 0) (T 1) + k 1) at h0
    change weightedCharge S (b+1+1) (fun j => U j.succ) + (b+1)*k 1 + (∑ j : Fin (c+1), k j.succ) =
      weightedCharge S (b+1+1) (fun j => T j.succ) + (b+1+1+c)*k (Fin.last (c+1)) at H
    nlinarith only [H,h0]

/-- Local changes telescope even when the moved letter is in an end factor. -/
theorem promotion_energy_mod {v c : ℕ} {S : Rectangle} (T U : Fin (c+1) → Filling v S)
    (k : Fin (c+1) → ℕ)
    (h : ∀ j : Fin c,
      localCharge S.1 (rowWord (U j.castSucc)) (rowWord (U j.succ)) + k j.castSucc =
      localCharge S.1 (rowWord (T j.castSucc)) (rowWord (T j.succ)) + k j.succ) :
    Nat.ModEq (c+1) (singleBlockEnergy U + ∑ j, k j) (singleBlockEnergy T) := by
  have H := weighted_shift c 0 S (fun j => rowWord (T j)) (fun j => rowWord (U j)) k h
  simp only [weightedCharge,List.ofFn_eq_map,Nat.zero_add,Nat.zero_mul,Nat.add_zero] at H
  simp only [Nat.ModEq,singleBlockEnergy,H,Nat.add_comm 1 c,Nat.add_mul_mod_self_left]

theorem energy_as_sum {n c : ℕ} {S : Rectangle} (T : Fin (c+1) → Filling n S) :
    singleBlockEnergy T = ∑ j : Fin c, (j.val+1)*localCharge S.1 (rowWord (T j.castSucc)) (rowWord (T j.succ)) := by
  suffices hh : ∀ (i : ℕ) (u : Fin (c+1) → List ℕ), weightedCharge S i u =
      ∑ j : Fin c, (i+j.val)*localCharge S.1 (u j.castSucc) (u j.succ) by
    simpa only [weightedCharge,singleBlockEnergy,List.ofFn_eq_map,Nat.add_comm 1] using hh 1 (fun j => rowWord (T j))
  clear T
  induction c with
  | zero => intro i u; simp [weightedCharge,List.ofFn_succ,semichargeFrom]
  | succ c ih =>
    intro i u
    rw [weighted_succ,Fin.sum_univ_succ,ih]
    simp [Nat.add_left_comm,Nat.add_comm]

theorem energy_of_local_charges {n c : ℕ} {S : Rectangle} (T U : Fin (c+1) → Filling n S)
    (h : ∀ j : Fin c, localCharge S.1 (rowWord (U j.castSucc)) (rowWord (U j.succ)) =
      localCharge S.1 (rowWord (T j.castSucc)) (rowWord (T j.succ))) :
    singleBlockEnergy U = singleBlockEnergy T := by
  have H := weighted_shift c 0 S (fun j => rowWord (T j)) (fun j => rowWord (U j)) (fun _ => 0)
    (fun j => by simpa using h j)
  simpa only [weightedCharge,singleBlockEnergy,List.ofFn_eq_map,Nat.zero_add,Nat.mul_zero,
    Nat.add_zero,Finset.sum_const_zero] using H

private theorem above_lower_bound {u v : List ℕ} (h : Above u v) (lo : ℕ)
    (hu : ∀ a ∈ u, lo ≤ a) : ∀ a ∈ v, lo+1 ≤ a := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    simp only [List.mem_cons,forall_eq_or_imp] at hu ⊢
    exact ⟨hu.1.trans_lt h,ih hu.2⟩

theorem insertion_height (n : ℕ) (w : List ℕ) (hb : ∀ a ∈ w, a < n) :
    (insertWord [] w).length ≤ n := by
  suffices hh : ∀ T : List (List ℕ), Tableau T → Bounded n T → ∀ lo ≤ n,
      (∀ a ∈ T.headD [], lo ≤ a) → T.length + lo ≤ n by
    simpa using hh _ (insertion_tableau _) (bounded_insertWord n w hb) 0 (Nat.zero_le _) (by simp)
  intro T
  induction T with
  | nil => simp
  | cons r rs ih =>
    intro ht hB lo _ hlow
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil r ht.1
    have hlo := (hlow a ha).trans_lt (hB r (by simp) a ha)
    have hnext : ∀ b ∈ rs.headD [], lo+1 ≤ b := by
      cases rs with
      | nil => simp
      | cons s rs => exact above_lower_bound (ht.2.2.1 s (by simp)) lo hlow
    have hh := ih ht.2.2.2 (fun u hu => hB u (List.mem_cons_of_mem _ hu)) (lo+1) hlo hnext
    simp only [List.length_cons]
    omega

end KRRect

namespace KRRect

open OMA.S_arxiv_2510_24490

def rectColumn {v : ℕ} {S : Rectangle} (T : Filling v S) (c : Fin S.2) :=
  List.ofFn (fun r : Fin S.1 => (T r c).val)

def columnWord {v : ℕ} {S : Rectangle} (T : Filling v S) :=
  (List.finRange S.2).flatMap (fun c => (rectColumn T c).reverse)

private theorem addColumn_ofFn {n : ℕ} (u : Fin n → List ℕ) (f : Fin n → ℕ) :
    addColumn (List.ofFn u) (List.ofFn f) = List.ofFn (fun i => u i ++ [f i]) := by
  induction n with
  | zero => simp [addColumn]
  | succ n ih => simp only [List.ofFn_succ,addColumn,List.headD_cons,List.tail_cons,ih]

private theorem column_of_empty {n : ℕ} (f : Fin n → ℕ) :
    addColumn [] (List.ofFn f) = List.ofFn (fun i => [f i]) := by
  induction n with
  | zero => simp [addColumn]
  | succ n ih => simp only [List.ofFn_succ,addColumn,List.headD_nil,List.tail_nil,List.nil_append,ih]

private theorem left_ofFn {n : ℕ} {f g : Fin n → ℕ} (h : ∀ i, f i ≤ g i) :
    LeftColumn (List.ofFn f) (List.ofFn g) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ (f := g)]
    exact .cons (h 0) (ih (fun i => h i.succ))

theorem columnWord_insertion {v : ℕ} {S : Rectangle} (T : Filling v S) (ht : IsSemistandard T)
    (hs : 0 < S.2) : insertWord [] (columnWord T) = insertWord [] (rowWord T) := by
  let col := rectColumn T
  have hc : ∀ u ∈ (List.finRange S.2).map col, u.Pairwise (· < ·) := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    exact List.pairwise_ofFn.mpr (fun _ _ h => ht.2 _ _ _ h)
  have hl : ((List.finRange S.2).map col).IsChain LeftColumn := by
    apply List.Pairwise.isChain
    apply List.pairwise_map.mpr
    exact (List.sortedLT_finRange _).pairwise.imp (fun h => left_ofFn (fun _ => ht.1 _ _ _ h.le))
  have he (l : List (Fin S.2)) (hn : l ≠ []) : transposeRows (l.map col) =
      List.ofFn (fun r => l.map (fun c => (T r c).val)) := by
    induction l using List.reverseRecOn with
    | nil => exact False.elim (hn rfl)
    | append_singleton l c ih =>
      by_cases hh : l = []
      · subst l
        simp [transposeRows,col,rectColumn,column_of_empty]
      · simp only [transposeRows,List.map_append,List.map_cons,List.map_nil,List.foldl_append,
          List.foldl_cons,List.foldl_nil] at ih ⊢
        rw [ih hh]
        exact addColumn_ofFn _ _
  rw [rowWord_inserts _ ht hs]
  have h := column_word_inserts _ hc hl
  rw [he _ (by intro he'; have := congrArg List.length he'; simp at this; omega)] at h
  simpa only [columnWord,List.flatMap_map,Function.comp_def,col,List.ofFn_eq_map] using h

private theorem column_final {v r s : ℕ} (T : Filling v (r+1,s+1)) :
    ∃ p t, columnWord T = p++[(T (Fin.last r) (Fin.last s)).val]++t ∧ t.length = r := by
  unfold columnWord
  rw [List.finRange_succ_last,List.flatMap_append]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  unfold rectColumn
  rw [List.ofFn_succ_last,List.reverse_append]
  refine ⟨((List.finRange s).map Fin.castSucc).flatMap (fun c => (rectColumn T c).reverse),
    (List.ofFn (fun i : Fin r => (T i.castSucc (Fin.last s)).val)).reverse,?_,by simp⟩
  simp only [rectColumn,List.reverse_singleton,List.append_assoc]

theorem right_max_corner {v r s : ℕ} (T : Filling v (r+1,s+1)) (ht : IsSemistandard T)
    (u : List ℕ) (m : ℕ) (hm : (T (Fin.last r) (Fin.last s)).val = m)
    (hn : (u++columnWord T).Nodup) (hb : ∀ a ∈ u++columnWord T, a ≤ m) :
    ∃ k < r+1, Extra m k (insertWord [] (low m (u++rowWord T))) (insertWord [] (u++rowWord T)) := by
  obtain ⟨p,t,hp,hlen⟩ := column_final T
  rw [hm] at hp
  have hword : u++columnWord T = (u++p)++[m]++t := by simp [hp,List.append_assoc]
  rw [hword] at hn hb
  have hh : ∀ a ∈ (u++p)++t, a < m := by
    intro a ha
    have H := List.mem_append.mp ha
    have hle := hb a (by simp only [List.mem_append,List.mem_singleton] at ha ⊢; tauto)
    apply lt_of_le_of_ne hle
    rintro rfl
    simp only [List.append_assoc,List.singleton_append,List.nodup_append,List.nodup_cons,
      List.mem_append,List.mem_cons] at hn
    simp only [List.mem_append] at H
    rcases H with (ha | ha) | ha <;> grind
  have he := ((knuth_iff_insertion _ _).mpr (columnWord_insertion _ ht (by omega))).context u []
  simp only [List.append_nil] at he
  have hlow : low m (u++columnWord T) = (u++p)++t := by
    rw [hword]
    have h1 : low m (u++p) = u++p := List.filter_eq_self.mpr (by
      intro a ha
      simpa only [decide_eq_true_eq] using hh a (List.mem_append_left _ ha))
    have h2 : low m t = t := List.filter_eq_self.mpr (by
      intro a ha
      simpa only [decide_eq_true_eq] using hh a (List.mem_append_right _ ha))
    unfold low at *
    rw [List.filter_append,List.filter_append,h1,h2]
    simp
  have hrest := congrArg (restrictRows m) he.inserts
  rw [restrict_insertion,restrict_insertion] at hrest
  rw [← hrest,← he.inserts,hlow,hword]
  obtain ⟨k,hk,h⟩ := erase_max_suffix m (u++p) t hh
  exact ⟨k,by omega,h⟩

theorem shape_lookup (T : List (List ℕ)) (k : ℕ) :
    shapeRow T k = ((T.map List.length)[k]?).getD 0 := by
  induction k generalizing T with
  | zero => cases T <;> rfl
  | succ k ih => cases T <;> exact ih _

private theorem cover_le {s t : List ℕ} (h : ShapeCover s t) (k : ℕ) :
    s[k]?.getD 0 ≤ t[k]?.getD 0 := by
  induction h generalizing k with
  | bottom => cases k <;> simp
  | top => cases k <;> simp
  | lower _ ih => cases k with
    | zero => rfl
    | succ k => exact ih k

theorem shape_grows (T : List (List ℕ)) (ht : Tableau T) (w : List ℕ) (k : ℕ) :
    shapeRow T k ≤ shapeRow (insertWord T w) k := by
  induction w generalizing T with
  | nil => rfl
  | cons a w ih =>
    have hh := cover_le (insertion_cover a T ht) k
    rw [← shape_lookup,← shape_lookup] at hh
    exact hh.trans (ih _ (tableau_insert a T ht))

private theorem rectangle_width {v r s : ℕ} (A : Filling v (r,s)) (hA : IsSemistandard A)
    (hs : 0 < s) {k : ℕ} (hk : k < r) : shapeRow (insertWord [] (rowWord A)) k = s := by
  rw [rowWord_inserts _ hA hs,shape_lookup]
  simp [List.getElem?_map,List.getElem?_eq_getElem (by simpa using hk : k < (List.finRange r).length)]

/-- In a two-rectangle product the maximum in the right factor lies in the top
rectangle-height rows and strictly past the rectangle width. Row and column
indices start at zero. -/
theorem right_max_location {v r s : ℕ} (A B : Filling v (r+1,s+1))
    (hA : IsSemistandard A) (hB : IsSemistandard B) (m : ℕ)
    (hm : (B (Fin.last r) (Fin.last s)).val = m)
    (hn : (rowWord A ++ columnWord B).Nodup) (hb : ∀ a ∈ rowWord A ++ columnWord B, a ≤ m) :
    let T := insertWord [] (low m (rowWord A ++ rowWord B))
    ∃ k < r+1, s+1 ≤ shapeRow T k ∧ Extra m k T (insertWord [] (rowWord A ++ rowWord B)) := by
  obtain ⟨k,hk,h⟩ := right_max_corner B hB _ m hm hn hb
  refine ⟨k,hk,?_,h⟩
  have hh : low m (rowWord A) = rowWord A := by
    apply List.filter_eq_self.mpr
    intro a ha
    have H := hb a (List.mem_append_left _ ha)
    have hne := (List.nodup_append.mp hn).2.2 a ha
    obtain ⟨p,t,hp,_⟩ := column_final B
    rw [hp,hm] at hne
    simp only [decide_eq_true_eq]
    exact lt_of_le_of_ne H (fun he => hne a (by simp [he]) rfl)
  have he : low m (rowWord A ++ rowWord B) = rowWord A ++ low m (rowWord B) := by
    unfold low at *
    rw [List.filter_append,hh]
  rw [he,show ∀ u v : List ℕ, insertWord [] (u++v) = insertWord (insertWord [] u) v from
    fun _ _ => List.foldl_append]
  exact (rectangle_width A hA (by omega) hk).ge.trans (shape_grows _ (insertion_tableau _) _ k)

end KRRect

namespace KRRect

open OMA.S_arxiv_2510_24490

private theorem added_width (T : List (List ℕ)) (u : List ℕ) (k : ℕ) :
    shapeRow (addColumn T u) k = shapeRow T k + (if k < u.length then 1 else 0) := by
  induction u generalizing T k with
  | nil => simp [addColumn]
  | cons a u ih =>
    cases k with
    | zero => simp [addColumn,shapeRow]
    | succ k => simpa only [addColumn,shapeRow,List.tail_cons,List.length_cons,Nat.succ_lt_succ_iff] using ih T.tail k

theorem transpose_width (T : List (List ℕ)) (k : ℕ) :
    shapeRow (transposeRows T) k = (T.filter (fun r => decide (k < r.length))).length := by
  suffices hh : ∀ U, shapeRow (T.foldl addColumn U) k =
      shapeRow U k + (T.filter (fun r => decide (k < r.length))).length by
    have hn : shapeRow [] k = 0 := by
      clear hh
      induction k with
      | zero => rfl
      | succ k ih => exact ih
    simpa [transposeRows,hn] using hh []
  induction T with
  | nil => simp
  | cons r rs ih =>
    intro U
    by_cases h : k < r.length <;> simp [ih,added_width,h]
    omega

private def widthCount (j : ℕ) (T : List (List ℕ)) := (T.filter (fun r => decide (j < r.length))).length

private theorem width_cons (j : ℕ) (u : List ℕ) (T : List (List ℕ)) :
    widthCount j (u::T) = widthCount j T + (if j < u.length then 1 else 0) := by
  by_cases h : j < u.length <;> simp [widthCount,h]

theorem Extra.transposed_growth {m k : ℕ} {T U : List (List ℕ)} (h : Extra m k T U) :
    let j := shapeRow T k
    shapeRow (transposeRows U) j = shapeRow (transposeRows T) j + 1 := by
  simp only [transpose_width]
  change widthCount (shapeRow T k) U = widthCount (shapeRow T k) T + 1
  induction h with
  | bottom => rfl
  | top => simp [width_cons,shapeRow]
  | lower _ ih => simp only [shapeRow,List.tail_cons,width_cons]; omega

theorem Extra.unique_row {m k j : ℕ} {T U : List (List ℕ)} (h : Extra m k T U)
    (hj : shapeRow U j ≠ shapeRow T j) : k = j := by
  induction h generalizing j with
  | bottom => cases j with
    | zero => rfl
    | succ j => exact False.elim (hj rfl)
  | top => cases j with
    | zero => rfl
    | succ j => exact False.elim (hj rfl)
  | lower _ ih => cases j with
    | zero => exact False.elim (hj rfl)
    | succ j => exact congrArg Nat.succ (ih hj)

private theorem extra_reverse_indices {w t : List ℕ} {m i j : ℕ} (hw : w.Nodup) (ht : t.Nodup)
    (h : Extra m i (insertWord [] t) (insertWord [] w))
    (h' : Extra m j (insertWord [] t.reverse) (insertWord [] w.reverse)) :
    i = shapeRow (insertWord [] t.reverse) j ∧ j = shapeRow (insertWord [] t) i := by
  constructor
  · have H := h'.transposed_growth
    rw [← reversal_insertion _ (List.nodup_reverse.mpr hw),← reversal_insertion _ (List.nodup_reverse.mpr ht),
      List.reverse_reverse,List.reverse_reverse] at H
    exact h.unique_row (by omega)
  · have H := h.transposed_growth
    rw [← reversal_insertion _ hw,← reversal_insertion _ ht] at H
    exact h'.unique_row (by omega)

private theorem bottom_row_end {v r s : ℕ} (T : Filling v (r+1,s+1)) :
    ∃ t p, rowWord T = t++[(T (Fin.last r) (Fin.last s)).val]++p ∧ t.length = s := by
  unfold rowWord
  rw [List.finRange_succ_last (n := r),List.reverse_append]
  simp only [List.reverse_singleton,List.singleton_append,List.flatMap_cons]
  rw [List.finRange_succ_last,List.map_append,List.map_singleton]
  exact ⟨_,_,rfl,by simp⟩

private theorem extra_of_split (m : ℕ) (p t : List ℕ) (hn : (p++[m]++t).Nodup)
    (hb : ∀ a ∈ p++[m]++t, a ≤ m) :
    ∃ k ≤ t.length, Extra m k (insertWord [] (low m (p++[m]++t))) (insertWord [] (p++[m]++t)) := by
  have hh : ∀ a ∈ p++t, a < m := by
    intro a ha
    simp only [List.mem_append] at ha
    have H := hb a (by simp only [List.mem_append,List.mem_singleton]; tauto)
    apply lt_of_le_of_ne H
    rintro rfl
    simp only [List.append_assoc,List.singleton_append,List.nodup_append,List.nodup_cons,
      List.mem_cons] at hn
    rcases ha with ha | ha <;> grind
  have h1 : low m p = p := List.filter_eq_self.mpr fun a ha =>
    decide_eq_true (hh a (List.mem_append_left _ ha))
  have h2 : low m t = t := List.filter_eq_self.mpr fun a ha =>
    decide_eq_true (hh a (List.mem_append_right _ ha))
  have hl : low m (p++[m]++t) = p++t := by
    unfold low at *
    rw [List.filter_append,List.filter_append,h1,h2]
    simp
  rw [hl]
  exact erase_max_suffix m p t hh

theorem left_max_location {v r s : ℕ} (A B : Filling v (r+1,s+1))
    (hB : IsSemistandard B) (m : ℕ) (hm : (A (Fin.last r) (Fin.last s)).val = m)
    (hn : (rowWord A ++ rowWord B).Nodup) (hb : ∀ a ∈ rowWord A ++ rowWord B, a ≤ m) :
    let T := insertWord [] (low m (rowWord A ++ rowWord B))
    ∃ k, r+1 ≤ k ∧ shapeRow T k < s+1 ∧ Extra m k T (insertWord [] (rowWord A ++ rowWord B)) := by
  let w := rowWord A ++ rowWord B
  obtain ⟨t,p,hA,ht⟩ := bottom_row_end A
  rw [hm] at hA
  have hsplit : w = t++[m]++(p++rowWord B) := by simp [w,hA,List.append_assoc]
  have hs' : w.reverse = (rowWord B).reverse++p.reverse++[m]++t.reverse := by simp [hsplit,List.append_assoc]
  have hw : w.Nodup := hn
  have hmax : ∀ a ∈ w, a ≤ m := hb
  obtain ⟨i,_,hi⟩ := extra_of_split m t (p++rowWord B) (hsplit ▸ hw) (hsplit ▸ hmax)
  rw [← hsplit] at hi
  obtain ⟨j,hj,hj'⟩ := extra_of_split m ((rowWord B).reverse++p.reverse) t.reverse
    (hs' ▸ List.nodup_reverse.mpr hw) (hs' ▸ fun a ha => hmax a (List.mem_reverse.mp ha))
  rw [← hs',show low m w.reverse = (low m w).reverse by simp [low]] at hj'
  obtain ⟨hei,hej⟩ := extra_reverse_indices hw (hw.filter _) hi hj'
  have hjlt : j < s+1 := by simpa [ht] using Nat.lt_succ_of_le hj
  refine ⟨i,?_,hej ▸ hjlt,hi⟩
  have hBsmall : low m (rowWord B).reverse = (rowWord B).reverse := by
    apply List.filter_eq_self.mpr
    intro a ha
    have ha' := List.mem_reverse.mp ha
    have hl := hb a (List.mem_append_right _ ha')
    have hne := (List.nodup_append.mp hn).2.2 m (by simp [hA]) a ha'
    exact decide_eq_true (lt_of_le_of_ne hl (Ne.symm hne))
  have H (v' : List ℕ) : insertWord [] ((rowWord B).reverse++v') =
      insertWord (insertWord [] (rowWord B).reverse) v' := List.foldl_append
  change i = shapeRow (insertWord [] (low m w).reverse) j at hei
  have hrw : (low m w).reverse = (rowWord B).reverse ++ low m (rowWord A).reverse := by
    calc
      _ = low m (rowWord B).reverse ++ low m (rowWord A).reverse := by simp [low,w,List.filter_append]
      _ = _ := by rw [hBsmall]
  rw [hei,hrw,H]
  apply le_trans _ (shape_grows _ (insertion_tableau _) _ j)
  have hnB := (List.nodup_append.mp hn).2.1
  rw [reversal_insertion _ hnB,transpose_width,rowWord_inserts _ hB (by omega)]
  simp [List.filter_map,Function.comp_def,hjlt]

def belowCells (r : ℕ) (w : List ℕ) := (((insertWord [] w).map List.length).drop r).sum

theorem belowCells_charge (r : ℕ) (u v : List ℕ) : belowCells r (u++v) = localCharge r u v := by
  simp only [belowCells,localCharge,insertWord,List.map_drop]

private theorem extra_sum {m k : ℕ} {T U : List (List ℕ)} (h : Extra m k T U) :
    (U.map List.length).sum = (T.map List.length).sum + 1 := by
  induction h with
  | bottom => rfl
  | top => simp; omega
  | lower _ ih => simp only [List.map_cons,List.sum_cons]; omega

theorem extra_drop_sum {m k : ℕ} {T U : List (List ℕ)} (h : Extra m k T U) {r : ℕ} (hr : r ≤ k) :
    ((U.map List.length).drop r).sum = ((T.map List.length).drop r).sum + 1 := by
  induction r generalizing T U k with
  | zero => exact extra_sum h
  | succ r ih =>
    cases h with
    | bottom => omega
    | top => omega
    | lower hh => exact ih hh (by omega)

def rotateComplement {n : ℕ} {S : Rectangle} (T : Filling n S) : Filling n S :=
  fun i j => (T i.rev j.rev).rev

theorem rotated_ss {n : ℕ} {S : Rectangle} (T : Filling n S) (ht : IsSemistandard T) :
    IsSemistandard (rotateComplement T) :=
  ⟨fun _ _ _ h => Fin.rev_le_rev.mpr (ht.1 _ _ _ (Fin.rev_le_rev.mpr h)),
    fun _ _ _ h => Fin.rev_lt_rev.mpr (ht.2 _ _ _ (Fin.rev_lt_rev.mpr h))⟩

theorem rotated_word {n : ℕ} {S : Rectangle} (T : Filling n S) :
    rowWord (rotateComplement T) = revcomp n (rowWord T) := by
  simp only [revcomp,rowWord,List.map_flatMap,List.reverse_flatMap,List.map_map,
    Function.comp_def,← List.map_reverse,List.finRange_reverse,List.flatMap_map,rotateComplement,
    Fin.rev_rev,Fin.val_rev]

theorem rowWord_bound {n : ℕ} {S : Rectangle} (T : Filling n S) : ∀ a ∈ rowWord T, a < n := by
  intro a ha
  obtain ⟨r,_,hc⟩ := List.mem_flatMap.mp ha
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hc
  exact (T r c).isLt

private theorem revcomp_nodup (n : ℕ) (w : List ℕ) (hw : w.Nodup) (hb : ∀ a ∈ w, a < n) :
    (revcomp n w).Nodup := by
  apply List.nodup_reverse.mpr
  apply hw.map_on
  intro a ha b hb' he
  have := hb a ha
  have := hb b hb'
  change n-(a+1) = n-(b+1) at he
  omega

theorem erase_min_reflect (n : ℕ) (w : List ℕ) (hb : ∀ a ∈ w, a < n+1) :
    low n (revcomp (n+1) w) = revcomp (n+1) (w.filter (fun a => decide (0 < a))) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have h := hb a (by simp)
    have h' := ih (fun b hm => hb b (List.mem_cons_of_mem _ hm))
    unfold low revcomp at h' ⊢
    simp at h'
    by_cases ha : 0 < a
    · simp [ha,List.filter_append,show n-a < n by omega,h']
    · simp [ha,List.filter_append,h']

private theorem min_transport {n r s : ℕ} (A B : Filling (n+1) (r+1,s+1))
    (hn : (rowWord A ++ rowWord B).Nodup) :
    let w := rowWord A ++ rowWord B
    let u := rowWord (rotateComplement B) ++ rowWord (rotateComplement A)
    u.Nodup ∧ (∀ a ∈ u, a ≤ n) ∧ belowCells (r+1) u = belowCells (r+1) w ∧
      belowCells (r+1) (low n u) = belowCells (r+1) (w.filter (fun a => decide (0 < a))) := by
  let w := rowWord A ++ rowWord B
  have hb : ∀ a ∈ w, a < n+1 := by
    intro a ha
    exact (List.mem_append.mp ha).elim (rowWord_bound A a) (rowWord_bound B a)
  have he : rowWord (rotateComplement B) ++ rowWord (rotateComplement A) = revcomp (n+1) w := by
    simp [w,rotated_word,revcomp]
  change (rowWord (rotateComplement B) ++ rowWord (rotateComplement A)).Nodup ∧ _
  refine ⟨he ▸ revcomp_nodup _ w hn hb,?_,?_,?_⟩
  · intro a ha
    exact Nat.le_of_lt_succ ((List.mem_append.mp ha).elim (rowWord_bound (rotateComplement B) a)
      (rowWord_bound (rotateComplement A) a))
  · simp only [he,belowCells,revcomp_shape _ w hn hb,w]
  · rw [he,erase_min_reflect _ _ hb]
    have hn' : (w.filter (fun a => decide (0 < a))).Nodup := hn.filter _
    exact congrArg (fun l : List ℕ => (l.drop (r+1)).sum)
      (revcomp_shape (n+1) _ hn' (fun a ha => hb a (List.mem_of_mem_filter ha)))

theorem right_min_change {n r s : ℕ} (A B : Filling (n+1) (r+1,s+1))
    (hA : IsSemistandard A) (hn : (rowWord A ++ rowWord B).Nodup) (h0 : (B 0 0).val = 0) :
    let w := rowWord A ++ rowWord B
    belowCells (r+1) w = belowCells (r+1) (w.filter (fun a => decide (0 < a))) + 1 := by
  obtain ⟨hn',hb,he,hf⟩ := min_transport A B hn
  obtain ⟨i,hi,_,h⟩ := left_max_location (rotateComplement B) (rotateComplement A) (rotated_ss A hA) n
    (by simp [rotateComplement,h0]) hn' hb
  exact he.symm.trans ((extra_drop_sum h hi).trans (congrArg (· + 1) hf))

theorem left_min_change {n r s : ℕ} (A B : Filling (n+1) (r+1,s+1))
    (hA : IsSemistandard A) (hn : (rowWord A ++ rowWord B).Nodup) (h0 : (A 0 0).val = 0) :
    let w := rowWord A ++ rowWord B
    belowCells (r+1) w = belowCells (r+1) (w.filter (fun a => decide (0 < a))) := by
  obtain ⟨hn',hb,he,hf⟩ := min_transport A B hn
  let A' := rotateComplement A
  let B' := rotateComplement B
  have hp : (rowWord B' ++ columnWord A').Perm (rowWord B' ++ rowWord A') := by
    apply List.Perm.append_left
    have H := columnWord_insertion A' (rotated_ss A hA) (by omega)
    exact (reading_insertion_perm _).symm.trans (H ▸ reading_insertion_perm _)
  obtain ⟨i,hi,h⟩ := right_max_corner A' (rotated_ss A hA) (rowWord B') n
    (by simp [A',rotateComplement,h0]) (hp.nodup_iff.mpr hn') (fun a ha => hb a (hp.mem_iff.mp ha))
  apply he.symm.trans (Eq.trans _ hf)
  simpa only [belowCells,List.map_drop] using
    congrArg (fun T : List (List ℕ) => (T.map List.length).sum) (h.drop_eq hi)

end KRRect

namespace KRRect

open OMA.S_arxiv_2510_24490

noncomputable abbrev fillWord {v : ℕ} (L : List Rectangle) (w : Fin (area L) → Fin v) := (asWord L).symm w

private theorem rank_lt {n v : ℕ} {p : Equiv.Perm (Fin n)} {f : Fin n → Fin v}
    (h : Compatible p f) {i j : Fin n} :
    p i < p j ↔ f (p i) < f (p j) ∨ f (p i) = f (p j) ∧ i < j := by
  constructor
  · intro hij
    rcases (h.1 hij.le).lt_or_eq with hl | he
    · exact Or.inl hl
    · exact Or.inr ⟨he,by simpa using h.2 _ _ hij he⟩
  · rintro (hl | ⟨he,hij⟩)
    · exact lt_of_not_ge fun hg => hl.not_ge (h.1 hg)
    · by_contra! hji
      rcases hji.eq_or_lt with he' | hl
      · exact hij.ne (p.injective he').symm
      · exact hij.not_gt (by simpa using h.2 _ _ hl he.symm)

theorem ranked_semistandard {L : List Rectangle} {v : ℕ}
    {p : Equiv.Perm (Fin (area L))} {f : Fin (area L) → Fin v} (h : Compatible p f) :
    (∀ j, IsSemistandard (fillWord L (f ∘ p) j)) ↔
      ∀ j, IsSemistandard (fillWord L p j) := by
  constructor
  · intro ht j
    obtain ⟨hr,hc⟩ := ht j
    constructor
    · intro r c d hcd
      rcases hcd.eq_or_lt with rfl | hl
      · rfl
      · apply le_of_lt
        apply (rank_lt h).2
        rcases (hr r c d hl.le).lt_or_eq with hf | he
        · exact Or.inl hf
        · exact Or.inr ⟨he,row_position j r hl⟩
    · intro r s c hrs
      exact (rank_lt h).2 (Or.inl (hc r s c hrs))
  · intro ht j
    obtain ⟨hr,hc⟩ := ht j
    refine ⟨fun r c d hcd => h.1 (hr r c d hcd),?_⟩
    intro r s c hrs
    exact ((rank_lt h).1 (hc r s c hrs)).resolve_right
      (fun he => (column_position j hrs c).not_gt he.2)

private def mapWords (f : ℕ → ℕ) (u : Words) := u.map fun t => (t.1,t.2.map f)

private theorem charge_map {f : ℕ → ℕ} (hf : Monotone f) (u : Words) (i : ℕ)
    (h : Stable f (u.flatMap Prod.snd)) :
    semichargeFrom i (mapWords f u) = semichargeFrom i u := by
  induction u generalizing i with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t =>
      have h' (z : ℕ) := h z
      simp only [List.flatMap_cons, fiber, List.filter_append, List.pairwise_append] at h'
      have ht : Stable f ((b::t).flatMap Prod.snd) := fun z => by
        simpa [List.flatMap_cons,fiber,List.pairwise_append] using (h' z).2.1
      have hab : Stable f (a.2 ++ b.2) := by
        intro z
        simp only [fiber,List.filter_append,List.pairwise_append]
        exact ⟨(h' z).1,(h' z).2.1.1,fun i hi j hj => (h' z).2.2 i hi j (by simp [hj])⟩
      change (if a.1 = b.1 then i * localCharge a.1.1 (a.2.map f) (b.2.map f) else 0) +
        semichargeFrom (i+1) (mapWords f (b::t)) = _
      rw [ih _ ht,localCharge_destandardize hf _ _ _ hab,semichargeFrom]

theorem ranked_charge {L : List Rectangle} {v : ℕ}
    {p : Equiv.Perm (Fin (area L))} {f : Fin (area L) → Fin v} (h : Compatible p f) :
    semichargeFrom 1 (tensorWords (fillWord L (f ∘ p))) =
      semichargeFrom 1 (tensorWords (fillWord L p)) := by
  have hm : tensorWords (fillWord L (f ∘ p)) = mapWords (extendRanks f) (tensorWords (fillWord L p)) := by
    simp [tensorWords,mapWords,rowWord,List.map_flatMap,Function.comp_def,fillWord,asWord,extendRanks]
  rw [hm]
  apply charge_map (extend_mono h.1)
  simpa only [total_word,fillWord,Equiv.apply_symm_apply] using stable_rank_word h

theorem ranked_weight {L : List Rectangle} {v : ℕ} (x : Fin v → ℂ)
    (p : Equiv.Perm (Fin (area L))) (f : Fin (area L) → Fin v)
    (h : ∀ j, IsSemistandard (fillWord L (f ∘ p) j)) :
    (∏ j, weight x (fillWord L (f ∘ p) j)) = ∏ i, x (f i) := by
  classical
  simp only [weight,if_pos (h _)]
  let F (a : Cell L) := x (f (p ((cellAt L).symm a)))
  calc
    _ = ∏ a : Cell L, F a := by
      rw [Fintype.prod_sigma]
      apply Finset.prod_congr rfl
      intro j _
      rw [Fintype.prod_prod_type]
      rfl
    _ = ∏ i, x (f (p i)) := by simpa [F] using ((cellAt L).prod_comp F).symm
    _ = _ := Equiv.prod_comp p (fun i => x (f i))

end KRRect

namespace KRRect

open OMA.S_arxiv_2510_24490
open scoped Classical

private theorem component_perms {v : ℕ} (L : List Rectangle) (d a : ℕ) (x : Fin v → ℂ) :
    componentCharacter L d a x = ∑ p : Equiv.Perm (Fin (area L)),
      (if (∀ j, IsSemistandard (fillWord L p j)) ∧
        semichargeFrom 1 (tensorWords (fillWord L p)) % d = a then
        fundamental (area L) (List.ofFn fun i => (p i).val) x else 0) := by
  classical
  unfold componentCharacter
  symm
  apply Fintype.sum_of_injective (fun p : Equiv.Perm (Fin (area L)) => fillWord L p)
    ((asWord L).symm.injective.comp DFunLike.coe_injective)
  · intro T h
    apply if_neg
    rintro ⟨_,hn,_⟩
    rw [total_word,List.nodup_ofFn] at hn
    have hi : Function.Injective (asWord L T) := fun i j he => hn (congrArg Fin.val he)
    let p := Equiv.ofBijective _ ⟨hi,Finite.injective_iff_surjective.mp hi⟩
    exact h ⟨p,(asWord L).symm_apply_apply T⟩
  · intro p
    have hp : (List.ofFn fun i => (p i).val).Nodup := List.nodup_ofFn_ofInjective (Fin.val_injective.comp p.injective)
    simp only [total_word,fillWord,Equiv.apply_symm_apply,hp,true_and]

theorem character_identity : CharacterIdentity := by
  classical
  intro L d a v x
  let G (T : TensorFilling v L) := if semichargeFrom 1 (tensorWords T) % d = a then
    ∏ j, weight x (T j) else 0
  change componentCharacter L d a x = ∑ T, G T
  rw [component_perms]
  refine Eq.trans ?_ ((asWord L).symm.sum_comp G)
  refine Eq.trans ?_ (sum_ranked (fun w => G ((asWord L).symm w))).symm
  apply Finset.sum_congr rfl
  intro p _
  have distribute (P : Prop) [Decidable P] (F : (Fin (area L) → Fin v) → ℂ) :
      (if P then ∑ f, F f else 0) = ∑ f, if P then F f else 0 := by
    by_cases h : P <;> simp [h]
  simp only [fundamental,rank_allowed]
  refine (distribute _ _).trans ?_
  apply Finset.sum_congr rfl
  intro f _
  by_cases hf : Compatible p f
  · have he := ranked_charge (L := L) hf
    have hs := ranked_semistandard (L := L) hf
    by_cases h : ∀ j, IsSemistandard (fillWord L p j)
    · have h' := hs.mpr h
      simp only [if_pos hf,h,G]
      change _ = if semichargeFrom 1 (tensorWords (fillWord L (f ∘ p))) % d = a then _ else _
      rw [he,ranked_weight x p f h']
      simp
    · have hb := mt hs.mp h
      obtain ⟨j,hj⟩ := Classical.not_forall.mp hb
      have hw : (∏ i, weight x (fillWord L (f ∘ p) i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [weight,hj])
      change (if _ then _ else _) = (if Compatible p f then G (fillWord L (f ∘ p)) else _)
      simp [h,G,hf,hw]
  · simp [hf]

theorem gcd_one_case {k v a : ℕ} (R : Fin k → Rectangle) (m : Fin k → ℕ)
    (hg : multiplicityGcd m = 1) (ha : a < multiplicityGcd m) (x : Fin v → ℂ) :
    componentCharacter (groupedShapes R m) (multiplicityGcd m) a x =
      cyclicPlethysm R m (multiplicityGcd m) a x := by
  apply outer_at character_identity R m ha x
  intro i c hc hd
  rw [hg,Nat.dvd_one] at hd
  omega

theorem reduce_to_block (hblock : PrimitiveRectangleIdentity) : type_of% @OMA.S_arxiv_2510_24490.main :=
  outer_reduction character_identity (block_of_primitive hblock)

end KRRect

namespace KRRect

open OMA.S_arxiv_2510_24490
open scoped Classical

theorem fixed_filling (r s : ℕ) (T : Filling r (r,s)) :
    IsSemistandard T ↔ T = fun a _ => a := by
  constructor
  · intro ht
    funext a b
    have hh : StrictMono (fun i => T i b) := fun _ _ h => ht.2 _ _ _ h
    exact congrFun hh.eq_id a
  · rintro rfl
    exact ⟨fun _ _ _ _ => le_rfl,fun _ _ _ h => h⟩

private theorem height_zero_charge {n : ℕ} (u v : List ℕ) (hu : ∀ a ∈ u, a < n)
    (hv : ∀ a ∈ v, a < n) : localCharge n u v = 0 := by
  have hh := insertion_height n (u++v) (fun a ha => (List.mem_append.mp ha).elim (hu a) (hv a))
  unfold localCharge
  change (((insertWord [] (u++v)).drop n).map List.length).sum = 0
  rw [List.drop_of_length_le hh]
  rfl

private theorem alphabet_charge (n s : ℕ) (T : Filling n (n,s)) (c i : ℕ) :
    semichargeFrom i (List.replicate c ((n,s),rowWord T)) = 0 := by
  have hb : ∀ a ∈ rowWord T, a < n := by
    intro a ha
    obtain ⟨r,_,hc⟩ := List.mem_flatMap.mp ha
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hc
    exact (T r d).isLt
  have hz := height_zero_charge _ _ hb hb
  induction c generalizing i with
  | zero => rfl
  | succ c ih =>
    cases c with
    | zero => rfl
    | succ c =>
      have hh := ih (i+1)
      simp only [List.replicate_succ] at hh ⊢
      simpa only [semichargeFrom,if_true,hz,Nat.mul_zero,Nat.zero_add] using hh

/-- With exactly one alphabet letter per row, the primitive block formula holds
at every complex number and every multiplicity. -/
theorem height_alphabet (r s c : ℕ) (q : ℂ) (x : Fin r → ℂ) :
    (∑ T : Fin c → Filling r (r,s), if ∀ j, IsSemistandard (T j) then
      q ^ singleBlockEnergy T * ∏ j, ∏ a, ∏ b, x (T j a b) else 0) =
      rectangularSchur (r,s) (fun b => x b ^ c) := by
  let F : Filling r (r,s) := fun a _ => a
  have hh (T : Fin c → Filling r (r,s)) : (∀ j, IsSemistandard (T j)) ↔ T = fun _ => F := by
    simp only [fixed_filling,funext_iff,F]
  have hz : singleBlockEnergy (fun _ : Fin c => F) = 0 := by
    simpa [singleBlockEnergy,List.map_const'] using alphabet_charge r s F c 1
  simp only [hh,Finset.sum_ite_eq',Finset.mem_univ,if_true,hz,pow_zero,one_mul]
  simp only [rectangularSchur,fixed_filling,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp [F,Finset.prod_pow,← pow_mul,Nat.mul_comm]

/-- It now suffices to prove the block identity with strictly more letters than rows. -/
def LargerAlphabetIdentity : Prop :=
  ∀ (r s c : ℕ), 0 < r → 0 < s → 2 ≤ c → ∀ q : ℂ,
    q ^ c = 1 → (∀ j : ℕ, 0 < j → j < c → q ^ j ≠ 1) →
    ∀ (v : ℕ), r < v → ∀ x : Fin v → ℂ,
      (∑ T : Fin c → Filling v (r,s), if ∀ j, IsSemistandard (T j) then
        q ^ singleBlockEnergy T * ∏ j, ∏ a, ∏ b, x (T j a b) else 0) =
      rectangularSchur (r,s) (fun b => x b ^ c)

theorem primitive_of_larger (h : LargerAlphabetIdentity) : PrimitiveRectangleIdentity := by
  intro r s c hr hs hc q hq hprim v hv x
  rcases hv.eq_or_lt with rfl | hl
  · exact height_alphabet _ _ _ _ _
  · exact h r s c hr hs hc q hq hprim v hl x

end KRRect

namespace KRRect

open OMA.S_arxiv_2510_24490

def largeWord (n : ℕ) (u : List ℕ) := u.filter (fun a => decide (n ≤ a))

theorem split_row (n : ℕ) (u : List ℕ) (hs : u.Pairwise (· ≤ ·)) :
    low n u ++ largeWord n u = u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨hb,ht⟩ := List.pairwise_cons.mp hs
    by_cases h : a < n
    · simpa [low,largeWord,h,Nat.not_le_of_lt h] using ih ht
    · have he : low n u = [] := List.filter_eq_nil_iff.mpr (by
        intro b hm
        simp only [decide_eq_true_eq]
        exact Nat.not_lt_of_ge ((Nat.le_of_not_gt h).trans (hb b hm)))
      simpa [low,largeWord,h,Nat.le_of_not_gt h,show u.filter (fun a => decide (a < n)) = [] from he]
        using ih ht

def graft (n : ℕ) : List (List ℕ) → List (List ℕ) → List (List ℕ)
  | [], _ => []
  | r::rs, [] => r::rs
  | r::rs, u::us => (u ++ largeWord n r)::graft n rs us

private theorem above_append_short (p q u v : List ℕ) (h : Above p q)
    (hu : Above (p++u) (q++v)) (a b : List ℕ) (ha : a.length = p.length)
    (hb : b.length = q.length) (hab : Above a b) (hcross : ∀ x ∈ a, ∀ y ∈ v, x < y) :
    Above (a++u) (b++v) := by
  induction hab generalizing p q with
  | nil a =>
    have hq : q = [] := List.length_eq_zero_iff.mp hb.symm
    subst q
    simp only [List.nil_append] at hu ⊢
    induction a generalizing p v with
    | nil =>
      have hp : p = [] := List.length_eq_zero_iff.mp ha.symm
      simpa [hp] using hu
    | cons x a ih =>
      cases p with
      | nil => simp at ha
      | cons z p =>
        cases v with
        | nil => exact .nil _
        | cons y v =>
          cases hu with
          | cons _ hh =>
            exact .cons (hcross x (by simp) y (by simp))
              (ih v p (by simpa using ha) (fun b h₁ c h₂ => hcross b (by simp [h₁]) c (by simp [h₂])) (.nil _) hh)
  | @cons x y a b hxy hab ih =>
    cases p with
    | nil => simp at ha
    | cons z p =>
      cases q with
      | nil => simp at hb
      | cons t q =>
        cases hu with
        | cons _ hu =>
          cases h with
          | cons _ h =>
            exact .cons hxy (ih _ _ h hu (by simpa using ha) (by simpa using hb)
              (fun z hz => hcross z (by simp [hz])))

private theorem above_low (n : ℕ) {u v : List ℕ} (h : Above u v)
    (hu : u.Pairwise (· ≤ ·)) (hv : v.Pairwise (· ≤ ·)) : Above (low n u) (low n v) := by
  induction h with
  | nil => exact .nil _
  | @cons x y u v hxy _ ih =>
    by_cases hy : y < n
    · simpa [low,hy,hxy.trans hy] using Above.cons hxy
        (ih (List.pairwise_cons.mp hu).2 (List.pairwise_cons.mp hv).2)
    · have he : low n (y::v) = [] := List.filter_eq_nil_iff.mpr (by
        intro b hb
        have hle : y ≤ b := by
          rcases List.mem_cons.mp hb with rfl | hb
          · rfl
          · exact (List.pairwise_cons.mp hv).1 _ hb
        simp only [decide_eq_true_eq]
        omega)
      rw [he]
      exact .nil _

private theorem low_graft_row (n : ℕ) (r u : List ℕ) (hu : ∀ a ∈ u, a < n) :
    low n (u ++ largeWord n r) = u := by
  have he : low n u = u := List.filter_eq_self.mpr fun a ha => decide_eq_true (hu a ha)
  rw [show low n (u ++ largeWord n r) = low n u ++ low n (largeWord n r) from List.filter_append ..,he]
  have hh : low n (largeWord n r) = [] := List.filter_eq_nil_iff.mpr (by
    intro b hb
    have := (List.mem_filter.mp hb).2
    simp_all [largeWord])
  exact (congrArg (u ++ ·) hh).trans (List.append_nil _)

theorem graft_spec (n : ℕ) (T U : List (List ℕ)) (ht : Tableau T)
    (hu : Tableau U) (hl : U.map List.length = (restrictRows n T).map List.length)
    (hb : ∀ u ∈ U, ∀ a ∈ u, a < n) :
    Tableau (graft n T U) ∧ (graft n T U).map List.length = T.map List.length ∧
      restrictRows n (graft n T U) = U := by
  induction T generalizing U with
  | nil =>
    have he : U = [] := by simpa [restrictRows] using hl
    simp [he,graft,Tableau,restrictRows]
  | cons r rs ih =>
    cases U with
    | nil =>
      exact ⟨ht,rfl,by simpa only [graft,List.map_nil,List.map_eq_nil_iff] using hl.symm⟩
    | cons u us =>
      have hr : low n r ≠ [] := by intro he; simp [restrictRows,he] at hl
      simp only [restrictRows,if_neg hr,List.map_cons,List.cons.injEq] at hl
      have hub := hb u (by simp)
      obtain ⟨htail,hlen,hrest⟩ := ih us ht.2.2.2 hu.2.2.2 hl.2
        (fun v hv => hb v (List.mem_cons_of_mem _ hv))
      have hc := split_row n r ht.2.1
      have hlen' := congrArg List.length hc
      have hsort : (u ++ largeWord n r).Pairwise (· ≤ ·) := List.pairwise_append.mpr
        ⟨hu.2.1,ht.2.1.filter _,fun a ha b h => (hub a ha).le.trans
          (of_decide_eq_true (List.mem_filter.mp h).2)⟩
      refine ⟨⟨fun h => hu.1 (List.append_eq_nil_iff.mp h).1,hsort,?_,htail⟩,?_,?_⟩
      · intro t hmem
        cases rs with
        | nil => simp [graft] at hmem
        | cons s rs =>
          have ha := ht.2.2.1 s (by simp)
          have hs := ht.2.2.2.2.1
          have hd := split_row n s hs
          cases us with
          | nil =>
            simp only [graft,List.head?_cons,Option.mem_some_iff] at hmem
            subst t
            have he : low n s = [] := by
              by_contra hn
              simp [restrictRows,hn] at hl
            apply hd ▸ above_append_short (low n r) (low n s) (largeWord n r) (largeWord n s)
              (above_low n ha ht.2.1 hs) (by rwa [hc,hd]) u (low n s) hl.1 rfl
              (he ▸ Above.nil _) (fun x hx y hy => (hub x hx).trans_le
              (of_decide_eq_true (List.mem_filter.mp hy).2))
          | cons v vs =>
            simp only [graft,List.head?_cons,Option.mem_some_iff] at hmem
            subst t
            have he : low n s ≠ [] := by intro he; simp [restrictRows,he] at hl
            have hh := hl.2
            simp only [restrictRows,if_neg he,List.map_cons,List.cons.injEq] at hh
            exact above_append_short _ _ _ _ (above_low n ha ht.2.1 hs) (by rwa [hc,hd])
              _ _ hl.1 hh.1 (hu.2.2.1 v (by simp)) (fun x hx y hy => (hub x hx).trans_le
              (of_decide_eq_true (List.mem_filter.mp hy).2))
      · simp only [graft,List.map_cons,List.length_append,hlen,hl.1]
        simpa using hlen'
      · simp only [graft,restrictRows,low_graft_row _ _ _ hub,if_neg hu.1,hrest]

private theorem graft_bound (n : ℕ) (T U : List (List ℕ))
    (ht : ∀ u ∈ T, ∀ a ∈ u, a ≤ n) (hu : ∀ u ∈ U, ∀ a ∈ u, a < n) :
    ∀ u ∈ graft n T U, ∀ a ∈ u, a ≤ n := by
  induction T generalizing U with
  | nil => simp [graft]
  | cons r rs ih =>
    cases U with
    | nil => exact ht
    | cons u us =>
      simp only [graft,List.mem_cons,forall_eq_or_imp]
      exact ⟨fun a ha => (List.mem_append.mp ha).elim (fun h => (hu u (by simp) a h).le)
        (fun h => ht r (by simp) a (List.mem_of_mem_filter h)),
        ih _ (fun t h => ht t (List.mem_cons_of_mem _ h)) (fun t h => hu t (List.mem_cons_of_mem _ h))⟩

theorem realize_rectangle {n r s : ℕ} (T : List (List ℕ)) (ht : Tableau T)
    (hlen : T.map List.length = List.replicate r s) (hs : 0 < s)
    (hb : ∀ u ∈ T, ∀ a ∈ u, a < n) :
    ∃ B : Filling n (r,s), IsSemistandard B ∧ insertWord [] (rowWord B) = T := by
  have hr : T.length = r := by simpa using congrArg List.length hlen
  have hw (u) (hu : u ∈ T) : u.length = s :=
    (List.mem_replicate.mp (hlen ▸ List.mem_map_of_mem (f := List.length) hu)).2
  let row (i : Fin r) := T[i.val]'(hr ▸ i.isLt)
  have he (i : Fin r) : row i ∈ T := List.getElem_mem ..
  have hj (i : Fin r) (j : Fin s) : j.val < (row i).length := by rw [hw _ (he i)]; exact j.isLt
  let B : Filling n (r,s) := fun i j => ⟨(row i)[j.val]'(hj i j),hb _ (he i) _ (List.getElem_mem ..)⟩
  obtain ⟨hrow,hcol⟩ := rect_tableau T ht hw
  have hB : IsSemistandard B := by
    constructor
    · intro i j k hjk
      rcases hjk.eq_or_lt with rfl | hh
      · rfl
      · exact List.pairwise_iff_getElem.mp (hrow _ (he i)).1 j.val k.val (hj i j) (hj i k) hh
    · intro i k j hik
      have hh := List.pairwise_iff_getElem.mp hcol i.val k.val (hr ▸ i.isLt) (hr ▸ k.isLt) hik
      exact hh.get (hj i j) (hj k j)
  refine ⟨B,hB,?_⟩
  rw [rowWord_inserts _ hB hs]
  apply List.ext_getElem (by simp [hr])
  intro i hi hi'
  simp only [List.getElem_map,List.getElem_finRange]
  apply List.ext_getElem (by simp [hw _ (List.getElem_mem hi')])
  intro j hj' hj''
  simp only [List.getElem_map,List.getElem_finRange]
  rfl

/-- Evacuate the letters below the maximum inside the rectangle. The maximum
cells are restored in their original positions. -/
theorem partial_evacuation_exists {n r s : ℕ} (A : Filling (n+1) (r,s))
    (hA : IsSemistandard A) (hs : 0 < s) (hn : (rowWord A).Nodup) :
    ∃ B : Filling (n+1) (r,s), IsSemistandard B ∧
      insertWord [] (low n (rowWord B)) = evacuate n (insertWord [] (low n (rowWord A))) := by
  let T := insertWord [] (rowWord A)
  let C := insertWord [] (low n (rowWord A))
  have hc : restrictRows n T = C := restrict_insertion .. 
  have hp := reading_insertion_perm (low n (rowWord A))
  have hb (a) (ha : a ∈ reading C) : a < n := of_decide_eq_true (List.mem_filter.mp (hp.mem_iff.mp ha)).2
  have hC := insertion_tableau (low n (rowWord A))
  obtain ⟨U,⟨hu,hlen,hb',_,hback⟩,_⟩ := rotated_rectification C hC (hp.nodup_iff.mpr (hn.filter _)) hb
  have hU : U = evacuate n C := by rw [← hback,evacuate_twice n U hu hb']
  have hbU (u) (hu' : u ∈ U) (a) (ha : a ∈ u) : a < n := hb' _ ((reading_mem ..).2 ⟨u,hu',ha⟩)
  obtain ⟨hG,hsG,hrG⟩ := graft_spec n T U (insertion_tableau _) hu (hc ▸ hlen) hbU
  have shape : T.map List.length = List.replicate r s := by
    simp [T,rowWord_inserts _ hA hs,List.map_map,Function.comp_def]
  have hbT (u) (hu' : u ∈ T) (a) (ha : a ∈ u) : a ≤ n := Nat.le_of_lt_succ (rowWord_bound A _
    ((reading_insertion_perm _).mem_iff.mp ((reading_mem ..).2 ⟨u,hu',ha⟩)))
  obtain ⟨B,hB,hins⟩ := realize_rectangle (graft n T U) hG (hsG.trans shape) hs
    (fun u hu' a ha => Nat.lt_succ_of_le (graft_bound n T U hbT hbU u hu' a ha))
  exact ⟨B,hB,by rw [← restrict_insertion,hins,hrG,hU]⟩

def positiveWord (w : List ℕ) := w.filter (fun a => decide (0 < a))

private theorem positive_revcomp (n : ℕ) (w : List ℕ) (hb : ∀ a ∈ w, a ≤ n) :
    positiveWord (revcomp (n+1) w) = (revcomp n (low n w)).map Nat.succ := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have h := ih (fun b hh => hb b (List.mem_cons_of_mem _ hh))
    unfold positiveWord revcomp low at h ⊢
    have ha := hb a (by simp)
    simp at h
    by_cases hn : a < n
    · simp [hn,List.filter_append,h,show n-a = (n-(a+1))+1 by omega]
    · have he : a = n := by omega
      subst a
      simp [List.filter_append,h]

theorem insertion_succ (w : List ℕ) : insertWord [] (w.map Nat.succ) =
    (insertWord [] w).map (List.map Nat.succ) := by
  apply insertion_destandardize (f := Nat.succ) (fun _ _ h => Nat.succ_le_succ h)
  intro z
  apply List.pairwise_filter.mpr
  apply List.pairwise_of_forall
  intro a b ha hb
  simp only [beq_iff_eq] at ha hb
  omega

/-- On erasing the new zero, the surviving factor word inserts like the old
factor with its maximum erased and the other letters incremented. -/
def PromotionStep {n : ℕ} {S : Rectangle} (A B : Filling (n+1) S) :=
  KnuthEq (positiveWord (rowWord B)) ((low n (rowWord A)).map Nat.succ)

theorem factor_promotion_exists {n r s : ℕ} (A : Filling (n+1) (r,s))
    (hA : IsSemistandard A) (hs : 0 < s) (hn : (rowWord A).Nodup) :
    ∃ B : Filling (n+1) (r,s), IsSemistandard B ∧ PromotionStep A B := by
  obtain ⟨D,hD,he⟩ := partial_evacuation_exists A hA hs hn
  refine ⟨rotateComplement D,rotated_ss D hD,?_⟩
  let C := insertWord [] (low n (rowWord A))
  have hb (w : List ℕ) (a) (ha : a ∈ low n w) : a < n := of_decide_eq_true (List.mem_filter.mp ha).2
  have hc : ∀ a ∈ reading C, a < n := fun a ha =>
    hb _ a ((reading_insertion_perm _).mem_iff.mp ha)
  have hh := ((word_reading (low n (rowWord D))).revcomp n (hb _)).inserts
  change _ = evacuate n (insertWord [] (low n (rowWord D))) at hh
  rw [he,evacuate_twice _ _ (insertion_tableau _) hc] at hh
  unfold PromotionStep
  apply (knuth_iff_insertion _ _).mpr
  rw [rotated_word,positive_revcomp _ _ (fun a ha => Nat.le_of_lt_succ (rowWord_bound D a ha)),
    insertion_succ,insertion_succ,hh]

def wrapRank (n a : ℕ) := if a < n then a+1 else 0

private theorem positive_wrap (n : ℕ) (w : List ℕ) :
    positiveWord (w.map (wrapRank n)) = (low n w).map Nat.succ := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases h : a < n <;> simp [positiveWord,wrapRank,low,h] at ih ⊢ <;> exact ih

private theorem perm_of_positive {u v : List ℕ} (hl : u.length = v.length)
    (hp : (positiveWord u).Perm (positiveWord v)) : u.Perm v := by
  let z (w : List ℕ) := w.filter fun a => !(decide (0 < a))
  have h (w : List ℕ) : (positiveWord w ++ z w).Perm w := List.filter_append_perm _ _
  have hl₁ := (h u).length_eq
  have hl₂ := (h v).length_eq
  simp only [List.length_append] at hl₁ hl₂
  have hl₃ := hp.length_eq
  have hz : (z u).length = (z v).length := by omega
  have he (w : List ℕ) : z w = List.replicate (z w).length 0 := by
    apply List.eq_replicate_iff.mpr
    refine ⟨rfl,?_⟩
    intro a ha
    have hh := (List.mem_filter.mp ha).2
    simpa using hh
  have hz' : z u = z v := (he u).trans (hz ▸ (he v).symm)
  exact (h u).symm.trans ((hp.append (hz' ▸ List.Perm.refl _)).trans (h v))

theorem PromotionStep.content {n : ℕ} {S : Rectangle} {A B : Filling (n+1) S}
    (h : PromotionStep A B) : (rowWord B).Perm ((rowWord A).map (wrapRank n)) := by
  apply perm_of_positive
  · simp [rowWord,List.length_flatMap]
  · rw [positive_wrap]
    exact h.perm

theorem PromotionStep.determines_source {n r s : ℕ} {A B U : Filling (n+1) (r,s)}
    (hA : IsSemistandard A) (hB : IsSemistandard B) (hs : 0 < s)
    (h : PromotionStep A U) (h' : PromotionStep B U) : A = B := by
  have he := h.inserts.symm.trans h'.inserts
  rw [insertion_succ,insertion_succ] at he
  have hl := List.map_injective_iff.mpr (List.map_injective_iff.mpr Nat.succ_injective) he
  have hh := low_insertion_ext n (fun a ha => Nat.le_of_lt_succ (rowWord_bound A a ha))
    (fun a ha => Nat.le_of_lt_succ (rowWord_bound B a ha)) hl (fun k => by
      simp [shape_lookup,rowWord_inserts _ hA hs,rowWord_inserts _ hB hs,List.map_map,Function.comp_def])
  rw [rowWord_inserts _ hA hs,rowWord_inserts _ hB hs] at hh
  funext i j
  apply Fin.ext
  exact List.map_inj_left.mp (List.map_inj_left.mp hh i (List.mem_finRange i)) j (List.mem_finRange j)

end KRRect

namespace KRRect

open OMA.S_arxiv_2510_24490
open scoped Classical

def tupleWord {v c : ℕ} {S : Rectangle} (T : Fin c → Filling v S) :=
  (List.finRange c).flatMap (fun j => rowWord (T j))

abbrev StandardTuple (v c : ℕ) (S : Rectangle) :=
  { T : Fin c → Filling v S // (∀ j, IsSemistandard (T j)) ∧ (tupleWord T).Perm (List.range v) }

theorem tuple_factor_nodup {v c : ℕ} {S : Rectangle} (T : StandardTuple v c S) (j : Fin c) :
    (rowWord (T.val j)).Nodup := by
  have hh := T.prop.2.nodup_iff.mpr List.nodup_range
  exact (List.pairwise_flatMap.mp hh).1 j (List.mem_finRange j)

theorem tuple_pair_nodup {v c : ℕ} {S : Rectangle} (T : StandardTuple v c S)
    {i j : Fin c} (hij : i < j) : (rowWord (T.val i) ++ rowWord (T.val j)).Nodup := by
  have hh := T.prop.2.nodup_iff.mpr List.nodup_range
  have hd := (List.pairwise_flatMap.mp hh).2
  exact List.nodup_append.mpr ⟨tuple_factor_nodup T i,tuple_factor_nodup T j,by
    simpa using List.pairwise_iff_getElem.mp hd i.val j.val (by simp) (by simp) hij⟩

private theorem wrap_range (n : ℕ) : ((List.range (n+1)).map (wrapRank n)).Perm (List.range (n+1)) := by
  conv_lhs => rw [List.range_succ]
  rw [List.map_append,List.map_singleton,show wrapRank n n = 0 by simp [wrapRank]]
  have hh : (List.range n).map (wrapRank n) = (List.range n).map Nat.succ :=
    List.map_inj_left.mpr fun a ha => if_pos (List.mem_range.mp ha)
  rw [hh,List.range_succ_eq_map]
  exact List.perm_append_comm

private theorem promoted_standard {n c : ℕ} {S : Rectangle} (T : StandardTuple (n+1) c S)
    (U : Fin c → Filling (n+1) S) (h : ∀ j, PromotionStep (T.val j) (U j)) :
    (tupleWord U).Perm (List.range (n+1)) := by
  have hh (l : List (Fin c)) : (l.flatMap (fun j => rowWord (U j))).Perm
      ((l.flatMap (fun j => rowWord (T.val j))).map (wrapRank n)) := by
    induction l with
    | nil => exact .nil
    | cons j l ih =>
      simpa only [List.flatMap_cons,List.map_append] using (h j).content.append ih
  exact (hh _).trans ((T.prop.2.map _).trans (wrap_range n))

private noncomputable def promoteOne {n r s c : ℕ} (hs : 0 < s) (T : StandardTuple (n+1) c (r,s)) :
    StandardTuple (n+1) c (r,s) := by
  choose U hU hstep using fun j => factor_promotion_exists (T.val j) (T.prop.1 j) hs (tuple_factor_nodup T j)
  exact ⟨U,hU,promoted_standard T U hstep⟩

private theorem promoteOne_spec {n r s c : ℕ} (hs : 0 < s) (T : StandardTuple (n+1) c (r,s)) (j : Fin c) :
    PromotionStep (T.val j) ((promoteOne hs T).val j) :=
  (Classical.choose_spec (factor_promotion_exists (T.val j) (T.prop.1 j) hs (tuple_factor_nodup T j))).2

/-- Promotion is a permutation of the globally standard tuples. -/
noncomputable def tuplePromotion {n r s c : ℕ} (hs : 0 < s) :
    Equiv.Perm (StandardTuple (n+1) c (r,s)) :=
  Equiv.ofBijective (promoteOne hs) (Finite.injective_iff_bijective.mp (by
    intro T U he
    apply Subtype.ext
    funext j
    apply PromotionStep.determines_source (T.prop.1 j) (U.prop.1 j) hs (promoteOne_spec hs T j)
    rw [he]
    exact promoteOne_spec hs U j))

theorem tuplePromotion_step {n r s c : ℕ} (hs : 0 < s) (T : StandardTuple (n+1) c (r,s)) (j : Fin c) :
    PromotionStep (T.val j) (((tuplePromotion hs) T).val j) := promoteOne_spec hs T j

private theorem extreme_mem {n : ℕ} {S : Rectangle} (T : Filling n S) (a : ℕ) :
    a ∈ rowWord T ↔ ∃ i j, (T i j).val = a := by simp [rowWord]

private theorem se_max {n r s : ℕ} (T : Filling (n+1) (r+1,s+1)) (h : IsSemistandard T)
    (hm : n ∈ rowWord T) : (T (Fin.last r) (Fin.last s)).val = n := by
  obtain ⟨i,j,hij⟩ := (extreme_mem ..).mp hm
  have hrow := h.1 i j (Fin.last s) (Fin.le_last _)
  have hc : StrictMono (fun a => T a (Fin.last s)) := fun _ _ hab => h.2 _ _ _ hab
  have HH := hrow.trans (hc.monotone (Fin.le_last i))
  change (T i j).val ≤ (T (Fin.last r) (Fin.last s)).val at HH
  omega

private theorem nw_min {n r s : ℕ} (T : Filling (n+1) (r+1,s+1)) (h : IsSemistandard T)
    (hm : 0 ∈ rowWord T) : (T 0 0).val = 0 := by
  obtain ⟨i,j,hij⟩ := (extreme_mem ..).mp hm
  have hc : StrictMono (fun a => T a j) := fun _ _ hab => h.2 _ _ _ hab
  have hh : (T 0 0).val ≤ (T i j).val := (h.1 0 0 j (Fin.zero_le _)).trans (hc.monotone (Fin.zero_le i))
  omega

private theorem old_charge {n r s : ℕ} (A B : Filling (n+1) (r+1,s+1))
    (hA : IsSemistandard A) (hB : IsSemistandard B) (hn : (rowWord A ++ rowWord B).Nodup) :
    let w := rowWord A ++ rowWord B
    belowCells (r+1) w = belowCells (r+1) (low n w) + (if n ∈ rowWord A then 1 else 0) := by
  let w := rowWord A ++ rowWord B
  have hb (a) (ha : a ∈ w) : a ≤ n :=
    Nat.le_of_lt_succ ((List.mem_append.mp ha).elim (rowWord_bound A a) (rowWord_bound B a))
  by_cases ha : n ∈ rowWord A
  · obtain ⟨_,hk,_,hh⟩ := left_max_location A B hB n (se_max A hA ha) hn hb
    simpa only [if_pos ha,belowCells] using extra_drop_sum hh hk
  · simp only [if_neg ha,Nat.add_zero]
    by_cases h : n ∈ rowWord B
    · have hp := ((knuth_iff_insertion _ _).mpr (columnWord_insertion _ hB (by omega))).perm.append_left (rowWord A)
      obtain ⟨_,hk,hh⟩ := right_max_corner B hB (rowWord A) n (se_max B hB h)
        (hp.nodup_iff.mpr hn) (fun a h' => hb a (hp.mem_iff.mp h'))
      simpa only [belowCells,List.map_drop] using
        congrArg (fun t : List (List ℕ) => (t.map List.length).sum) (hh.drop_eq hk)
    · have hl : low n w = w := List.filter_eq_self.mpr (fun a h' => decide_eq_true
        (lt_of_le_of_ne (hb a h') (fun he => (List.mem_append.mp (he ▸ h')).elim ha h)))
      exact congrArg (belowCells (r+1)) hl.symm

private theorem new_charge {n r s : ℕ} (A B : Filling (n+1) (r+1,s+1))
    (hA : IsSemistandard A) (hB : IsSemistandard B) (hn : (rowWord A ++ rowWord B).Nodup) :
    let w := rowWord A ++ rowWord B
    belowCells (r+1) w = belowCells (r+1) (positiveWord w) + (if 0 ∈ rowWord B then 1 else 0) := by
  by_cases hb : 0 ∈ rowWord B
  · simpa only [if_pos hb,positiveWord] using right_min_change A B hA hn (nw_min B hB hb)
  · simp only [if_neg hb,Nat.add_zero]
    by_cases ha : 0 ∈ rowWord A
    · exact left_min_change A B hA hn (nw_min A hA ha)
    · have he : positiveWord (rowWord A ++ rowWord B) = rowWord A ++ rowWord B :=
        List.filter_eq_self.mpr (fun a hm => decide_eq_true (Nat.pos_of_ne_zero
        (fun h => (List.mem_append.mp (h ▸ hm)).elim ha hb)))
      rw [he]

private theorem zero_mem_iff {n : ℕ} {S : Rectangle} {A U : Filling (n+1) S} (h : PromotionStep A U) :
    0 ∈ rowWord U ↔ n ∈ rowWord A := by
  rw [h.content.mem_iff,List.mem_map]
  constructor
  · rintro ⟨a,ha,he⟩
    have := rowWord_bound A a ha
    have hh : a = n := by unfold wrapRank at he; split at he <;> omega
    exact hh ▸ ha
  · intro hm
    exact ⟨n,hm,by simp [wrapRank]⟩

theorem promotion_pair_charge {n r s : ℕ} {A B U V : Filling (n+1) (r+1,s+1)}
    (hA : IsSemistandard A) (hB : IsSemistandard B) (hU : IsSemistandard U) (hV : IsSemistandard V)
    (hn : (rowWord A ++ rowWord B).Nodup) (hn' : (rowWord U ++ rowWord V).Nodup)
    (h : PromotionStep A U) (h' : PromotionStep B V) :
    localCharge (r+1) (rowWord U) (rowWord V) + (if n ∈ rowWord A then 1 else 0) =
    localCharge (r+1) (rowWord A) (rowWord B) + (if n ∈ rowWord B then 1 else 0) := by
  have he := (h.context [] (positiveWord (rowWord V))).trans
    (by simpa only [List.nil_append,List.append_nil] using (h'.context ((low n (rowWord A)).map Nat.succ) []))
  have hm := he.inserts
  simp only [List.nil_append,← List.map_append,insertion_succ] at hm
  have hh := congrArg (fun t : List (List ℕ) => ((t.map List.length).drop (r+1)).sum) hm
  have middle : belowCells (r+1) (positiveWord (rowWord U ++ rowWord V)) =
      belowCells (r+1) (low n (rowWord A ++ rowWord B)) := by
    simpa [positiveWord,low,belowCells,List.filter_append,List.map_map,Function.comp_def] using hh
  have H := new_charge U V hU hV hn'
  simp only [zero_mem_iff h',middle] at H
  rw [← belowCells_charge,← belowCells_charge,H,old_charge A B hA hB hn]
  omega

private theorem max_indicator_sum {n c : ℕ} {S : Rectangle} (T : StandardTuple (n+1) c S) :
    (∑ j, if n ∈ rowWord (T.val j) then 1 else 0 : ℕ) = 1 := by
  have hm := T.prop.2.mem_iff.mpr (List.mem_range.mpr (Nat.lt_succ_self n))
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hm
  rw [Finset.sum_eq_single i,if_pos hi]
  · intro j _ hji
    apply if_neg
    intro hj
    rcases lt_or_gt_of_ne hji with h | h
    · exact (List.nodup_append.mp (tuple_pair_nodup T h)).2.2 n hj n hi rfl
    · exact (List.nodup_append.mp (tuple_pair_nodup T h)).2.2 n hi n hj rfl
  · simp

theorem tuplePromotion_energy {n c r s : ℕ} (T : StandardTuple (n+1) (c+1) (r+1,s+1)) :
    Nat.ModEq (c+1) (singleBlockEnergy ((tuplePromotion (Nat.zero_lt_succ s)) T).val + 1)
      (singleBlockEnergy T.val) := by
  let U := (tuplePromotion (Nat.zero_lt_succ s)) T
  have hh := promotion_energy_mod T.val U.val (fun j => if n ∈ rowWord (T.val j) then 1 else 0)
    (fun j => promotion_pair_charge (T.prop.1 _) (T.prop.1 _) (U.prop.1 _) (U.prop.1 _)
      (tuple_pair_nodup T j.castSucc_lt_succ) (tuple_pair_nodup U j.castSucc_lt_succ)
      (tuplePromotion_step _ T _) (tuplePromotion_step _ T _))
  rwa [max_indicator_sum] at hh

end KRRect

namespace KRRect

open OMA.S_arxiv_2510_24490

theorem KnuthEq.append {a b u v : List ℕ} (h : KnuthEq a b) (h' : KnuthEq u v) :
    KnuthEq (a++u) (b++v) := by
  exact (h.context [] u).trans (by simpa only [List.nil_append,List.append_nil] using h'.context b [])

theorem KnuthEq.sorted {u v : List ℕ} (h : KnuthEq u v) :
    u.Pairwise (· ≤ ·) ↔ v.Pairwise (· ≤ ·) := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | step h p t =>
    have hh {a : List ℕ} (ha : ¬ a.Pairwise (· ≤ ·)) : ¬ (p++a++t).Pairwise (· ≤ ·) :=
      fun hp => ha (List.pairwise_append.mp (List.pairwise_append.mp hp).1).2.1
    cases h with
    | first hxy hyz => exact iff_of_false (hh (by simp; omega)) (hh (by simp; omega))
    | second hxy hyz => exact iff_of_false (hh (by simp; omega)) (hh (by simp; omega))

private theorem interval_step {n : ℕ} {u v : List ℕ}
    (h : KnuthEq (positiveWord v) ((low n u).map Nat.succ)) (a b : ℕ) (hb : b ≤ n) :
    KnuthEq (intervalWord (a+1) (b+1) v) ((intervalWord a b u).map Nat.succ) := by
  have H := interval_insertion h.inserts (a+1) (b+1)
  have he (w : List ℕ) : intervalWord (a+1) (b+1) (positiveWord w) = intervalWord (a+1) (b+1) w := by
    unfold intervalWord positiveWord
    rw [List.filter_filter]
    congr 1
    funext x
    simp
    omega
  have he' (w : List ℕ) : intervalWord (a+1) (b+1) ((low n w).map Nat.succ) =
      (intervalWord a b w).map Nat.succ := by
    induction w with
    | nil => rfl
    | cons x w ih =>
      by_cases hl : x < n <;> by_cases ht : a ≤ x ∧ x < b
      · simpa [intervalWord,low,hl,ht] using ih
      · simpa [intervalWord,low,hl,ht] using ih
      · omega
      · simpa [intervalWord,low,hl,ht] using ih
  exact (knuth_iff_insertion _ _).mpr (by simpa only [he,he'] using H)

private theorem surviving_interval {n : ℕ} (w : ℕ → List ℕ)
    (H : ∀ i, KnuthEq (positiveWord (w (i+1))) ((low n (w i)).map Nat.succ))
    (a b k : ℕ) (hb : b+k ≤ n+1) :
    insertWord [] (intervalWord (a+k) (b+k) (w k)) =
      (insertWord [] (intervalWord a b (w 0))).map (List.map (fun x => x+k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc a k 1,← Nat.add_assoc b k 1,(interval_step (H k) (a+k) (b+k) (by omega)).inserts,insertion_succ,ih (by omega)]
    simp [List.map_map,Function.comp_def,Nat.add_assoc]

noncomputable abbrev promoteTimes {n c r s : ℕ} (hs : 0 < s) (k : ℕ) (T : StandardTuple (n+1) c (r,s)) :=
  (tuplePromotion hs)^[k] T

theorem promotion_surviving_factor {n c r s : ℕ} (hs : 0 < s) (T : StandardTuple (n+1) c (r,s))
    (j : Fin c) (a b k : ℕ) (hb : b+k ≤ n+1) :
    insertWord [] (intervalWord (a+k) (b+k) (rowWord ((promoteTimes hs k T).val j))) =
      (insertWord [] (intervalWord a b (rowWord (T.val j)))).map (List.map (fun x => x+k)) := by
  apply surviving_interval (w := fun i => rowWord ((promoteTimes hs i T).val j)) _ a b k hb
  intro i
  rw [promoteTimes,Function.iterate_succ_apply']
  exact tuplePromotion_step _ _ _

private theorem tuple_step {n c r s : ℕ} (hs : 0 < s) (T : StandardTuple (n+1) c (r,s)) :
    KnuthEq (positiveWord (tupleWord ((tuplePromotion hs T).val))) ((low n (tupleWord T.val)).map Nat.succ) := by
  suffices hh : ∀ l : List (Fin c), KnuthEq
      (positiveWord (l.flatMap (fun j => rowWord (((tuplePromotion hs) T).val j))))
      ((low n (l.flatMap (fun j => rowWord (T.val j)))).map Nat.succ) from hh _
  intro l
  induction l with
  | nil => exact .refl []
  | cons j l ih =>
    simpa only [List.flatMap_cons,positiveWord,low,List.filter_append,List.map_append] using
      (tuplePromotion_step hs T j).append ih

/-- Increasing order on a surviving interval is preserved across factor boundaries. -/
theorem promotion_surviving_plateau {n c r s : ℕ} (hs : 0 < s) (T : StandardTuple (n+1) c (r,s))
    (a b k : ℕ) (hb : b+k ≤ n+1) :
    (intervalWord (a+k) (b+k) (tupleWord (promoteTimes hs k T).val)).Pairwise (· ≤ ·) ↔
      (intervalWord a b (tupleWord T.val)).Pairwise (· ≤ ·) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [promoteTimes,Function.iterate_succ_apply',← Nat.add_assoc a k 1,← Nat.add_assoc b k 1]
    have hh := (interval_step (tuple_step hs (promoteTimes hs k T)) (a+k) (b+k) (by omega)).sorted
    exact hh.trans (by simpa only [List.pairwise_map,Nat.succ_le_succ_iff] using ih (by omega))

theorem promotion_energy_iterate {n c r s : ℕ} (k : ℕ) (T : StandardTuple (n+1) (c+1) (r+1,s+1)) :
    Nat.ModEq (c+1) (singleBlockEnergy (promoteTimes (Nat.zero_lt_succ s) k T).val + k)
      (singleBlockEnergy T.val) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [promoteTimes,Function.iterate_succ_apply']
    have hh := (tuplePromotion_energy (promoteTimes (Nat.zero_lt_succ s) k T)).add_right k
    exact (by simpa only [Nat.add_right_comm _ 1 k,Nat.add_assoc] using hh : Nat.ModEq _ _ _).trans ih

end KRRect

namespace KRRect

open OMA.S_arxiv_2510_24490

private theorem reflect_cut (n k : ℕ) (hk : k ≤ n+1) (w : List ℕ) (hw : ∀ a ∈ w, a ≤ n) :
    low (n+1-k) (revcomp (n+1) w) = revcomp (n+1) (largeWord k w) ∧
      largeWord (n+1-k) (revcomp (n+1) w) = revcomp (n+1) (low k w) := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons a w ih =>
    obtain ⟨hl,hh⟩ := ih (fun b hb => hw b (List.mem_cons_of_mem _ hb))
    have ha := hw a (by simp)
    unfold low revcomp largeWord at *
    by_cases h : k ≤ a
    · simp [List.filter_append,h,Nat.not_lt_of_ge h,show n-a < n+1-k by omega,show ¬ n < n-a+k by omega] at hl hh ⊢
      exact ⟨hl,hh⟩
    · simp [List.filter_append,h,Nat.lt_of_not_ge h,show n+1-k ≤ n-a by omega,show n < n-a+k by omega] at hl hh ⊢
      exact ⟨hl,hh⟩

theorem revcomp_sorted (n : ℕ) (w : List ℕ) (hb : ∀ a ∈ w, a < n) :
    (revcomp n w).Pairwise (· ≤ ·) ↔ w.Pairwise (· ≤ ·) := by
  rw [revcomp,List.pairwise_reverse,List.pairwise_map]
  simp only [List.pairwise_iff_getElem]
  constructor <;> intro H i j hi hj hij <;> have he := H i j hi hj hij <;>
    have h₁ := hb _ (List.getElem_mem hi) <;> have h₂ := hb _ (List.getElem_mem hj) <;> omega

/-- After wrapping k ranks, the low part of the rotated complement has the
same shape as the original factor with those k ranks removed. -/
theorem promotion_rotated_cut {n c r s : ℕ} (hs : 0 < s) (T : StandardTuple (n+1) c (r,s))
    (j : Fin c) (k : ℕ) (hk : k ≤ n+1) :
    let U := (promoteTimes hs k T).val j
    let b := n+1-k
    (insertWord [] (low b (rowWord (rotateComplement U)))).map List.length =
      (insertWord [] (low b (rowWord (T.val j)))).map List.length := by
  let U := (promoteTimes hs k T).val j
  let b := n+1-k
  have he := promotion_surviving_factor hs T j 0 b k (by dsimp [b]; omega)
  have he' : intervalWord k (b+k) (rowWord U) = largeWord k (rowWord U) := by
    unfold intervalWord largeWord
    apply List.filter_congr
    intro a ha
    have hh := rowWord_bound U a ha
    have hbk : b+k = n+1 := Nat.sub_add_cancel hk
    simp [hbk,hh]
  simp only [Nat.zero_add] at he
  rw [he'] at he
  have hh := congrArg (List.map List.length) he
  have hb (a) (ha : a ∈ rowWord U) := rowWord_bound U a ha
  change (insertWord [] (low b (rowWord (rotateComplement U)))).map List.length = _
  rw [rotated_word,(reflect_cut n k hk _ (fun a ha => Nat.le_of_lt_succ (hb a ha))).1,
    revcomp_shape (n+1) (largeWord k (rowWord U)) ((tuple_factor_nodup (promoteTimes hs k T) j).filter _) (fun a ha => hb a (List.mem_of_mem_filter ha))]
  simpa [intervalWord,low,List.map_map,Function.comp_def,b] using hh

private theorem large_sorted_iff {n r s : ℕ} (T : Filling n (r+1,s)) (hT : IsSemistandard T) (b : ℕ) :
    (largeWord b (rowWord T)).Pairwise (· ≤ ·) ↔
      ∀ i : Fin (r+1), i < Fin.last r → ∀ j, (T i j).val < b := by
  let row (i : Fin (r+1)) := (List.finRange s).map (fun c => (T i c).val)
  let f (i : Fin (r+1)) := largeWord b (row i)
  have hm (i : Fin (r+1)) (j : Fin s) (h : b ≤ (T i j).val) : (T i j).val ∈ f i :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩,decide_eq_true h⟩
  change ((List.finRange (r+1)).reverse.flatMap row |>.filter _).Pairwise _ ↔ _
  rw [List.filter_flatMap,List.pairwise_flatMap,List.pairwise_reverse]
  constructor
  · intro H i hi j
    by_contra! h
    have hcol := hT.2 i (Fin.last r) j hi
    have hle := List.pairwise_iff_getElem.mp H.2 i.val r (by simpa only [List.length_finRange] using i.isLt) (by simp) hi
    simp only [List.getElem_finRange] at hle
    exact hcol.not_ge (hle _ (hm _ j (h.trans hcol.le)) _ (hm i j h))
  · intro H
    constructor
    · intro i _
      exact ((List.pairwise_map.mpr ((List.sortedLT_finRange _).pairwise.imp
        (fun h => hT.1 i _ _ h.le)) : (row i).Pairwise (· ≤ ·))).filter _
    · apply (List.sortedLT_finRange _).pairwise.imp
      intro i j hij _ _ a ha
      obtain ⟨ha',hb⟩ := List.mem_filter.mp ha
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha'
      exact False.elim ((H i (hij.trans_le (Fin.le_last j)) k).not_ge (of_decide_eq_true hb))

private theorem row_full_iff {n r s : ℕ} (T : Filling n (r,s)) (hT : IsSemistandard T)
    (hs : 0 < s) (b : ℕ) (i : Fin r) :
    shapeRow (insertWord [] (low b (rowWord T))) i.val = s ↔ ∀ j, (T i j).val < b := by
  rw [restricted_row_width T hT hs]
  let u := (List.finRange s).map (fun c => (T i c).val)
  change (u.filter _).length = s ↔ _
  have he : u.length = s := by simp [u]
  conv_lhs => rw [← he,List.length_filter_eq_length_iff]
  simp [u]

theorem promotion_wrapped_factor {n c r s : ℕ} (hs : 0 < s) (T : StandardTuple (n+1) c (r+1,s))
    (j : Fin c) (k : ℕ) (hk : k ≤ n+1) :
    (low k (rowWord ((promoteTimes hs k T).val j))).Pairwise (· ≤ ·) ↔
      (largeWord (n+1-k) (rowWord (T.val j))).Pairwise (· ≤ ·) := by
  let U := (promoteTimes hs k T).val j
  let V := rotateComplement U
  let b := n+1-k
  have hU := (promoteTimes hs k T).prop.1 j
  have hV := rotated_ss U hU
  have he : largeWord b (rowWord V) = revcomp (n+1) (low k (rowWord U)) := by
    rw [rotated_word]
    exact (reflect_cut n k hk _ (fun a ha => Nat.le_of_lt_succ (rowWord_bound U a ha))).2
  have hc := promotion_rotated_cut hs T j k hk
  have hh (i : Fin (r+1)) : shapeRow (insertWord [] (low b (rowWord V))) i.val =
      shapeRow (insertWord [] (low b (rowWord (T.val j)))) i.val := by rw [shape_lookup,shape_lookup,hc]
  rw [← revcomp_sorted (n+1) (low k (rowWord U)) (fun a ha => rowWord_bound U a (List.mem_of_mem_filter ha)),
    ← he,large_sorted_iff V hV,large_sorted_iff _ (T.prop.1 j)]
  simp_rw [← row_full_iff V hV hs b,hh,row_full_iff _ (T.prop.1 j) hs b]
  rfl

private theorem wrap_iterate (n a k : ℕ) (ha : a ≤ n) (hk : k ≤ n+1) :
    (wrapRank n)^[k] a = if a+k < n+1 then a+k else a+k-(n+1) := by
  induction k with
  | zero => simp [Nat.lt_succ_of_le ha]
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih (by omega)]
    unfold wrapRank
    split_ifs <;> omega

private theorem factor_iterate_content {n c r s : ℕ} (hs : 0 < s) (T : StandardTuple (n+1) c (r,s))
    (j : Fin c) (k : ℕ) : (rowWord ((promoteTimes hs k T).val j)).Perm
      ((rowWord (T.val j)).map (wrapRank n)^[k]) := by
  induction k with
  | zero => simp [promoteTimes]
  | succ k ih =>
    rw [promoteTimes,Function.iterate_succ_apply']
    have hh := (tuplePromotion_step hs (promoteTimes hs k T) j).content.trans (ih.map (wrapRank n))
    simpa only [List.map_map,Function.iterate_succ'] using hh

private theorem wrapped_mem {n c r s : ℕ} (hs : 0 < s) (T : StandardTuple (n+1) c (r,s))
    (j : Fin c) (k : ℕ) (hk : k ≤ n+1) (a : ℕ) :
    a ∈ low k (rowWord ((promoteTimes hs k T).val j)) ↔
      a+(n+1-k) ∈ largeWord (n+1-k) (rowWord (T.val j)) := by
  simp only [low,largeWord,List.mem_filter,decide_eq_true_eq,(factor_iterate_content hs T j k).mem_iff,
    List.mem_map]
  constructor
  · rintro ⟨⟨b,hb,he⟩,ha⟩
    have hh := Nat.le_of_lt_succ (rowWord_bound (T.val j) b hb)
    rw [wrap_iterate _ _ _ hh hk] at he
    have he' : b = a+(n+1-k) := by split at he <;> omega
    exact ⟨he' ▸ hb,by omega⟩
  · rintro ⟨ha,_⟩
    have hh := Nat.le_of_lt_succ (rowWord_bound (T.val j) _ ha)
    refine ⟨⟨_,ha,?_⟩,by omega⟩
    rw [wrap_iterate _ _ _ hh hk]
    split <;> omega

private theorem ordered_factors {c : ℕ} (f g : Fin c → List ℕ) (b : ℕ)
    (hs : ∀ i, (f i).Pairwise (· ≤ ·) ↔ (g i).Pairwise (· ≤ ·))
    (hm : ∀ i a, a ∈ f i ↔ a+b ∈ g i) (hb : ∀ i a, a ∈ g i → b ≤ a) :
    ((List.finRange c).flatMap f).Pairwise (· ≤ ·) ↔ ((List.finRange c).flatMap g).Pairwise (· ≤ ·) := by
  simp only [List.pairwise_flatMap]
  constructor
  · rintro ⟨h,h'⟩
    refine ⟨fun i hi => (hs i).mp (h i hi),?_⟩
    apply h'.imp
    intro i j hij x hx y hy
    have h₁ := hb i x hx
    have h₂ := hb j y hy
    have H := hij (x-b) ((hm i _).mpr (by rwa [Nat.sub_add_cancel h₁]))
      (y-b) ((hm j _).mpr (by rwa [Nat.sub_add_cancel h₂]))
    omega
  · rintro ⟨h,h'⟩
    refine ⟨fun i hi => (hs i).mpr (h i hi),?_⟩
    apply h'.imp
    intro i j hij x hx y hy
    exact Nat.le_of_add_le_add_right (hij _ ((hm i _).mp hx) _ ((hm j _).mp hy))

/-- The entire wrapping plateau, including comparisons between different
factors, reads in increasing order exactly when it did before promotion. -/
theorem promotion_wrapped_plateau {n c r s : ℕ} (hs : 0 < s) (T : StandardTuple (n+1) c (r+1,s))
    (k : ℕ) (hk : k ≤ n+1) :
    (low k (tupleWord (promoteTimes hs k T).val)).Pairwise (· ≤ ·) ↔
      (largeWord (n+1-k) (tupleWord T.val)).Pairwise (· ≤ ·) := by
  simpa only [tupleWord,low,largeWord,List.filter_flatMap] using
    ordered_factors (fun j => low k (rowWord ((promoteTimes hs k T).val j)))
      (fun j => largeWord (n+1-k) (rowWord (T.val j))) (n+1-k)
      (fun j => promotion_wrapped_factor hs T j k hk) (fun j => wrapped_mem hs T j k hk)
      (fun _ _ ha => of_decide_eq_true (List.mem_filter.mp ha).2)

theorem largest_plateau_bound {n r s : ℕ} (T : Filling n (r+1,s)) (hT : IsSemistandard T)
    (b : ℕ) (h : (largeWord b (rowWord T)).Pairwise (· ≤ ·)) :
    (largeWord b (rowWord T)).length ≤ s := by
  let row (i : Fin (r+1)) := (List.finRange s).map (fun c => (T i c).val)
  have he (i : Fin r) : largeWord b (row i.castSucc) = [] :=
    List.filter_eq_nil_iff.mpr (by
      intro a ha
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
      simp only [decide_eq_true_eq]
      exact ((large_sorted_iff _ hT b).mp h _ i.castSucc_lt_last j).not_ge)
  change (largeWord b ((List.finRange (r+1)).reverse.flatMap row)).length ≤ s
  rw [List.finRange_succ_last,List.reverse_append]
  have hl : (((List.finRange r).map Fin.castSucc).reverse.flatMap (fun i => largeWord b (row i))) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hi)
    exact he j
  unfold largeWord at hl ⊢
  simp only [List.reverse_singleton,List.singleton_append,List.flatMap_cons,List.filter_append,
    List.filter_flatMap,hl,List.append_nil]
  exact (List.length_filter_le ..).trans_eq (by simp [row])

end KRRect

namespace KRRect

open OMA.S_arxiv_2510_24490
open scoped Classical

/-- Each part is a letter multiplicity. A standardized word can be
destandardized precisely when each corresponding interval reads in order. -/
def OrderedContent (w : List ℕ) (a : ℕ) : List ℕ → Prop
  | [] => True
  | b::bs => (intervalWord a (a+b) w).Pairwise (· ≤ ·) ∧ OrderedContent w (a+b) bs

theorem ordered_append (w : List ℕ) (a : ℕ) (u v : List ℕ) :
    OrderedContent w a (u++v) ↔ OrderedContent w a u ∧ OrderedContent w (a+u.sum) v := by
  induction u generalizing a with
  | nil => simp [OrderedContent]
  | cons d u ih => simp only [List.cons_append,OrderedContent,ih,List.sum_cons,Nat.add_assoc,and_assoc]

private theorem tuple_word_bound {v c : ℕ} {S : Rectangle} (T : StandardTuple v c S) :
    ∀ a ∈ tupleWord T.val, a < v := fun _ ha => List.mem_range.mp (T.prop.2.mem_iff.mp ha)

private theorem surviving_content {n c r s : ℕ} (hs : 0 < s) (T : StandardTuple (n+1) c (r,s))
    (k a : ℕ) (bs : List ℕ) (hb : a+bs.sum+k ≤ n+1) :
    OrderedContent (tupleWord (promoteTimes hs k T).val) (a+k) bs ↔
      OrderedContent (tupleWord T.val) a bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.sum_cons] at hb
    change (_ ∧ OrderedContent _ (a+k+b) bs) ↔ (_ ∧ OrderedContent _ (a+b) bs)
    rw [show a+k+b = a+b+k by omega]
    exact and_congr (promotion_surviving_plateau hs T a (a+b) k (by omega)) (ih _ (by omega))

theorem promotion_rotates_content {n c r s : ℕ} (hs : 0 < s) (T : StandardTuple (n+1) c (r+1,s))
    (bs : List ℕ) (k : ℕ) (ht : bs.sum+k = n+1) :
    OrderedContent (tupleWord (promoteTimes hs k T).val) 0 (k::bs) ↔
      OrderedContent (tupleWord T.val) 0 (bs++[k]) := by
  have he : intervalWord bs.sum (bs.sum+k) (tupleWord T.val) = largeWord (n+1-k) (tupleWord T.val) := by
    apply List.filter_congr
    intro a ha
    have := tuple_word_bound T a ha
    simp only [decide_eq_decide]
    omega
  rw [ordered_append]
  simp only [OrderedContent,Nat.zero_add,and_true,he]
  have hw := promotion_wrapped_plateau hs T k (by omega)
  simp only [low,intervalWord,Nat.zero_le,true_and] at hw ⊢
  exact and_comm.trans (and_congr (by simpa only [Nat.zero_add] using surviving_content hs T k 0 bs (by omega)) hw)

noncomputable def contentCharacter (v c : ℕ) (S : Rectangle) (q : ℂ) (bs : List ℕ) : ℂ :=
  ∑ T : StandardTuple v c S, if OrderedContent (tupleWord T.val) 0 bs then q ^ singleBlockEnergy T.val else 0

/-- The coefficient indexed by a cyclically rotated content picks up the
inverse k-th power of the root of unity. -/
theorem content_rotation {n c r s : ℕ} (bs : List ℕ) (k : ℕ) (ht : bs.sum+k = n+1)
    (q : ℂ) (hq : q^(c+1) = 1) :
    q^k * contentCharacter (n+1) (c+1) (r+1,s+1) q (k::bs) =
      contentCharacter (n+1) (c+1) (r+1,s+1) q (bs++[k]) := by
  let e : Equiv.Perm (StandardTuple (n+1) (c+1) (r+1,s+1)) :=
    Equiv.ofBijective _ ((tuplePromotion (Nat.zero_lt_succ s)).bijective.iterate k)
  unfold contentCharacter
  rw [← Equiv.sum_comp e (fun T => if OrderedContent (tupleWord T.val) 0 (k::bs) then q ^ singleBlockEnergy T.val else 0),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  change q^k * (if OrderedContent (tupleWord (promoteTimes _ k T).val) 0 (k::bs) then _ else _) = _
  simp only [promotion_rotates_content _ T bs k ht]
  split
  · rw [mul_comm,← pow_add]
    exact pow_eq_pow_of_modEq (promotion_energy_iterate k T) hq
  · simp

theorem content_vanish_of_rotation {n c r s : ℕ} (bs : List ℕ) (k : ℕ) (ht : bs.sum+k = n+1)
    (q : ℂ) (hq : IsPrimitiveRoot q (c+1)) (hk : ¬ (c+1) ∣ k)
    (he : contentCharacter (n+1) (c+1) (r+1,s+1) q (k::bs) =
      contentCharacter (n+1) (c+1) (r+1,s+1) q (bs++[k])) :
    contentCharacter (n+1) (c+1) (r+1,s+1) q (bs++[k]) = 0 := by
  have hh := content_rotation bs k ht q hq.pow_eq_one (r := r) (s := s)
  rw [he] at hh
  by_contra hn
  exact hk (hq.dvd_of_pow_eq_one _ ((mul_left_inj' hn).mp (hh.trans (one_mul _).symm)))

end KRRect

namespace KRRect

open OMA.S_arxiv_2510_24490
open scoped Classical

private theorem factor_length {n : ℕ} {S : Rectangle} (T : Filling n S) :
    (rowWord T).length = S.1*S.2 := by simp [rowWord,List.length_flatMap,List.sum_replicate]

def wordBlock (w : List ℕ) (d i : ℕ) := (w.drop (i*d)).take d

private theorem flatten_block (L : List (List ℕ)) (d : ℕ) (hl : ∀ u ∈ L, u.length = d)
    (i : ℕ) (hi : i < L.length) : wordBlock L.flatten d i = L[i] := by
  induction L generalizing i with
  | nil => simp at hi
  | cons u us ih =>
    have hu := hl u (by simp)
    cases i with
    | zero => simpa [wordBlock] using (List.take_left' (l₂ := us.flatten) hu)
    | succ i =>
      have he := ih (fun w h => hl w (List.mem_cons_of_mem _ h)) i (by simpa using hi)
      simpa only [wordBlock,List.flatten_cons,Nat.succ_mul,Nat.add_comm (i*d) d,
        ← List.drop_drop,List.drop_left' hu,List.getElem_cons_succ] using he

theorem tuple_word_block {n c : ℕ} {S : Rectangle} (T : Fin c → Filling n S) (i : Fin c) :
    wordBlock (tupleWord T) (S.1*S.2) i.val = rowWord (T i) := by
  let L := (List.finRange c).map (fun j => rowWord (T j))
  have hl (u) (hu : u ∈ L) : u.length = S.1*S.2 := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
    exact factor_length _
  simpa [L,tupleWord,List.flatMap_def] using flatten_block L _ hl i.val (by simp [L])

private theorem join_blocks (w : List ℕ) (c d : ℕ) :
    (List.finRange c).flatMap (fun j => wordBlock w d j.val) = w.take (c*d) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [List.finRange_succ_last,List.flatMap_append]
    simpa [List.flatMap_map,Function.comp_def,ih,Nat.succ_mul,List.take_add,wordBlock] using
      (show (List.finRange c).flatMap (fun j => wordBlock w d j.val) ++ wordBlock w d c =
        w.take (c*d) ++ wordBlock w d c from congrArg (· ++ wordBlock w d c) ih)

theorem tuple_word_length {n c : ℕ} {S : Rectangle} (T : Fin c → Filling n S) :
    (tupleWord T).length = c*(S.1*S.2) := by
  simp [tupleWord,List.length_flatMap,factor_length,List.sum_replicate]

private theorem shapeChain_eq {u v : List ℕ} (h : recordingChain u = recordingChain v) :
    shapeChain u = shapeChain v := by
  funext i
  exact lengths_of_shape (insertion_tableau _) (insertion_tableau _) (fun k => congrFun (congrFun h i) k)

theorem recording_realizes_rectangle {v r s : ℕ} (A : Filling v (r,s)) (hA : IsSemistandard A)
    (hs : 0 < s) (w : List ℕ) (hl : w.length = r*s) (hb : ∀ a ∈ w, a < v)
    (h : recordingChain w = recordingChain (rowWord A)) :
    ∃ B : Filling v (r,s), IsSemistandard B ∧ rowWord B = w := by
  have hc (i) : shapeChain w i = rectangleChain s r i :=
    (congrFun (shapeChain_eq h) i).trans (rowWord_recording A hA hs i)
  obtain ⟨hw,_⟩ := rectangle_word_recognition r s hs w hl hc
  obtain ⟨B,hB,hins⟩ := realize_rectangle _ (insertion_tableau w) hw hs
    (fun u hu a ha => hb a ((reading_insertion_perm w).mem_iff.mp ((reading_mem ..).2 ⟨u,hu,ha⟩)))
  exact ⟨B,hB,word_pair_injective hins (funext fun i => (rowWord_recording B hB hs i).trans (hc i).symm)⟩

private theorem word_injective {n c : ℕ} {S : Rectangle} {T U : StandardTuple n c S} (hs : 0 < S.2)
    (h : tupleWord T.val = tupleWord U.val) : T = U := by
  apply Subtype.ext
  funext i j k
  have hh := congrArg (fun w => insertWord [] (wordBlock w (S.1*S.2) i.val)) h
  simp only [tuple_word_block,rowWord_inserts _ (T.prop.1 i) hs,rowWord_inserts _ (U.prop.1 i) hs] at hh
  exact Fin.ext (List.map_inj_left.mp (List.map_inj_left.mp hh j (List.mem_finRange j)) k (List.mem_finRange k))

theorem recording_realizes_tuple {n c r s : ℕ} (A : StandardTuple n c (r,s)) (hs : 0 < s)
    (p : Equiv.Perm (Fin n)) (h : recordingChain (permWord p) = recordingChain (tupleWord A.val)) :
    ∃! B : StandardTuple n c (r,s), tupleWord B.val = permWord p := by
  obtain ⟨q,hq⟩ := permWord_of_perm A.prop.2
  have hn : n = c*(r*s) := (by simpa [permWord] using congrArg List.length hq : n = (tupleWord A.val).length) |>.trans
    (tuple_word_length _)
  have hp : (permWord p).Perm (List.range n) := by
    apply List.perm_ext_iff_of_nodup (List.nodup_ofFn_ofInjective (Fin.val_injective.comp p.injective)) List.nodup_range |>.mpr
    intro x
    simp only [List.mem_ofFn,List.mem_range]
    exact ⟨fun ⟨j,hj⟩ => hj ▸ (p j).isLt,fun hx => ⟨p.symm ⟨x,hx⟩,by simp⟩⟩
  have H (j : Fin c) := segment_recording (hq ▸ h : recordingChain (permWord p) = recordingChain (permWord q))
    (j.val*(r*s)) (r*s)
  choose B hB hword using fun j : Fin c =>
    recording_realizes_rectangle (A.val j) (A.prop.1 j) hs (wordBlock (permWord p) (r*s) j.val)
      (by
        have hl := Nat.mul_le_mul_right (r*s) j.isLt
        simp only [wordBlock,List.length_take,List.length_drop,permWord,List.length_ofFn]
        apply min_eq_left
        rw [Nat.succ_mul,← hn] at hl
        omega)
      (fun a ha => List.mem_range.mp (hp.mem_iff.mp (List.mem_of_mem_drop (List.mem_of_mem_take ha))))
      (by rw [← tuple_word_block A.val j,← hq]; exact H j)
  have hw : tupleWord B = permWord p := by
    simp only [tupleWord,hword,join_blocks,← hn,List.take_of_length_le (by simp [permWord] : (permWord p).length ≤ n)]
  refine ⟨⟨B,hB,hw ▸ hp⟩,hw,fun D hD => word_injective hs (hD.trans hw.symm)⟩

private theorem tuple_pair_slice {n c : ℕ} {S : Rectangle} (T : Fin (c+1) → Filling n S) (i : Fin c) :
    let d := S.1*S.2
    rowWord (T i.castSucc) ++ rowWord (T i.succ) =
      ((tupleWord T).take (i.val*d+(d+d))).drop (i.val*d) := by
  dsimp only
  rw [← tuple_word_block T i.castSucc,← tuple_word_block T i.succ]
  rw [List.drop_take,Nat.add_sub_cancel_left,List.take_add]
  simp only [wordBlock,List.drop_drop,
    Fin.val_castSucc,Fin.val_succ,Nat.succ_mul]

theorem energy_of_recording {n c : ℕ} {S : Rectangle} (A B : StandardTuple n c S)
    (h : recordingChain (tupleWord A.val) = recordingChain (tupleWord B.val)) :
    singleBlockEnergy A.val = singleBlockEnergy B.val := by
  cases c with
  | zero => rfl
  | succ c =>
    apply energy_of_local_charges
    intro i
    obtain ⟨p,hp⟩ := permWord_of_perm A.prop.2
    obtain ⟨q,hq⟩ := permWord_of_perm B.prop.2
    exact adjacent_charge_of_recording (by simpa only [hp,hq] using h : recordingChain (permWord p) = recordingChain (permWord q))
      _ _ _ (hp ▸ tuple_pair_slice A.val i) (hq ▸ tuple_pair_slice B.val i)

abbrev StraightStandard (v : ℕ) (l : List ℕ) := {P : List (List ℕ) //
  Tableau P ∧ (reading P).Perm (List.range v) ∧ P.map List.length = l}

private theorem finite_straight (v : ℕ) (l : List ℕ) : Finite (StraightStandard v l) := by
  choose p hp using fun P : StraightStandard v l => permWord_of_perm P.prop.2.1
  apply Finite.of_injective p
  intro P Q h
  have he : reading P.val = reading Q.val := (hp P).symm.trans ((congrArg permWord h).trans (hp Q))
  exact Subtype.ext (by rw [← straight_word_inserts _ P.prop.1,he,straight_word_inserts _ Q.prop.1])

noncomputable instance straightFintype (v : ℕ) (l : List ℕ) : Fintype (StraightStandard v l) :=
  @Fintype.ofFinite _ (finite_straight v l)

abbrev RecordClass {n c : ℕ} {S : Rectangle} (A : StandardTuple n c S) :=
  {B : StandardTuple n c S // recordingChain (tupleWord B.val) = recordingChain (tupleWord A.val)}

def insertionOfClass {n c : ℕ} {S : Rectangle} {A : StandardTuple n c S} (B : RecordClass A) :
    StraightStandard n ((insertWord [] (tupleWord A.val)).map List.length) := by
  have h (T : StandardTuple n c S) : (tupleWord T.val).length = n := by simpa using T.prop.2.length_eq
  exact ⟨_,insertion_tableau _,(reading_insertion_perm _).trans B.val.prop.2,by
    simpa only [shapeChain,List.take_of_length_le (h B.val).le,List.take_of_length_le (h A).le] using congrFun (shapeChain_eq B.prop) n⟩

private theorem class_surjective {n c r s : ℕ} (A : StandardTuple n c (r,s)) (hs : 0 < s) :
    Function.Surjective (insertionOfClass (A := A)) := by
  intro P
  let w := tupleWord A.val
  have hw : w.length = n := by simpa using A.prop.2.length_eq
  have hc : ∀ i < n, ShapeCover (shapeChain w i) (shapeChain w (i+1)) := by
    intro i hi
    have hh : i < w.length := hw ▸ hi
    unfold shapeChain
    rw [List.take_succ_eq_append_getElem hh]
    simpa only [insertWord,List.foldl_append,List.foldl_cons,List.foldl_nil] using
      insertion_cover w[i] _ (insertion_tableau (w.take i))
  obtain ⟨p,⟨hp,hq⟩,_⟩ := permutation_rsk P.val P.prop.1 P.prop.2.1 (shapeChain w) rfl hc
    (by simpa [shapeChain,← hw] using P.prop.2.2)
  have he : recordingChain (permWord p) = recordingChain w := by
    funext i k
    by_cases hi : i ≤ n
    · exact shapeRow_eq _ _ (hq i hi) k
    · have h₁ : (permWord p).length ≤ i := by simp [permWord]; omega
      have h₂ : w.length ≤ i := by omega
      simp only [recordingChain,List.take_of_length_le h₁,List.take_of_length_le h₂,hp]
      exact shapeRow_eq _ _ P.prop.2.2 k
  obtain ⟨B,hB,_⟩ := recording_realizes_tuple A hs p he
  refine ⟨⟨B,by rw [hB]; exact he⟩,Subtype.ext ?_⟩
  change insertWord [] (tupleWord B.val) = P.val
  rwa [hB]

/-- At fixed recording chain, insertion gives every standard tableau of
the final shape exactly once. -/
noncomputable def recordingEquiv {n c r s : ℕ} (A : StandardTuple n c (r,s)) (hs : 0 < s) :
    RecordClass A ≃ StraightStandard n ((insertWord [] (tupleWord A.val)).map List.length) :=
  Equiv.ofBijective insertionOfClass ⟨by
    intro B C h
    apply Subtype.ext
    apply word_injective hs
    exact word_pair_injective (congrArg Subtype.val h) (shapeChain_eq (B.prop.trans C.prop.symm)),
    class_surjective A hs⟩

theorem ordered_knuth {u v : List ℕ} (h : KnuthEq u v) (a : ℕ) (bs : List ℕ) :
    OrderedContent u a bs ↔ OrderedContent v a bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    exact and_congr (((knuth_iff_insertion _ _).mpr (interval_insertion h.inserts a (a+b))).sorted) (ih _)

noncomputable def straightContent (n : ℕ) (l bs : List ℕ) : ℂ :=
  ∑ P : StraightStandard n l, if OrderedContent (reading P.val) 0 bs then 1 else 0

theorem recording_class_sum {n c r s : ℕ} (A : StandardTuple n c (r,s)) (hs : 0 < s)
    (q : ℂ) (bs : List ℕ) :
    (∑ B : RecordClass A, if OrderedContent (tupleWord B.val.val) 0 bs then q^singleBlockEnergy B.val.val else 0) =
      q^singleBlockEnergy A.val * straightContent n ((insertWord [] (tupleWord A.val)).map List.length) bs := by
  unfold straightContent
  rw [← Equiv.sum_comp (recordingEquiv A hs) (fun P => if OrderedContent (reading P.val) 0 bs then (1 : ℂ) else 0),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B _
  have hh := ordered_knuth (word_reading (tupleWord B.val.val)) 0 bs
  change (if _ then _ else _) = _ * (if OrderedContent (reading (insertWord [] (tupleWord B.val.val))) 0 bs then _ else _)
  simp only [hh,energy_of_recording _ _ B.prop,mul_ite,mul_one,mul_zero]

end KRRect

namespace KRRect

open OMA.S_arxiv_2510_24490
open scoped Classical

private theorem low_reading_nil (n : ℕ) (T : List (List ℕ)) (ht : Tableau T)
    (he : low n (T.headD []) = []) : low n (reading T) = [] := by
  induction T with
  | nil => rfl
  | cons r rs ih =>
    have he' : low n r = [] := he
    have hh : low n (rs.headD []) = [] := by
      cases rs with
      | nil => rfl
      | cons s rs => exact low_above (ht.2.2.1 s (by simp)) n he'
    simpa only [reading,low,List.filter_append,List.append_eq_nil_iff] using And.intro (ih ht.2.2.2 hh) he'

theorem reading_restrict (n : ℕ) (T : List (List ℕ)) (ht : Tableau T) :
    reading (restrictRows n T) = low n (reading T) := by
  induction T with
  | nil => rfl
  | cons r rs ih =>
    by_cases he : low n r = []
    · simpa only [restrictRows,if_pos he,reading] using (low_reading_nil n (r::rs) ht he).symm
    · rw [restrictRows,if_neg he]
      simpa only [reading,low,List.filter_append] using
        congrArg (· ++ low n r) (ih ht.2.2.2)

private theorem graft_large_row (n : ℕ) (r u : List ℕ) (hb : ∀ a ∈ u, a < n) :
    largeWord n (u ++ largeWord n r) = largeWord n r := by
  have he : largeWord n u = [] := List.filter_eq_nil_iff.mpr (fun a ha => by
    simpa only [decide_eq_true_eq] using (hb a ha).not_ge)
  unfold largeWord at *
  simp only [List.filter_append,he,List.nil_append,List.filter_filter]
  simp

private theorem graft_large_reading (n : ℕ) (T U : List (List ℕ)) (hb : ∀ u ∈ U, ∀ a ∈ u, a < n) :
    largeWord n (reading (graft n T U)) = largeWord n (reading T) := by
  induction T generalizing U with
  | nil => rfl
  | cons r rs ih =>
    cases U with
    | nil => rfl
    | cons u us =>
      simp only [graft,reading,largeWord,List.filter_append]
      have h := ih us (fun t ht => hb t (List.mem_cons_of_mem _ ht))
      simpa only [largeWord,List.filter_append] using congrArg₂ (· ++ ·) h (graft_large_row n r u (hb u (by simp)))

private theorem ungraft (n : ℕ) (T U : List (List ℕ)) (ht : Tableau T)
    (hl : U.map List.length = (restrictRows n T).map List.length)
    (hb : ∀ u ∈ U, ∀ a ∈ u, a < n) :
    graft n (graft n T U) (restrictRows n T) = T := by
  induction T generalizing U with
  | nil => rfl
  | cons r rs ih =>
    cases U with
    | nil =>
      have he : restrictRows n (r::rs) = [] := by simpa using hl.symm
      rw [he]
      rfl
    | cons u us =>
      have hr : low n r ≠ [] := by intro he; simp [restrictRows,he] at hl
      simp only [restrictRows,if_neg hr,List.map_cons,List.cons.injEq] at hl
      simp only [graft,restrictRows,if_neg hr,graft_large_row _ _ _ (hb u (by simp)),split_row _ _ ht.2.1,
        ih us ht.2.2.2 hl.2 (fun t ht => hb t (List.mem_cons_of_mem _ ht))]

theorem low_range {n v : ℕ} (hn : n ≤ v) : low n (List.range v) = List.range n := by
  induction v with
  | zero =>
    obtain rfl : n = 0 := by omega
    rfl
  | succ v ih =>
    rcases hn.eq_or_lt with rfl | h
    · exact List.filter_eq_self.mpr fun _ ha => decide_eq_true (List.mem_range.mp ha)
    · have he := ih (by omega)
      unfold low at *
      rw [List.range_succ,List.filter_append,he]
      simp [show ¬ v < n by omega]

private theorem complement_range (n : ℕ) : revcomp n (List.range n) = List.range n := by
  apply List.ext_getElem (by simp [revcomp])
  intro i hi hj
  simp only [List.length_range] at hj
  simp [revcomp,List.getElem_reverse]
  omega

private def partialEvac (n : ℕ) (T : List (List ℕ)) :=
  graft n T (evacuate n (restrictRows n T))

private theorem complement_perm (n : ℕ) {u v : List ℕ} (h : u.Perm v) : (revcomp n u).Perm (revcomp n v) :=
  (List.reverse_perm _).trans ((h.map _).trans (List.reverse_perm _).symm)

private theorem partialEvac_spec {m : ℕ} {l : List ℕ} (P : StraightStandard m l) (n : ℕ) (hn : n ≤ m) :
    let T := partialEvac n P.val
    Tableau T ∧ (reading T).Perm (List.range m) ∧ T.map List.length = l ∧
      restrictRows n T = evacuate n (restrictRows n P.val) ∧
      largeWord n (reading T) = largeWord n (reading P.val) ∧ partialEvac n T = P.val := by
  let C := restrictRows n P.val
  have he : C = insertWord [] (low n (reading P.val)) := by
    rw [← restrict_insertion,straight_word_inserts _ P.prop.1]
  have hc : Tableau C := he ▸ insertion_tableau _
  have hr : reading C = low n (reading P.val) := reading_restrict _ _ P.prop.1
  have hp : (reading C).Perm (List.range n) := by
    rw [hr,← low_range hn]
    exact P.prop.2.1.filter _
  have hb (a) (ha : a ∈ reading C) : a < n := List.mem_range.mp (hp.mem_iff.mp ha)
  let U := evacuate n C
  have hU : (reading U).Perm (List.range n) :=
    (reading_insertion_perm _).trans ((complement_range n) ▸ complement_perm n hp)
  have hbu (u) (hu : u ∈ U) (a) (ha : a ∈ u) : a < n :=
    List.mem_range.mp (hU.mem_iff.mp ((reading_mem ..).2 ⟨u,hu,ha⟩))
  have hs := evacuate_shape n C hc (hp.nodup_iff.mpr List.nodup_range) hb
  obtain ⟨ht,hl,hh⟩ := graft_spec n P.val U P.prop.1 (insertion_tableau _) hs hbu
  have hhigh := graft_large_reading n P.val U hbu
  have hlow : (low n (reading (graft n P.val U))).Perm (low n (reading P.val)) := by
    rw [← reading_restrict _ _ ht,hh,← hr]
    exact hU.trans hp.symm
  have hsplit (w : List ℕ) : (low n w ++ largeWord n w).Perm w := by
    have he : (fun a : ℕ => !decide (a < n)) = (fun a => decide (n ≤ a)) := by
      funext a
      by_cases h : a < n <;> simp [h]
      omega
    simpa only [low,largeWord,he] using List.filter_append_perm (fun a => decide (a < n)) w
  refine ⟨ht,(hsplit _).symm.trans ((hlow.append (hhigh ▸ List.Perm.refl _)).trans ((hsplit _).trans P.prop.2.1)),
    hl.trans P.prop.2.2,hh,hhigh,?_⟩
  change graft n (graft n P.val U) (evacuate n (restrictRows n (graft n P.val U))) = P.val
  rw [hh,show evacuate n U = C from evacuate_twice n C hc hb]
  exact ungraft n P.val U P.prop.1 hs hbu

/-- Evacuate the first n ranks of a straight standard tableau and keep the
larger ranks in their old cells. This operation is an involution. -/
def prefixEvacuation {m : ℕ} {l : List ℕ} (n : ℕ) (hn : n ≤ m) : Equiv.Perm (StraightStandard m l) :=
  let f (P : StraightStandard m l) : StraightStandard m l :=
    ⟨partialEvac n P.val,(partialEvac_spec P n hn).1,(partialEvac_spec P n hn).2.1,(partialEvac_spec P n hn).2.2.1⟩
  let hf (P : StraightStandard m l) : f (f P) = P := Subtype.ext (partialEvac_spec P n hn).2.2.2.2.2
  ⟨f,f,hf,hf⟩

private theorem interval_reflect (n a b : ℕ) (hb : b ≤ n) (ha : a ≤ b) (w : List ℕ)
    (hw : ∀ x ∈ w, x < n) :
    intervalWord (n-b) (n-a) (revcomp n w) = revcomp n (intervalWord a b w) := by
  simp only [intervalWord,revcomp,List.filter_reverse,List.filter_map]
  congr 2
  apply List.filter_congr
  intro x hx
  have hh := hw x hx
  simp only [Function.comp_apply,decide_eq_decide]
  omega

private theorem ordered_reflect (n : ℕ) (w : List ℕ) (hw : ∀ x ∈ w, x < n)
    (a : ℕ) (bs : List ℕ) (hb : a+bs.sum ≤ n) :
    OrderedContent (revcomp n w) (n-(a+bs.sum)) bs.reverse ↔ OrderedContent w a bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    rw [List.reverse_cons,ordered_append]
    simp only [List.sum_cons,List.sum_reverse,OrderedContent,and_true]
    have hi := ih (a+b) (by simp only [List.sum_cons] at hb; omega)
    simp only [List.sum_cons] at hb
    have H := interval_reflect n a (a+b) (by omega) (by omega) w hw
    rw [show n-(a+(b+bs.sum))+bs.sum = n-(a+b) by omega,show n-(a+b)+b = n-a by omega,H,
      revcomp_sorted n (intervalWord a (a+b) w) (fun x hx => hw x (List.mem_of_mem_filter hx)),← Nat.add_assoc,hi,and_comm]

private theorem ordered_cut (w : List ℕ) (n a : ℕ) (bs : List ℕ) :
    (a+bs.sum ≤ n → (OrderedContent (low n w) a bs ↔ OrderedContent w a bs)) ∧
    (n ≤ a → (OrderedContent (largeWord n w) a bs ↔ OrderedContent w a bs)) := by
  induction bs generalizing a with
  | nil => exact ⟨fun _ => Iff.rfl,fun _ => Iff.rfl⟩
  | cons b bs ih =>
    have H (p : ℕ → Bool) (hp : ∀ x, a ≤ x → x < a+b → p x) :
        intervalWord a (a+b) (w.filter p) = intervalWord a (a+b) w := by
      unfold intervalWord
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      by_cases h : a ≤ x ∧ x < a+b
      · simp [h,hp _ h.1 h.2]
      · simp [h]
    constructor
    · intro h
      simp only [List.sum_cons] at h
      exact and_congr (iff_of_eq (congrArg (List.Pairwise (· ≤ ·))
        (H _ (fun x _ hx => decide_eq_true (by omega : x < n))))) ((ih (a+b)).1 (by omega))
    · intro h
      exact and_congr (iff_of_eq (congrArg (List.Pairwise (· ≤ ·))
        (H _ (fun x hx _ => decide_eq_true (h.trans hx))))) ((ih (a+b)).2 (by omega))

theorem prefixEvacuation_content {m : ℕ} {l : List ℕ} (P : StraightStandard m l)
    (bs ts : List ℕ) (hn : bs.sum ≤ m) :
    OrderedContent (reading ((prefixEvacuation bs.sum hn P).val)) 0 (bs.reverse++ts) ↔
      OrderedContent (reading P.val) 0 (bs++ts) := by
  let n := bs.sum
  let V := (prefixEvacuation n hn) P
  let C := restrictRows n P.val
  obtain ⟨_,_,_,hl,hh,_⟩ := partialEvac_spec P n hn
  change restrictRows n V.val = evacuate n C at hl
  change largeWord n (reading V.val) = largeWord n (reading P.val) at hh
  have he : KnuthEq (low n (reading V.val)) (revcomp n (low n (reading P.val))) := by
    rw [← reading_restrict n V.val V.prop.1,hl,← reading_restrict n P.val P.prop.1]
    exact (word_reading _).symm
  rw [ordered_append,ordered_append]
  simp only [List.sum_reverse,Nat.zero_add]
  apply and_congr
  · have H := ordered_reflect n (low n (reading P.val))
      (fun a ha => of_decide_eq_true (List.mem_filter.mp ha).2) 0 bs (by dsimp [n]; omega)
    rw [show n-(0+bs.sum) = 0 by dsimp [n]; omega] at H
    exact ((ordered_cut _ n 0 bs.reverse).1 (by simp [n])).symm |>.trans
      ((ordered_knuth he 0 bs.reverse).trans (H.trans ((ordered_cut _ n 0 bs).1 (by simp [n]))))
  · exact ((ordered_cut _ n n ts).2 le_rfl).symm.trans (hh ▸ (ordered_cut _ n n ts).2 le_rfl)

theorem straight_reverse_prefix (m : ℕ) (l bs ts : List ℕ) (hn : bs.sum ≤ m) :
    straightContent m l (bs.reverse++ts) = straightContent m l (bs++ts) := by
  unfold straightContent
  rw [← Equiv.sum_comp (prefixEvacuation (l := l) bs.sum hn)
    (fun P => if OrderedContent (reading P.val) 0 (bs.reverse++ts) then (1 : ℂ) else 0)]
  simp only [prefixEvacuation_content]

end KRRect

namespace KRRect

open OMA.S_arxiv_2510_24490
open scoped Classical

private theorem straight_swap (n : ℕ) (l p t : List ℕ) (a b : ℕ) (hn : p.sum+a+b ≤ n) :
    straightContent n l (p++a::b::t) = straightContent n l (p++b::a::t) := by
  have H (x y : ℕ) (h : p.sum+x+y ≤ n) :
      straightContent n l (y::x::(p.reverse++t)) = straightContent n l (p++x::y::t) := by
    simpa [List.append_assoc] using straight_reverse_prefix n l (p++[x,y]) t (by simp; omega)
  have he := straight_reverse_prefix n l [a,b] (p.reverse++t) (by simp; omega)
  exact (H a b hn).symm.trans (he.trans (H b a (by omega)))

theorem straight_content_symmetric (n : ℕ) (l : List ℕ) {bs ts : List ℕ} (h : bs.Perm ts)
    (hn : bs.sum ≤ n) : straightContent n l bs = straightContent n l ts := by
  suffices hh : ∀ p t : List ℕ, p.sum+bs.sum+t.sum ≤ n →
      straightContent n l (p++bs++t) = straightContent n l (p++ts++t) by
    simpa using hh [] [] (by simpa using hn)
  clear hn
  induction h with
  | nil => simp
  | cons a h ih =>
    intro p t hsum
    simpa [List.append_assoc] using ih (p++[a]) t (by simpa [Nat.add_assoc] using hsum)
  | swap a b u =>
    intro p t hsum
    simpa [List.append_assoc] using straight_swap n l p (u++t) b a (by simp at hsum; omega)
  | trans h _ ih ih' =>
    intro p t hsum
    exact (ih p t hsum).trans (ih' p t (by rwa [← h.sum_eq]))

/-- Any equality between the straight tableau content counts transfers to
the energy-weighted rectangle tuple counts by grouping recording chains. -/
theorem content_of_straight {n c r s : ℕ} (hs : 0 < s) (q : ℂ) (bs ts : List ℕ)
    (h : ∀ l, straightContent n l bs = straightContent n l ts) :
    contentCharacter n c (r,s) q bs = contentCharacter n c (r,s) q ts := by
  let g (T : StandardTuple n c (r,s)) := recordingChain (tupleWord T.val)
  let D := Finset.univ.image g
  let w (a : List ℕ) (T : StandardTuple n c (r,s)) : ℂ :=
    if OrderedContent (tupleWord T.val) 0 a then q^singleBlockEnergy T.val else 0
  have H (a) : (∑ C ∈ D, ∑ T ∈ Finset.univ.filter (fun T => g T = C), w a T) =
      contentCharacter n c (r,s) q a :=
    Finset.sum_fiberwise_of_maps_to (fun T hT => Finset.mem_image_of_mem g hT) _
  rw [← H bs,← H ts]
  apply Finset.sum_congr rfl
  intro C hC
  obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp hC
  have hc (a) : (∑ T ∈ Finset.univ.filter (fun T => g T = g A), w a T) =
      q^singleBlockEnergy A.val * straightContent n ((insertWord [] (tupleWord A.val)).map List.length) a := by
    refine Eq.trans ?_ (recording_class_sum A hs q a)
    exact Finset.sum_subtype _ (fun T => by simp [g]) _
  rw [hc,hc,h]

theorem content_symmetric {n c r s : ℕ} (hs : 0 < s) (q : ℂ) {bs ts : List ℕ}
    (h : bs.Perm ts) (hn : bs.sum ≤ n) :
    contentCharacter n c (r,s) q bs = contentCharacter n c (r,s) q ts :=
  content_of_straight hs q _ _ (fun l => straight_content_symmetric n l h hn)

theorem content_divisible_support {n c r s : ℕ} (bs : List ℕ) (ht : bs.sum = n+1)
    (q : ℂ) (hq : IsPrimitiveRoot q (c+1)) {k : ℕ} (hk : k ∈ bs) (hd : ¬ (c+1) ∣ k) :
    contentCharacter (n+1) (c+1) (r+1,s+1) q bs = 0 := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hk
  let t := u++v
  have hp : (u++k::v).Perm (k::t) := List.perm_middle
  have hq' : (k::t).Perm (t++[k]) := List.perm_append_comm (l₁ := [k]) (l₂ := t)
  have hsum : t.sum+k = n+1 := by simp [t] at *; omega
  rw [content_symmetric (Nat.zero_lt_succ s) q (hp.trans hq') ht.le]
  exact content_vanish_of_rotation t k hsum q hq hd (content_symmetric (Nat.zero_lt_succ s) q hq' (by simp; omega))

theorem content_width_bound {n c r s : ℕ} (hs : 0 < s) (bs : List ℕ) (ht : bs.sum = n)
    (q : ℂ) {k : ℕ} (hk : k ∈ bs) (hd : c*s < k) :
    contentCharacter n c (r+1,s) q bs = 0 := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hk
  let t := u++v
  have hp : (u++k::v).Perm (t++[k]) := List.perm_middle.trans (List.perm_append_comm (l₁ := [k]) (l₂ := t))
  have hsum : t.sum+k = n := by simp [t] at *; omega
  rw [content_symmetric hs q hp ht.le,contentCharacter]
  apply Finset.sum_eq_zero
  intro T _
  apply if_neg
  intro h
  have H := ((ordered_append _ _ _ _).mp h).2.1
  let w := tupleWord T.val
  have how : intervalWord t.sum (t.sum+k) w = largeWord t.sum w := by
    apply List.filter_congr
    intro a ha
    have hh := List.mem_range.mp (T.prop.2.mem_iff.mp ha)
    simp [hsum,hh]
  change (intervalWord (0+t.sum) (0+t.sum+k) w).Pairwise (· ≤ ·) at H
  simp only [Nat.zero_add,how] at H
  have hlen : (low t.sum w).length = t.sum := by
    have he := (T.prop.2.filter (fun a => decide (a < t.sum))).length_eq
    change (low t.sum w).length = (low t.sum (List.range n)).length at he
    simpa only [low_range (by omega : t.sum ≤ n),List.length_range] using he
  have hlw : w.length = n := by simpa using T.prop.2.length_eq
  have hh := (List.filter_append_perm (fun x => decide (x < t.sum)) w).length_eq
  have hn : (fun a : ℕ => !decide (a < t.sum)) = (fun a => decide (t.sum ≤ a)) := by
    funext a
    by_cases h : a < t.sum <;> simp [h]
    omega
  rw [List.length_append,hn] at hh
  change (low t.sum w).length + (largeWord t.sum w).length = w.length at hh
  let f (i : Fin c) := largeWord t.sum (rowWord (T.val i))
  have he : largeWord t.sum w = (List.finRange c).flatMap f := List.filter_flatMap
  rw [he] at H hh
  have haux (l : List (Fin c)) : (l.flatMap f).length ≤ l.length*s := by
    induction l with
    | nil => simp
    | cons j l ih =>
      have hb := largest_plateau_bound (T.val j) (T.prop.1 j) t.sum
        ((List.pairwise_flatMap.mp H).1 j (List.mem_finRange j))
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      change (f j).length ≤ s at hb
      omega
  have hle := haux (List.finRange c)
  simp only [List.length_finRange] at hle
  omega

end KRRect

namespace KRRect

open OMA.S_arxiv_2510_24490

private def addedRow (a : ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | u::us => match (bump a u).2 with
    | none => 0
    | some b => addedRow b us + 1

private theorem shape_empty (k : ℕ) : shapeRow [] k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

private theorem insert_width (a : ℕ) (T : List (List ℕ)) (k : ℕ) :
    shapeRow (rowInsert a T) k = shapeRow T k + (if k = addedRow a T then 1 else 0) := by
  induction T generalizing a k with
  | nil => cases k <;> simp [rowInsert,addedRow,shapeRow,shape_empty]
  | cons u us ih =>
    obtain ⟨v,o,he⟩ : ∃ v o, bump a u = (v,o) := ⟨_,_,rfl⟩
    have hh := bump_size a u
    rw [he] at hh
    cases k <;> cases o <;> simp_all [rowInsert,addedRow,shapeRow]

private theorem lower_added {a b : ℕ} (T : List (List ℕ)) (ht : Tableau T) (h : b < a) :
    addedRow a T < addedRow b (rowInsert a T) := by
  induction T generalizing a b with
  | nil => simp [addedRow,rowInsert,bump,h]
  | cons u us ih =>
    obtain ⟨v,o,he⟩ : ∃ v o, bump a u = (v,o) := ⟨_,_,rfl⟩
    have hs := bump_sorted a u ht.2.1
    have hm := (bump_members a u).1
    rw [he] at hs hm
    obtain ⟨y,hy,hya⟩ := bump_min b v hs hm h
    have hh : (bump b v).2 = some y := hy
    cases o with
    | none => simp [rowInsert,he,addedRow,hh]
    | some x =>
      have hx := ((bump_bounds a u).2 x (by simp [he])).1
      simpa only [rowInsert,he,addedRow,hh,Nat.succ_lt_succ_iff] using ih ht.2.2.2 (hya.trans_lt hx)

private theorem decreasing_bound (a : ℕ) (w : List ℕ) (h : (a::w).Pairwise (· > ·))
    (T : List (List ℕ)) (ht : Tableau T) (k : ℕ) :
    shapeRow (insertWord T (a::w)) k ≤ shapeRow T k + (if addedRow a T ≤ k then 1 else 0) := by
  induction w generalizing a T with
  | nil =>
    change shapeRow (rowInsert a T) k ≤ _
    rw [insert_width]
    split_ifs <;> omega
  | cons b w ih =>
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp h
    have hh := ih b hb (rowInsert a T) (tableau_insert a T ht)
    have hl := lower_added T ht (ha b (by simp))
    rw [insert_width] at hh
    change shapeRow (insertWord (rowInsert a T) (b::w)) k ≤ _
    split_ifs at * <;> omega

/-- A strictly decreasing inserted word adds at most one cell in each row. -/
theorem decreasing_vertical_strip (w : List ℕ) (hs : w.Pairwise (· > ·)) (T : List (List ℕ))
    (ht : Tableau T) (k : ℕ) : shapeRow (insertWord T w) k ≤ shapeRow T k + 1 := by
  cases w with
  | nil => exact Nat.le_succ _
  | cons a w =>
    have hh := decreasing_bound a w hs T ht k
    split at hh <;> omega

private theorem insert_tableau_from (T : List (List ℕ)) (ht : Tableau T) (w : List ℕ) :
    Tableau (insertWord T w) := by
  induction w generalizing T with
  | nil => exact ht
  | cons a w ih => exact ih _ (tableau_insert a T ht)

private theorem column_bound {v : ℕ} {S : Rectangle} (B : Filling v S) (hB : IsSemistandard B)
    (T : List (List ℕ)) (ht : Tableau T) (k : ℕ) :
    shapeRow (insertWord T (columnWord B)) k ≤ shapeRow T k + S.2 := by
  suffices hh : ∀ l : List (Fin S.2), ∀ U, Tableau U →
      shapeRow (insertWord U (l.flatMap (fun j => (rectColumn B j).reverse))) k ≤ shapeRow U k+l.length by
    simpa [columnWord] using hh (List.finRange _) T ht
  intro l
  induction l with
  | nil => intro U _; rfl
  | cons j l ih =>
    intro U hU
    have hc : ((rectColumn B j).reverse).Pairwise (· > ·) := List.pairwise_reverse.mpr
      (List.pairwise_ofFn.mpr fun _ _ h => hB.2 _ _ j h)
    have hh := decreasing_vertical_strip _ hc U hU k
    have hl := ih _ (insert_tableau_from U hU (rectColumn B j).reverse)
    simp only [List.flatMap_cons,insertWord,List.foldl_append,List.length_cons] at hl ⊢
    unfold insertWord at hh
    omega

/-- Below the original rectangle every row has at most its width. -/
theorem southeast_bound {v r s : ℕ} (A B : Filling v (r,s)) (hA : IsSemistandard A)
    (hB : IsSemistandard B) (hs : 0 < s) {k : ℕ} (hk : r ≤ k) :
    shapeRow (insertWord [] (rowWord A ++ rowWord B)) k ≤ s := by
  have he := ((knuth_iff_insertion _ _).mpr (columnWord_insertion _ hB hs)).context (rowWord A) []
  simp only [List.append_nil] at he
  rw [← he.inserts,show insertWord [] (rowWord A ++ columnWord B) = insertWord (insertWord [] (rowWord A)) (columnWord B)
    from List.foldl_append]
  have hh := column_bound B hB _ (insertion_tableau (rowWord A)) k
  have h0 : shapeRow (insertWord [] (rowWord A)) k = 0 := by
    rw [shape_lookup,rowWord_inserts _ hA hs,List.getElem?_eq_none (by simpa using hk)]
    rfl
  simpa only [h0,Nat.zero_add] using hh

def transposeFilling {v r s : ℕ} (T : Filling v (r,s)) : Filling v (s,r) := fun i j => T j i

theorem transpose_semistandard {v r s : ℕ} (T : Filling v (r,s)) (ht : IsSemistandard T)
    (hn : (rowWord T).Nodup) : IsSemistandard (transposeFilling T) := by
  constructor
  · intro j i k hik
    exact (show StrictMono (fun a => T a j) from fun _ _ h => ht.2 _ _ _ h).monotone hik
  · intro i j k hij
    apply lt_of_le_of_ne (ht.1 k i j hij.le)
    have h := (List.pairwise_flatMap.mp hn).1 k (by simp)
    intro he
    exact List.pairwise_iff_getElem.mp (List.pairwise_map.mp h) i.val j.val
      (by simp) (by simp) hij (by simpa using congrArg Fin.val he)

private theorem transpose_word {v r s : ℕ} (T : Filling v (r,s)) :
    rowWord (transposeFilling T) = (columnWord T).reverse := by
  simp [rowWord,transposeFilling,columnWord,rectColumn,List.reverse_flatMap,List.ofFn_eq_map,Function.comp_def]

theorem transpose_pair_insertion {v r s : ℕ} (A B : Filling v (r,s))
    (hA : IsSemistandard A) (hB : IsSemistandard B) (hs : 0 < s) (hn : (rowWord A ++ rowWord B).Nodup) :
    insertWord [] (rowWord (transposeFilling B) ++ rowWord (transposeFilling A)) =
      transposeRows (insertWord [] (rowWord A ++ rowWord B)) := by
  have H := (((knuth_iff_insertion _ _).mpr (columnWord_insertion A hA hs)).symm.context [] (rowWord B)).trans
    (by simpa only [List.append_nil,List.nil_append] using
      (((knuth_iff_insertion _ _).mpr (columnWord_insertion B hB hs)).symm.context (columnWord A) []))
  have hr := (H.reverse hn).inserts
  rw [← reversal_insertion _ hn,transpose_word,transpose_word,← List.reverse_append]
  exact hr.symm

private def lowerArea (s : ℕ) (T : List (List ℕ)) := ((T.map List.length).drop s).sum

private theorem added_area (s : ℕ) (T : List (List ℕ)) (u : List ℕ) :
    lowerArea s (addColumn T u) = lowerArea s T + (u.length-s) := by
  induction u generalizing s T with
  | nil => simp [addColumn]
  | cons a u ih =>
    cases s with
    | zero =>
      have hh := ih 0 T.tail
      cases T <;> simp [lowerArea,addColumn] at hh ⊢ <;> omega
    | succ s =>
      have hh := ih s T.tail
      cases T <;> simpa [lowerArea,addColumn] using hh

private theorem transpose_area (s : ℕ) (T : List (List ℕ)) :
    lowerArea s (transposeRows T) = (T.map (fun u => u.length-s)).sum := by
  suffices hh : ∀ U, lowerArea s (T.foldl addColumn U) =
      lowerArea s U + (T.map (fun u => u.length-s)).sum by simpa [transposeRows,lowerArea] using hh []
  induction T with
  | nil => simp
  | cons u us ih => intro U; simp [ih,added_area,Nat.add_assoc]

private theorem split_area (r s : ℕ) (hs : 0 < s) (T : List (List ℕ))
    (ht : ∀ i < r, s ≤ shapeRow T i) (hb : ∀ i, r ≤ i → shapeRow T i ≤ s) :
    lowerArea r T + (T.map (fun u => u.length-s)).sum + r*s = (T.map List.length).sum := by
  induction T generalizing r with
  | nil =>
    have hh := ht 0
    simp [shapeRow] at hh
    have hr : r = 0 := by omega
    simp [hr,lowerArea]
  | cons u us ih =>
    cases r with
    | zero =>
      have h := ih 0 (by simp) (fun i _ => hb (i+1) (by omega))
      have h0 := hb 0 (by omega)
      change u.length ≤ s at h0
      simp [lowerArea,Nat.sub_eq_zero_of_le h0] at h ⊢
      omega
    | succ r =>
      have h := ih r (fun i hi => ht (i+1) (by omega)) (fun i hi => hb (i+1) (by omega))
      have h0 := ht 0 (Nat.zero_lt_succ r)
      change s ≤ u.length at h0
      simp only [lowerArea,List.map_cons,List.drop_succ_cons,List.sum_cons,Nat.succ_mul] at h ⊢
      omega

private theorem read_size (T : List (List ℕ)) : (reading T).length = (T.map List.length).sum := by
  induction T with
  | nil => rfl
  | cons r rs ih => simp [reading,ih,Nat.add_comm]

/-- Transposition and reversing the factor order complement the two-factor
charge to the area of one rectangle. -/
theorem transpose_pair_charge {v r s : ℕ} (A B : Filling v (r,s))
    (hA : IsSemistandard A) (hB : IsSemistandard B) (hs : 0 < s)
    (hn : (rowWord A ++ rowWord B).Nodup) :
    localCharge s (rowWord (transposeFilling B)) (rowWord (transposeFilling A)) +
      localCharge r (rowWord A) (rowWord B) = r*s := by
  let T := insertWord [] (rowWord A ++ rowWord B)
  have ht (i) (hi : i < r) : s ≤ shapeRow T i := by
    have hh := shape_grows _ (insertion_tableau (rowWord A)) (rowWord B) i
    have he : shapeRow (insertWord [] (rowWord A)) i = s := by
      rw [shape_lookup,rowWord_inserts _ hA hs]
      simp [List.getElem?_map,List.getElem?_eq_getElem (by simpa using hi : i < (List.finRange r).length)]
    rw [he] at hh
    exact (show T = insertWord (insertWord [] (rowWord A)) (rowWord B) from List.foldl_append).symm ▸ hh
  have H := split_area r s hs T ht (fun _ hi => southeast_bound A B hA hB hs hi)
  have hw := (reading_insertion_perm (rowWord A ++ rowWord B)).length_eq
  rw [read_size] at hw
  change (T.map List.length).sum = _ at hw
  simp only [List.length_append] at hw
  have he (D : Filling v (r,s)) : (rowWord D).length = r*s := by simp [rowWord,List.length_flatMap,List.sum_replicate]
  rw [he,he] at hw
  rw [← belowCells_charge,← belowCells_charge]
  change lowerArea s (insertWord [] _) + lowerArea r T = _
  rw [transpose_pair_insertion A B hA hB hs hn,transpose_area]
  change (T.map (fun u => u.length-s)).sum + lowerArea r T = _
  omega

def starFillings {v c r s : ℕ} (T : Fin c → Filling v (r,s)) : Fin c → Filling v (s,r) :=
  fun i => transposeFilling (T i.rev)

theorem star_word {v c r s : ℕ} (T : StandardTuple v c (r,s)) (hs : 0 < s) :
    KnuthEq (tupleWord (starFillings T.val)) (tupleWord T.val).reverse := by
  let f (i : Fin c) := rowWord (transposeFilling (T.val i))
  have h (i : Fin c) : KnuthEq (f i) (rowWord (T.val i)).reverse := by
    have H := (knuth_iff_insertion _ _).mpr (columnWord_insertion _ (T.prop.1 i) hs)
    rw [show f i = (columnWord (T.val i)).reverse from transpose_word _]
    exact H.reverse (H.perm.nodup_iff.mpr (tuple_factor_nodup T i))
  have H (l : List (Fin c)) : KnuthEq (l.reverse.flatMap f) ((l.flatMap (fun i => rowWord (T.val i))).reverse) := by
    induction l with
    | nil => exact .refl []
    | cons j l ih =>
      rw [List.reverse_cons,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        List.flatMap_cons,List.reverse_append]
      exact (ih.context [] (f j)).trans (by simpa only [List.append_nil,List.nil_append] using (h j).context _ [])
  simpa only [tupleWord,starFillings,List.finRange_reverse,List.flatMap_map,Function.comp_def,f] using H (List.finRange c)

def starTuple {v c r s : ℕ} (hs : 0 < s) (T : StandardTuple v c (r,s)) : StandardTuple v c (s,r) :=
  ⟨starFillings T.val,fun i => transpose_semistandard (T.val i.rev) (T.prop.1 _) (tuple_factor_nodup T _),
    (star_word T hs).perm.trans ((List.reverse_perm _).trans T.prop.2)⟩

def transposeEquiv {v c r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    StandardTuple v c (r,s) ≃ StandardTuple v c (s,r) where
  toFun := starTuple hs
  invFun := starTuple hr
  left_inv T := Subtype.ext (by funext i j k; simp [starTuple,starFillings,transposeFilling])
  right_inv T := Subtype.ext (by funext i j k; simp [starTuple,starFillings,transposeFilling])

private theorem sum_triangular (c : ℕ) : (∑ i : Fin c, (i.val+1)) = (c+1).choose 2 := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Fin.sum_univ_castSucc]
    rw [Nat.choose_succ_succ (c+1) 1]
    simp only [Fin.val_castSucc,Fin.val_last,ih,Nat.choose_one_right]
    exact Nat.add_comm _ _

theorem transpose_energy {v c r s : ℕ} (T : StandardTuple v (c+1) (r,s)) (hs : 0 < s) :
    Nat.ModEq (c+1) (singleBlockEnergy (starTuple hs T).val) (r*s*(c+1).choose 2 + singleBlockEnergy T.val) := by
  let h (i : Fin c) := localCharge r (rowWord (T.val i.castSucc)) (rowWord (T.val i.succ))
  let g (i : Fin c) := localCharge s (rowWord ((starTuple hs T).val i.castSucc)) (rowWord ((starTuple hs T).val i.succ))
  have he (i : Fin c) : g i.rev + h i = r*s := by
    simpa [g,h,starTuple,starFillings,Fin.rev_castSucc,Fin.rev_succ] using transpose_pair_charge
      (T.val i.castSucc) (T.val i.succ) (T.prop.1 _) (T.prop.1 _) hs (tuple_pair_nodup T i.castSucc_lt_succ)
  have he' (i : Fin c) : (i.rev.val+1)*g i.rev + (c+1)*h i =
      r*s*(i.rev.val+1) + (i.val+1)*h i := by
    have hi : i.rev.val+1+(i.val+1) = c+1 := by simp [Fin.val_rev]; omega
    rw [← hi,← he i]
    ring
  have H := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => he' i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at H
  have revSum (f : Fin c → ℕ) : (∑ i : Fin c, f i.rev) = ∑ i, f i := Equiv.sum_comp Fin.revPerm f
  rw [← Finset.sum_add_distrib,revSum (fun i => (i.val+1)*g i),revSum (fun i => i.val+1),sum_triangular] at H
  rw [energy_as_sum,energy_as_sum]
  change Nat.ModEq (c+1) (∑ i : Fin c, (i.val+1)*g i) (r*s*(c+1).choose 2 + ∑ i : Fin c, (i.val+1)*h i)
  rw [← H]
  simp [Nat.ModEq,Nat.add_mul_mod_self_left]

end KRRect

namespace KRRect

open scoped Classical

/-- On monomial coefficients, complementing fundamental descent sets merges
adjacent parts, with the sign determined by the number of missing cuts. -/
noncomputable def cutOmega {α : Type*} [Fintype α] (f : Finset α → ℂ) (K : Finset α) : ℂ :=
  ∑ I : Finset α, if K ⊆ I then (-1 : ℂ)^(Fintype.card α-I.card)*f I else 0

private theorem supersets_cancel {α : Type*} [Fintype α] (M : Finset α) :
    (∑ I ∈ Finset.univ.filter (fun I : Finset α => M ⊆ I), (-1 : ℂ)^(Fintype.card α-I.card)) =
      if M = Finset.univ then 1 else 0 := by
  let t := Finset.univ \ M
  have H : (∑ I ∈ Finset.univ.filter (fun I : Finset α => M ⊆ I), (-1 : ℂ)^(Fintype.card α-I.card)) =
      ∑ J ∈ t.powerset, (-1 : ℂ)^J.card := by
    apply Finset.sum_nbij' (fun I => Finset.univ \ I) (fun J => Finset.univ \ J)
    · intro I hI
      obtain ⟨_,hM⟩ := Finset.mem_filter.mp hI
      apply Finset.mem_powerset.mpr
      exact Finset.sdiff_subset_sdiff (by rfl) hM
    · intro J hJ
      have hh := Finset.mem_powerset.mp hJ
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => (Finset.mem_sdiff.mp (hh h)).2 hx⟩
    · intro I _
      exact Finset.sdiff_sdiff_eq_self (Finset.subset_univ I)
    · intro J _
      exact Finset.sdiff_sdiff_eq_self (Finset.subset_univ J)
    · intro I _
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I),Finset.card_univ]
  rw [H]
  have hi := Finset.sum_powerset_neg_one_pow_card (x := t)
  have ht : t = ∅ ↔ M = Finset.univ := by simp [t]
  by_cases hm : M = Finset.univ
  · rw [if_pos hm]
    rw [if_pos (ht.mpr hm)] at hi
    exact_mod_cast hi
  · rw [if_neg hm]
    rw [if_neg (mt ht.mp hm)] at hi
    exact_mod_cast hi

theorem cutOmega_fundamental {α : Type*} [Fintype α] (D K : Finset α) :
    cutOmega (fun I => if D ⊆ I then 1 else 0) K = if Finset.univ \ D ⊆ K then 1 else 0 := by
  unfold cutOmega
  have H (I : Finset α) :
      (if K ⊆ I then (-1 : ℂ)^(Fintype.card α-I.card)*(if D ⊆ I then 1 else 0) else 0) =
      if K ∪ D ⊆ I then (-1 : ℂ)^(Fintype.card α-I.card) else 0 := by
    by_cases h : K ⊆ I <;> by_cases h' : D ⊆ I <;> simp [h,h',Finset.union_subset_iff]
  simp_rw [H]
  rw [← Finset.sum_filter,supersets_cancel]
  congr 1
  apply propext
  constructor
  · intro h a ha
    have hh : a ∈ K ∪ D := h ▸ Finset.mem_univ _
    exact (Finset.mem_union.mp hh).resolve_right (Finset.mem_sdiff.mp ha).2
  · intro hh
    apply Finset.eq_univ_of_forall
    intro x
    by_cases h : x ∈ D
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (hh (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩))

/-- Push a coefficient table along an injective relabeling of cut positions.
For power substitution a cut after i letters moves to the cut after c*i. -/
noncomputable def embedCuts {α β : Type*} [Fintype α] (e : α ↪ β) (f : Finset α → ℂ) (K : Finset β) :=
  ∑ I : Finset α, if I.map e = K then f I else 0

theorem cutOmega_embed {α β : Type*} [Fintype α] [Fintype β] (e : α ↪ β)
    (f : Finset α → ℂ) (K : Finset β) :
    cutOmega (embedCuts e f) K =
      (-1 : ℂ)^(Fintype.card β-Fintype.card α)*embedCuts e (cutOmega f) K := by
  have hab := Fintype.card_le_of_injective e e.injective
  let sign := (-1 : ℂ)^(Fintype.card β-Fintype.card α)
  have entry (I : Finset α) : (-1 : ℂ)^(Fintype.card β-I.card) =
      sign*(-1 : ℂ)^(Fintype.card α-I.card) := by
    have hi := Finset.card_le_univ I
    rw [← pow_add]
    congr 1
    omega
  have H : cutOmega (embedCuts e f) K =
      ∑ I : Finset α, if K ⊆ I.map e then (-1 : ℂ)^(Fintype.card β-I.card)*f I else 0 := by
    unfold cutOmega embedCuts
    simp_rw [Finset.mul_sum,mul_ite,mul_zero,Finset.ite_sum_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro I _
    have hh (J : Finset β) :
        (if K ⊆ J then if I.map e = J then (-1 : ℂ)^(Fintype.card β-J.card)*f I else 0 else 0) =
        if I.map e = J then (if K ⊆ J then (-1 : ℂ)^(Fintype.card β-J.card)*f I else 0) else 0 := by
      split_ifs <;> rfl
    simp_rw [hh]
    simp
  rw [H]
  by_cases hk : ∃ J : Finset α, J.map e = K
  · obtain ⟨J,rfl⟩ := hk
    simp only [embedCuts,Finset.map_inj,Finset.sum_ite_eq',Finset.mem_univ,if_true,
      Finset.map_subset_map,cutOmega,Finset.mul_sum,mul_ite,mul_zero,entry,mul_assoc,sign]
  · have hh (I : Finset α) : ¬ K ⊆ I.map e := by
      intro h
      apply hk
      refine ⟨I.filter (fun a => e a ∈ K),?_⟩
      ext b
      simp only [Finset.mem_map,Finset.mem_filter]
      constructor
      · rintro ⟨a,⟨_,ha⟩,rfl⟩
        exact ha
      · intro hb
        obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp (h hb)
        exact ⟨a,⟨ha,hb⟩,rfl⟩
    push Not at hk
    simp [hh,embedCuts,hk]

theorem primitive_triangular_sign (c d : ℕ) (hc : 0 < c) (q : ℂ) (hq : IsPrimitiveRoot q c) :
    q^(d*c.choose 2) = (-1 : ℂ)^((c-1)*d) := by
  suffices hh : q^(c.choose 2) = (-1 : ℂ)^(c-1) by rw [Nat.mul_comm d,pow_mul,hh,← pow_mul]
  rcases Nat.even_or_odd c with ⟨k,hk⟩ | ⟨k,hk⟩
  · have hpos : 0 < k := by omega
    have hpow : (q^k)^2 = 1 := by rw [← pow_mul,show k*2 = c by omega,hq.pow_eq_one]
    have hneg : q^k = -1 := (sq_eq_one_iff.mp hpow).resolve_left (fun h => by
      have hd := hq.dvd_of_pow_eq_one k h
      have hh := Nat.le_of_dvd hpos hd
      omega)
    have hchoose : c.choose 2 = k*(c-1) := by
      rw [Nat.choose_two_right,show c*(c-1) = k*(c-1)*2 by rw [hk]; ring,Nat.mul_div_cancel]
      decide
    rw [hchoose,pow_mul,hneg]
  · have hchoose : c.choose 2 = c*k := by
      rw [Nat.choose_two_right,show c*(c-1) = c*k*2 by rw [show c-1=k*2 by omega]; ring,Nat.mul_div_cancel]
      decide
    rw [hchoose,pow_mul,hq.pow_eq_one,one_pow,show c-1=2*k by omega,pow_mul]
    norm_num

/-- A diagram of area r*s inside an r by s rectangle fills every cell. -/
theorem shape_fills_rectangle (r s : ℕ) (hs : 0 < s) (l : List ℕ)
    (hlen : l.length ≤ r) (hw : ∀ a ∈ l, a ≤ s) (ha : l.sum = r*s) :
    l = List.replicate r s := by
  have bound (u : List ℕ) (h : ∀ a ∈ u, a ≤ s) : u.sum ≤ u.length*s := by
    induction u with
    | nil => simp
    | cons a u ih =>
      have hh := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
      have h₁ := h a (by simp)
      omega
  induction r generalizing l with
  | zero => simpa using hlen
  | succ r ih =>
    cases l with
    | nil =>
      have h := Nat.mul_pos (Nat.zero_lt_succ r) hs
      exact False.elim (h.ne' ha.symm)
    | cons a l =>
      have hl : l.length ≤ r := by simpa using hlen
      have hh : ∀ b ∈ l, b ≤ s := fun b hb => hw b (List.mem_cons_of_mem _ hb)
      have H := (bound l hh).trans (Nat.mul_le_mul_right s hl)
      have h₁ := hw a (by simp)
      simp only [List.sum_cons,Nat.succ_mul] at ha
      rw [show a=s by omega,ih l hl hh (by omega),List.replicate_succ]

end KRRect

namespace KRRect

open OMA.S_arxiv_2510_24490
open scoped Classical

/-- Cut i separates ranks i and i+1. A descent forces a cut there. -/
noncomputable def descentCuts (n : ℕ) (w : List ℕ) : Finset (Fin (n-1)) :=
  Finset.univ.filter fun i => ¬ (intervalWord i.val (i.val+2) w).Pairwise (· ≤ ·)

theorem descentCuts_knuth (n : ℕ) {u v : List ℕ} (h : KnuthEq u v) : descentCuts n u = descentCuts n v := by
  ext i
  simp only [descentCuts,Finset.mem_filter,Finset.mem_univ,true_and]
  exact not_congr (((knuth_iff_insertion _ _).mpr (interval_insertion h.inserts ..)).sorted)

theorem descentCuts_reverse {n : ℕ} {w : List ℕ} (hw : w.Perm (List.range n)) :
    descentCuts n w.reverse = Finset.univ \ descentCuts n w := by
  ext i
  have hi := i.isLt
  have hp : (intervalWord i.val (i.val+2) w).Perm [i.val,i.val+1] := by
    apply (List.perm_ext_iff_of_nodup ((hw.nodup_iff.mpr List.nodup_range).filter _) (by simp)).mpr
    intro x
    simp only [List.mem_filter,decide_eq_true_eq,hw.mem_iff,List.mem_range,List.mem_cons,List.mem_nil_iff,
      or_false]
    omega
  have he : intervalWord i.val (i.val+2) w.reverse = (intervalWord i.val (i.val+2) w).reverse := List.filter_reverse
  simp only [descentCuts,Finset.mem_sdiff,Finset.mem_univ,Finset.mem_filter,true_and,not_not,he]
  rcases List.perm_pair.mp hp with h | h <;> simp [h]

noncomputable def cutTerm {α : Type*} (D I : Finset α) (w : ℂ) : ℂ :=
  if D ⊆ I then w else 0

noncomputable def tupleCutCharacter (n c : ℕ) (S : Rectangle) (q : ℂ) (K : Finset (Fin (n-1))) : ℂ :=
  ∑ T : StandardTuple n c S, cutTerm (descentCuts n (tupleWord T.val)) K (q^singleBlockEnergy T.val)

theorem omega_weighted {α γ : Type*} [Fintype α] [Fintype γ]
    (D : γ → Finset α) (w : γ → ℂ) (K : Finset α) :
    cutOmega (fun I => ∑ j, cutTerm (D j) I (w j)) K =
      ∑ j, if Finset.univ \ D j ⊆ K then w j else 0 := by
  unfold cutOmega cutTerm
  simp_rw [Finset.mul_sum,Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have H := congrArg (· * w j) (cutOmega_fundamental (D j) K)
  simpa only [cutOmega,Finset.sum_mul,ite_mul,mul_ite,mul_zero,zero_mul,one_mul,mul_one] using H

theorem transpose_cut_character {n c r s : ℕ} (hr : 0 < r) (hs : 0 < s) (q : ℂ) (hq : q^(c+1) = 1)
    (K : Finset (Fin (n-1))) :
    tupleCutCharacter n (c+1) (s,r) q K =
      q^(r*s*(c+1).choose 2)*cutOmega (tupleCutCharacter n (c+1) (r,s) q) K := by
  let D (T : StandardTuple n (c+1) (r,s)) := descentCuts n (tupleWord T.val)
  let w (T : StandardTuple n (c+1) (r,s)) := q^singleBlockEnergy T.val
  refine Eq.trans ?_ (congrArg (q^(r*s*(c+1).choose 2)*·) (omega_weighted D w K).symm)
  let f (T : StandardTuple n (c+1) (s,r)) : ℂ :=
    cutTerm (descentCuts n (tupleWord T.val)) K (q^singleBlockEnergy T.val)
  refine (Equiv.sum_comp (transposeEquiv (v := n) (c := c+1) hr hs) f).symm.trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  have he := pow_eq_pow_of_modEq (transpose_energy T hs) hq
  have hh := (descentCuts_knuth n (star_word T hs)).trans (descentCuts_reverse T.prop.2)
  dsimp only [f,cutTerm,D,w]
  split <;> split
  · exact he.trans (pow_add ..)
  · rename_i h₁ h₂
    exact False.elim (h₂ (fun i hi => h₁ (by
      change i ∈ descentCuts n (tupleWord (starFillings T.val))
      rw [hh]
      simpa only [Finset.mem_sdiff,Finset.mem_univ,true_and] using hi)))
  · rename_i h₁ h₂
    exact False.elim (h₁ (fun i hi => h₂ (by
      change i ∈ descentCuts n (tupleWord (starFillings T.val)) at hi
      rw [hh] at hi
      simpa only [Finset.mem_sdiff,Finset.mem_univ,true_and] using hi)))
  · exact (mul_zero _).symm

end KRRect

namespace KRRect

open OMA.S_arxiv_2510_24490
open scoped Classical

theorem interval_order_positions {n : ℕ} (p : Equiv.Perm (Fin n)) (a b : ℕ) (hb : b ≤ n) :
    (intervalWord a b (permWord p)).Pairwise (· ≤ ·) ↔
      StrictMonoOn (fun i : ℕ => (permWord p).idxOf i) (Set.Ico a b) := by
  simp only [intervalWord,permWord,List.pairwise_filter,List.pairwise_ofFn,decide_eq_true_eq]
  constructor
  · intro H i hi j hj hij
    let x : Fin n := ⟨i,hi.2.trans_le hb⟩
    let y : Fin n := ⟨j,hj.2.trans_le hb⟩
    change (List.ofFn (fun k => (p k).val)).idxOf x.val < (List.ofFn (fun k => (p k).val)).idxOf y.val
    rw [rank_idx,rank_idx]
    by_contra! h
    rcases h.eq_or_lt with he | he
    · have hxy : p.symm y = p.symm x := Fin.ext he
      exact hij.ne (congrArg Fin.val (p.symm.injective hxy).symm)
    · have hh := @H (p.symm y) (p.symm x) he (by simpa using hj) (by simpa using hi)
      exact hij.not_ge (by simpa [x,y] using hh)
  · intro H i j hij hi hj
    by_contra! he
    have hh := H hj hi he
    simp only [rank_idx,p.symm_apply_apply] at hh
    exact hij.not_gt hh

private theorem interval_pair_tests {n : ℕ} {w : List ℕ} (hw : w.Perm (List.range n))
    (a b : ℕ) (hb : b ≤ n) :
    (intervalWord a b w).Pairwise (· ≤ ·) ↔
      ∀ i, a ≤ i → i+1 < b → (intervalWord i (i+2) w).Pairwise (· ≤ ·) := by
  obtain ⟨p,rfl⟩ := permWord_of_perm hw
  rw [interval_order_positions p _ _ hb]
  constructor
  · intro H i hi hi'
    rw [interval_order_positions p _ _ (by omega)]
    exact H.mono (Set.Ico_subset_Ico hi (by omega))
  · intro H
    apply strictMonoOn_of_lt_succ Set.ordConnected_Ico
    intro i _ hi hi'
    change i+1 ∈ Set.Ico a b at hi'
    change (permWord p).idxOf i < (permWord p).idxOf (i+1)
    have h := (interval_order_positions p i (i+2) (by have hh : i+1 < b := hi'.2; omega)).mp
      (H i hi.1 hi'.2)
    exact h ⟨le_rfl,by omega⟩ ⟨by omega,by omega⟩ (Nat.lt_succ_self i)

private def IsBoundary (a : ℕ) (bs : List ℕ) (x : ℕ) :=
  ∃ i ≤ bs.length, a+(bs.take i).sum = x

private theorem boundary_cons (a b x : ℕ) (bs : List ℕ) :
    IsBoundary a (b::bs) x ↔ a = x ∨ IsBoundary (a+b) bs x := by
  constructor
  · rintro ⟨i,hi,h⟩
    cases i with
    | zero => exact Or.inl (by simpa using h)
    | succ i => exact Or.inr ⟨i,by simpa using hi,by simpa [Nat.add_assoc] using h⟩
  · rintro (rfl | ⟨i,hi,h⟩)
    · exact ⟨0,by omega,by simp⟩
    · exact ⟨i+1,by simpa using hi,by simpa [Nat.add_assoc] using h⟩

private theorem content_adjacent {n : ℕ} {w : List ℕ} (hw : w.Perm (List.range n))
    (bs : List ℕ) (a : ℕ) (hn : a+bs.sum ≤ n) :
    OrderedContent w a bs ↔ ∀ i, a ≤ i → i+1 < a+bs.sum →
      ¬ IsBoundary a bs (i+1) → (intervalWord i (i+2) w).Pairwise (· ≤ ·) := by
  induction bs generalizing a with
  | nil => simp [OrderedContent]; omega
  | cons b bs ih =>
    simp only [OrderedContent,List.sum_cons,← Nat.add_assoc] at hn ⊢
    rw [interval_pair_tests hw a (a+b) (by omega),ih _ hn]
    simp only [boundary_cons,not_or]
    constructor
    · rintro ⟨h,h'⟩ i hi hi' hcut
      by_cases h₁ : i+1 < a+b
      · exact h i hi h₁
      · have hb : i+1 ≠ a+b := fun he => hcut.2 ⟨0,by omega,by simp [he]⟩
        exact h' i (by omega) hi' hcut.2
    · intro H
      constructor
      · intro i hi hi'
        apply H i hi (by omega)
        refine ⟨by omega,?_⟩
        rintro ⟨k,_,he⟩
        omega
      · intro i hi hi' hcut
        exact H i (by omega) hi' ⟨by omega,hcut⟩

def compositionCuts (n : ℕ) : Composition n ≃ Finset (Fin (n-1)) :=
  (compositionEquiv n).trans (compositionAsSetEquiv n)

private theorem mem_compositionCuts {n : ℕ} (C : Composition n) (i : Fin (n-1)) :
    i ∈ compositionCuts n C ↔ IsBoundary 0 C.blocks (i.val+1) := by
  let t : Fin (n+1) := ⟨1+i.val,by have := i.isLt; omega⟩
  change i ∈ ({j : Fin (n-1) | (⟨1+j.val,by have := j.isLt; omega⟩ : Fin (n+1)) ∈ C.toCompositionAsSet.boundaries} : Set _).toFinset ↔ _
  rw [Set.mem_toFinset]
  change t ∈ C.toCompositionAsSet.boundaries ↔ _
  rw [C.toCompositionAsSet.mem_boundaries_iff_exists_blocks_sum_take_eq]
  simp only [Composition.toCompositionAsSet_blocks,Composition.toCompositionAsSet_boundaries,
    Composition.card_boundaries_eq_succ_length,Nat.lt_succ_iff,IsBoundary,Nat.zero_add]
  simp [t,Nat.add_comm,Composition.length]

theorem ordered_iff_descent_subset {n : ℕ} (C : Composition n) {w : List ℕ} (hw : w.Perm (List.range n)) :
    OrderedContent w 0 C.blocks ↔ descentCuts n w ⊆ compositionCuts n C := by
  have h := content_adjacent hw C.blocks 0 (by simp [C.blocks_sum])
  simp only [Nat.zero_le,Nat.zero_add,true_implies,C.blocks_sum] at h
  rw [h]
  constructor
  · intro H i hi
    by_contra hc
    have hh := H i.val (by have := i.isLt; omega) (mt (mem_compositionCuts C i).mpr hc)
    exact (Finset.mem_filter.mp hi).2 hh
  · intro H i hi hc
    by_contra hh
    let j : Fin (n-1) := ⟨i,by omega⟩
    exact hc ((mem_compositionCuts C j).mp (H (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)))

theorem content_cut_character {n c : ℕ} (S : Rectangle) (q : ℂ) (C : Composition n) :
    contentCharacter n c S q C.blocks = tupleCutCharacter n c S q (compositionCuts n C) := by
  apply Finset.sum_congr rfl
  intro T _
  have he := ordered_iff_descent_subset C T.prop.2
  rw [he]
  by_cases hh : descentCuts n (tupleWord T.val) ⊆ compositionCuts n C <;> simp [cutTerm,hh]

def dilateCut (c d : ℕ) (hc : 0 < c) : Fin (d-1) ↪ Fin (c*d-1) where
  toFun i := ⟨c*(i.val+1)-1,by
    have hh : c*(i.val+1) < c*d := Nat.mul_lt_mul_of_pos_left (show i.val+1 < d by have := i.isLt; omega) hc
    have hp := Nat.mul_pos hc (Nat.zero_lt_succ i.val)
    exact Nat.pred_lt_pred (by exact hp.ne') hh⟩
  inj' := by
    intro i j h
    have he := congrArg Fin.val h
    change c*(i.val+1)-1 = c*(j.val+1)-1 at he
    have hp := Nat.mul_pos hc (Nat.zero_lt_succ i.val)
    have hq := Nat.mul_pos hc (Nat.zero_lt_succ j.val)
    have hh := congrArg (· + 1) he
    change c*(i.val+1)-1+1 = c*(j.val+1)-1+1 at hh
    rw [Nat.sub_add_cancel hp,Nat.sub_add_cancel hq] at hh
    exact Fin.ext (Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hc hh))

private theorem sum_scale (c : ℕ) (u : List ℕ) : (u.map (c*·)).sum = c*u.sum := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih,Nat.mul_add]

def scaleComposition {d : ℕ} (c : ℕ) (hc : 0 < c) (P : Composition d) : Composition (c*d) where
  blocks := P.blocks.map (c*·)
  blocks_pos := by rintro x hx; obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx; exact Nat.mul_pos hc (P.blocks_pos hb)
  blocks_sum := by rw [sum_scale,P.blocks_sum]

theorem scale_cuts {d : ℕ} (c : ℕ) (hc : 0 < c) (P : Composition d) :
    compositionCuts _ (scaleComposition c hc P) = (compositionCuts d P).map (dilateCut c d hc) := by
  ext i
  rw [mem_compositionCuts,Finset.mem_map]
  constructor
  · rintro ⟨k,hk,h⟩
    simp only [scaleComposition,List.length_map,← List.map_take,sum_scale,Nat.zero_add] at hk h
    let x := (P.blocks.take k).sum
    have hx : c*x = i.val+1 := h
    have hpos : 0 < x := by by_contra! hz; simp [show x = 0 by omega] at hx
    have hlt : x < d := by
      by_contra! hle
      have hh := Nat.mul_le_mul_left c hle
      have := i.isLt
      omega
    let j : Fin (d-1) := ⟨x-1,by omega⟩
    refine ⟨j,(mem_compositionCuts _ _).mpr ⟨k,hk,?_⟩,Fin.ext ?_⟩
    · change 0+x = x-1+1
      omega
    · change c*(x-1+1)-1 = i.val
      rw [Nat.sub_add_cancel hpos,hx]
      omega
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨k,hk,h⟩ := (mem_compositionCuts _ _).mp hj
    refine ⟨k,by simpa [scaleComposition] using hk,?_⟩
    simp only [scaleComposition,← List.map_take,sum_scale,Nat.zero_add] at h ⊢
    rw [h]
    exact (Nat.sub_add_cancel (Nat.mul_pos hc (Nat.zero_lt_succ j.val))).symm

private theorem scale_of_dvd {c d : ℕ} (hc : 0 < c) (P : Composition (c*d)) (h : ∀ a ∈ P.blocks, c ∣ a) :
    ∃ B : Composition d, scaleComposition c hc B = P := by
  let bs := P.blocks.map (· / c)
  have he : bs.map (c*·) = P.blocks := by
    simp only [bs,List.map_map]
    conv_rhs => rw [← List.map_id P.blocks]
    exact List.map_inj_left.mpr fun a ha => Nat.mul_div_cancel' (h a ha)
  have hl := congrArg List.sum he
  rw [sum_scale,P.blocks_sum] at hl
  refine ⟨⟨bs,?_,Nat.eq_of_mul_eq_mul_left hc hl⟩,Composition.ext he⟩
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact Nat.div_pos (Nat.le_of_dvd (P.blocks_pos hb) (h b hb)) hc

theorem embedCuts_at {α β : Type*} [Fintype α] (e : α ↪ β) (f : Finset α → ℂ) (I : Finset α) :
    embedCuts e f (I.map e) = f I := by simp [embedCuts]

noncomputable def rescaledCharacter (c d : ℕ) (hc : 0 < c) (S : Rectangle) (q : ℂ)
    (I : Finset (Fin (d-1))) := tupleCutCharacter (c*d) c S q (I.map (dilateCut c d hc))

theorem rescale_cut_character (c d r s : ℕ) (hc : 0 < c) (hd : 0 < d) (hr : 0 < r) (hs : 0 < s)
    (q : ℂ) (hq : IsPrimitiveRoot q c) :
    tupleCutCharacter (c*d) c (r,s) q = embedCuts (dilateCut c d hc) (rescaledCharacter c d hc (r,s) q) := by
  funext K
  by_cases h : ∃ I : Finset (Fin (d-1)), I.map (dilateCut c d hc) = K
  · obtain ⟨I,rfl⟩ := h
    rw [embedCuts_at]
    rfl
  · have hz : ∀ I : Finset (Fin (d-1)), I.map (dilateCut c d hc) ≠ K := by simpa using h
    simp only [embedCuts,if_neg (hz _),Finset.sum_const_zero]
    let P := (compositionCuts (c*d)).symm K
    have he : compositionCuts _ P = K := Equiv.apply_symm_apply ..
    rw [← he,← content_cut_character]
    obtain ⟨k,hk,hk'⟩ : ∃ k ∈ P.blocks, ¬ c ∣ k := by
      by_contra! hh
      obtain ⟨B,hB⟩ := scale_of_dvd hc P hh
      exact h ⟨_,(scale_cuts c hc B).symm.trans (hB ▸ he)⟩
    have H {m c r s : ℕ} (hm : 0 < m) (hc : 0 < c) (hr : 0 < r) (hs : 0 < s) (P : Composition m)
        (q : ℂ) (hq : IsPrimitiveRoot q c) (k : ℕ) (hk : k ∈ P.blocks) (hdiv : ¬ c ∣ k) :
        contentCharacter m c (r,s) q P.blocks = 0 := by
      cases m <;> cases c <;> cases r <;> cases s <;> try omega
      exact content_divisible_support P.blocks P.blocks_sum q hq hk hdiv
    exact H (Nat.mul_pos hc hd) hc hr hs P q hq k hk hk'

/-- The rescaled character of the transposed rectangle is the cut involution
of the original rescaled character. -/
theorem rescaled_transpose (c r s : ℕ) (hc : 0 < c) (hr : 0 < r) (hs : 0 < s)
    (q : ℂ) (hq : IsPrimitiveRoot q c) :
    rescaledCharacter c (r*s) hc (s,r) q = cutOmega (rescaledCharacter c (r*s) hc (r,s) q) := by
  cases c with
  | zero => omega
  | succ c =>
    let d := r*s
    have hd : 0 < d := Nat.mul_pos hr hs
    let e := dilateCut (c+1) d hc
    let f := rescaledCharacter (c+1) d hc (r,s) q
    have hre := rescale_cut_character (c+1) d r s hc hd hr hs q hq
    have hsign := primitive_triangular_sign (c+1) d hc q hq
    have hdiff : Fintype.card (Fin ((c+1)*d-1)) - Fintype.card (Fin (d-1)) = c*d := by
      simp only [Fintype.card_fin,Nat.succ_mul]
      omega
    funext I
    have H := transpose_cut_character (n := (c+1)*d) hr hs q hq.pow_eq_one (I.map e)
    change tupleCutCharacter ((c+1)*d) (c+1) (s,r) q (I.map e) = cutOmega f I
    rw [H,hre,cutOmega_embed,embedCuts_at,hsign,hdiff]
    simp only [Nat.add_sub_cancel]
    rw [← mul_assoc,← mul_pow]
    simp [f]

end KRRect

namespace KRRect

open OMA.S_arxiv_2510_24490
open scoped Classical

private theorem smaller_above {r s : List ℕ} (h : Above r s) : ∀ a ∈ s, ∃ b ∈ r, b < a := by
  induction h with
  | nil => simp
  | @cons x y r s h _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨x,by simp,h⟩
    · obtain ⟨b,hb,hb'⟩ := ih a ha
      exact ⟨b,List.mem_cons_of_mem _ hb,hb'⟩

private theorem smaller_first (r : List ℕ) (T : List (List ℕ)) (ht : Tableau (r::T)) :
    ∀ a ∈ reading T, ∃ b ∈ r, b < a := by
  induction T generalizing r with
  | nil => simp [reading]
  | cons s T ih =>
    have H := smaller_above (ht.2.2.1 s (by simp))
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨b,hb,hba⟩ := ih s ht.2.2.2 a ha
      obtain ⟨d,hd,hdb⟩ := H b hb
      exact ⟨d,hd,hdb.trans hba⟩
    · exact H a ha

private theorem ordered_left {u v : List ℕ} (a : ℕ) (bs : List ℕ)
    (h : OrderedContent (u++v) a bs) : OrderedContent u a bs := by
  induction bs generalizing a with
  | nil => trivial
  | cons b bs ih =>
    have h' := h.1
    simp only [intervalWord,List.filter_append,List.pairwise_append] at h'
    exact ⟨h'.1,ih _ h.2⟩

private theorem range_mem_bounds {x a b : ℕ} : x ∈ List.range' a b ↔ a ≤ x ∧ x < a+b := by
  simp only [List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨i,hi,rfl⟩
    omega
  · intro h
    exact ⟨x-a,by omega,by omega⟩

private theorem leading_row (r : List ℕ) (T : List (List ℕ)) (ht : Tableau (r::T))
    (a b k : ℕ) (hp : (reading (r::T)).Perm (List.range' a (b+k)))
    (hs : (intervalWord a (a+b) (reading (r::T))).Pairwise (· ≤ ·)) :
    b ≤ r.length ∧ (b = r.length → r = List.range' a b ∧ (reading T).Perm (List.range' (a+b) k)) := by
  have hrange : (reading T ++ r).Perm (List.range' a b ++ List.range' (a+b) k) := by
    rwa [List.range'_append_1]
  have hw (x) (hx : x ∈ reading T ++ r) : a ≤ x :=
    (range_mem_bounds.mp (hp.mem_iff.mp hx)).1
  have hempty : intervalWord a (a+b) (reading T) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simp only [decide_eq_true_eq]
    intro h
    obtain ⟨y,hy,hyx⟩ := smaller_first r T ht x hx
    have H := (List.pairwise_append.mp (show (intervalWord a (a+b) (reading T) ++ intervalWord a (a+b) r).Pairwise (· ≤ ·) by
      simpa only [reading,intervalWord,List.filter_append] using hs)).2.2
    exact hyx.not_ge (H x (List.mem_filter.mpr ⟨hx,decide_eq_true h⟩) y
      (List.mem_filter.mpr ⟨hy,decide_eq_true ⟨hw y (List.mem_append_right _ hy),hyx.trans h.2⟩⟩))
  have h₁ : intervalWord a (a+b) (List.range' a b) = List.range' a b :=
    List.filter_eq_self.mpr fun _ h => decide_eq_true (range_mem_bounds.mp h)
  have h₂ : intervalWord a (a+b) (List.range' (a+b) k) = [] := List.filter_eq_nil_iff.mpr (by
    intro x hx
    have hh := (range_mem_bounds.mp hx).1
    simp only [decide_eq_true_eq]
    omega)
  have hh := hrange.filter (fun x => decide (a ≤ x ∧ x < a+b))
  unfold intervalWord at hempty h₁ h₂
  rw [List.filter_append,List.filter_append,hempty,h₁,h₂,List.nil_append,List.append_nil] at hh
  have hl := hh.length_eq
  simp only [List.length_range'] at hl
  have hle := List.length_filter_le (fun x => decide (a ≤ x ∧ x < a+b)) r
  refine ⟨hl ▸ hle,fun hb => ?_⟩
  have he := List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp (hl.trans hb))
  rw [he] at hh
  have hr := List.Perm.eq_of_pairwise' ht.2.1 (List.pairwise_le_range' 1) hh
  refine ⟨hr,?_⟩
  rw [hr] at hrange
  exact (List.perm_append_right_iff _).mp (hrange.trans List.perm_append_comm)

private def canonicalRows (a : ℕ) : List ℕ → List (List ℕ)
  | [] => []
  | b::bs => List.range' a b :: canonicalRows (a+b) bs

private theorem leading_rows (a : ℕ) (bs : List ℕ) (T : List (List ℕ)) (ht : Tableau T)
    (hp : (reading T).Perm (List.range' a bs.sum)) (hs : OrderedContent (reading T) a bs)
    (hb : ∀ b ∈ bs, 0 < b) :
    bs ≤ T.map List.length ∧ (bs = T.map List.length → T = canonicalRows a bs) := by
  induction bs generalizing a T with
  | nil =>
    refine ⟨?_,fun he => by simpa [canonicalRows] using he.symm⟩
    cases T with
    | nil => exact le_rfl
    | cons r rs => exact (List.nil_lt_cons _ _).le
  | cons b bs ih =>
    cases T with
    | nil =>
      have hh := hp.length_eq
      simp only [reading,List.length_nil,List.length_range',List.sum_cons] at hh
      have := hb b (by simp)
      omega
    | cons r rs =>
      obtain ⟨hle,he⟩ := leading_row r rs ht a b bs.sum hp hs.1
      rcases hle.lt_or_eq with hl | h
      · exact ⟨(List.cons_lt_cons_iff.mpr (Or.inl hl)).le,fun he => False.elim (hl.ne (List.cons.inj he).1)⟩
      · obtain ⟨hr,hp'⟩ := he h
        have hh := ih (a+b) rs ht.2.2.2 hp' (ordered_left _ _ hs.2) (fun d hd => hb d (List.mem_cons_of_mem _ hd))
        refine ⟨?_,fun he => congrArg₂ List.cons hr (hh.2 (List.cons.inj he).2)⟩
        exact h ▸ List.cons_le_cons _ hh.1

theorem straight_content_lex_zero {n : ℕ} (l : List ℕ) (C : Composition n) (h : l < C.blocks) :
    straightContent n l C.blocks = 0 := by
  unfold straightContent
  apply Finset.sum_eq_zero
  intro P _
  apply if_neg
  intro H
  have hp : (reading P.val).Perm (List.range' 0 C.blocks.sum) := by simpa [List.range_eq_range'] using P.prop.2.1
  have hh := (leading_rows 0 C.blocks P.val P.prop.1 hp H (fun _ hm => C.blocks_pos hm)).1
  exact h.not_ge (P.prop.2.2 ▸ hh)

private theorem above_separated (u v : List ℕ) (hl : v.length ≤ u.length)
    (h : ∀ a ∈ u, ∀ b ∈ v, a < b) : Above u v := by
  induction v generalizing u with
  | nil => exact .nil _
  | cons b v ih =>
    cases u with
    | nil => simp at hl
    | cons a u =>
      exact .cons (h a (by simp) b (by simp)) (ih u (by simpa using hl)
        (fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)))

private theorem canonical_tableau (a : ℕ) (bs : List ℕ) (h : bs.Pairwise (· ≥ ·))
    (hpos : ∀ b ∈ bs, 0 < b) : Tableau (canonicalRows a bs) := by
  induction bs generalizing a with
  | nil => trivial
  | cons b bs ih =>
    have hb := hpos b (by simp)
    obtain ⟨hl,ht⟩ := List.pairwise_cons.mp h
    refine ⟨fun he => (by simpa using congrArg List.length he : b = 0) |> hb.ne',
      List.pairwise_le_range' _,?_,ih _ ht (fun x hx => hpos x (List.mem_cons_of_mem _ hx))⟩
    cases bs with
    | nil => simp [canonicalRows]
    | cons d ds =>
      intro u hu
      have hh : u = List.range' (a+b) d := by simpa [canonicalRows] using hu.symm
      subst u
      apply above_separated
      · simpa using hl d (by simp)
      · intro x hx y hy
        exact (range_mem_bounds.mp hx).2.trans_le (range_mem_bounds.mp hy).1

private theorem canonical_shape (a : ℕ) (bs : List ℕ) : (canonicalRows a bs).map List.length = bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => simp [canonicalRows,ih]

private theorem canonical_perm (a : ℕ) (bs : List ℕ) :
    (reading (canonicalRows a bs)).Perm (List.range' a bs.sum) := by
  induction bs generalizing a with
  | nil => exact .nil
  | cons b bs ih =>
    simpa only [canonicalRows,reading,List.sum_cons,List.range'_append_1] using
      ((ih (a+b)).append_right (List.range' a b)).trans List.perm_append_comm

private theorem ordered_ignore_small (w u : List ℕ) (a : ℕ) (bs : List ℕ)
    (hu : ∀ x ∈ u, x < a) (h : OrderedContent w a bs) : OrderedContent (w++u) a bs := by
  induction bs generalizing a with
  | nil => trivial
  | cons b bs ih =>
    have he : intervalWord a (a+b) u = [] := List.filter_eq_nil_iff.mpr (fun x hx => by
      have hh := hu x hx
      simp only [decide_eq_true_eq]
      omega)
    refine ⟨?_,ih _ (fun x hx => (hu x hx).trans_le (Nat.le_add_right _ _)) h.2⟩
    have H : intervalWord a (a+b) (w++u) = intervalWord a (a+b) w := (List.filter_append ..).trans
      ((congrArg (intervalWord a (a+b) w ++ ·) he).trans (List.append_nil _))
    exact H ▸ h.1

private theorem canonical_ordered (a : ℕ) (bs : List ℕ) : OrderedContent (reading (canonicalRows a bs)) a bs := by
  induction bs generalizing a with
  | nil => trivial
  | cons b bs ih =>
    let w := reading (canonicalRows (a+b) bs)
    have he : intervalWord a (a+b) w = [] := List.filter_eq_nil_iff.mpr (fun x hx => by
      have := (range_mem_bounds.mp ((canonical_perm (a+b) bs).mem_iff.mp hx)).1
      simp only [decide_eq_true_eq]
      omega)
    refine ⟨?_,ordered_ignore_small w (List.range' a b) (a+b) bs (fun _ hx => (range_mem_bounds.mp hx).2) (ih _)⟩
    change (intervalWord a (a+b) (w ++ List.range' a b)).Pairwise (· ≤ ·)
    rw [show intervalWord a (a+b) (w ++ List.range' a b) =
      intervalWord a (a+b) w ++ intervalWord a (a+b) (List.range' a b) from List.filter_append ..,he,List.nil_append]
    exact (List.pairwise_le_range' _).filter _

/-- In lexicographic order the coefficient of the shape's own monomial is one. -/
theorem straight_content_diagonal {n : ℕ} (C : Composition n) (hs : C.blocks.Pairwise (· ≥ ·)) :
    straightContent n C.blocks C.blocks = 1 := by
  let P : StraightStandard n C.blocks := ⟨canonicalRows 0 C.blocks,
    canonical_tableau _ _ hs (fun _ hm => C.blocks_pos hm),
    by simpa [List.range_eq_range'] using canonical_perm 0 C.blocks,canonical_shape ..⟩
  have he (Q : StraightStandard n C.blocks) : OrderedContent (reading Q.val) 0 C.blocks ↔ Q = P := by
    constructor
    · intro h
      have hq : (reading Q.val).Perm (List.range' 0 C.blocks.sum) := by simpa [List.range_eq_range'] using Q.prop.2.1
      exact Subtype.ext ((leading_rows _ _ _ Q.prop.1 hq h (fun _ hm => C.blocks_pos hm)).2 Q.prop.2.2.symm)
    · rintro rfl
      exact canonical_ordered ..
  simp [straightContent,he]

abbrev SchurIndex (n : ℕ) := {C : Composition n // C.blocks.Pairwise (· ≥ ·)}

noncomputable def schurTransform (n : ℕ) : (SchurIndex n → ℂ) →ₗ[ℂ] (SchurIndex n → ℂ) where
  toFun a C := ∑ P, a P * straightContent n P.val.blocks C.val.blocks
  map_add' a b := by funext C; simp [add_mul,Finset.sum_add_distrib]
  map_smul' k a := by funext C; simp [Finset.mul_sum,mul_assoc]

private theorem blocks_injective {n : ℕ} : Function.Injective (fun C : SchurIndex n => C.val.blocks) :=
  fun _ _ he => Subtype.ext (Composition.ext he)

private theorem largest_term {n : ℕ} (a : SchurIndex n → ℂ) {C : SchurIndex n}
    (hmax : ∀ P, a P ≠ 0 → P.val.blocks ≤ C.val.blocks) : schurTransform n a C = a C := by
  change (∑ P : SchurIndex n, _) = _
  rw [Finset.sum_eq_single C,straight_content_diagonal _ C.prop,mul_one]
  · intro P _ hP
    by_cases h : a P = 0
    · simp [h]
    · rw [straight_content_lex_zero _ _ (lt_of_le_of_ne (hmax P h) (fun he => hP (blocks_injective he))),mul_zero]
  · simp

theorem schurTransform_bijective (n : ℕ) : Function.Bijective (schurTransform n) := by
  suffices hi : Function.Injective (schurTransform n) from ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  by_contra hn
  let S := Finset.univ.filter (fun C : SchurIndex n => a C ≠ 0)
  have he : S.Nonempty := by
    obtain ⟨C,hC⟩ := Function.ne_iff.mp hn
    exact ⟨C,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hC⟩⟩
  obtain ⟨C,hC,hm⟩ := S.exists_max_image (fun C => C.val.blocks) he
  have hh := largest_term a (fun P hP => hm P (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hP⟩))
  exact (Finset.mem_filter.mp hC).2 (hh.symm.trans (congrFun ha C))

private theorem first_le_of_lex {u v : List ℕ} (h : u ≤ v) : u.headD 0 ≤ v.headD 0 := by
  rcases h.lt_or_eq with h | rfl
  · cases u with
    | nil => exact Nat.zero_le _
    | cons a u =>
      cases v with
      | nil => exact False.elim ((List.not_lt_nil _) h)
      | cons b v => exact List.head_le_of_lt h
  · rfl

theorem schur_width_forcing {n s : ℕ} (a : SchurIndex n → ℂ)
    (h : ∀ C : SchurIndex n, s < C.val.blocks.headD 0 → schurTransform n a C = 0) :
    ∀ C : SchurIndex n, a C ≠ 0 → C.val.blocks.headD 0 ≤ s := by
  intro C hc
  by_contra! hbad
  let S := Finset.univ.filter (fun P : SchurIndex n => a P ≠ 0)
  have hm (P : SchurIndex n) (hP : a P ≠ 0) : P ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hP⟩
  obtain ⟨P,hP,hmax⟩ := S.exists_max_image (fun P => P.val.blocks) ⟨C,hm C hc⟩
  have he := largest_term a (fun Q hQ => hmax Q (hm Q hQ))
  exact (Finset.mem_filter.mp hP).2 (he.symm.trans (h P (hbad.trans_le (first_le_of_lex (hmax C (hm C hc))))))

theorem rescaled_at_composition {d : ℕ} (c : ℕ) (hc : 0 < c) (S : Rectangle) (q : ℂ) (C : Composition d) :
    rescaledCharacter c d hc S q (compositionCuts d C) =
      contentCharacter (c*d) c S q (C.blocks.map (c*·)) := by
  rw [rescaledCharacter,← scale_cuts,← content_cut_character]
  rfl

theorem rescaled_symmetric {d : ℕ} (c r s : ℕ) (hc : 0 < c) (hs : 0 < s) (q : ℂ)
    {C D : Composition d} (h : C.blocks.Perm D.blocks) :
    rescaledCharacter c d hc (r,s) q (compositionCuts d C) = rescaledCharacter c d hc (r,s) q (compositionCuts d D) := by
  rw [rescaled_at_composition,rescaled_at_composition]
  apply content_symmetric hs q (h.map _)
  exact (scaleComposition c hc C).blocks_sum.le

theorem rescaled_width {d : ℕ} (c r s : ℕ) (hc : 0 < c) (hr : 0 < r) (hs : 0 < s) (q : ℂ)
    (C : Composition d) {b : ℕ} (hb : b ∈ C.blocks) (hw : s < b) :
    rescaledCharacter c d hc (r,s) q (compositionCuts d C) = 0 := by
  cases r with
  | zero => omega
  | succ r =>
    rw [rescaled_at_composition]
    exact content_width_bound hs _ (scaleComposition c hc C).blocks_sum q (List.mem_map_of_mem hb)
      (Nat.mul_lt_mul_of_pos_left hw hc)

private def canonicalStandard {n : ℕ} (C : SchurIndex n) : StraightStandard n C.val.blocks :=
  ⟨canonicalRows 0 C.val.blocks,canonical_tableau _ _ C.prop (fun _ hm => C.val.blocks_pos hm),
    by simpa [List.range_eq_range'] using canonical_perm 0 C.val.blocks,canonical_shape ..⟩

private theorem shape_ordered (T : List (List ℕ)) (ht : Tableau T) :
    (T.map List.length).Pairwise (· ≥ ·) ∧ ∀ u ∈ T, 0 < u.length := by
  have aboveLength {u v : List ℕ} (h : Above u v) : v.length ≤ u.length := by
    induction h with
    | nil => simp
    | cons h _ ih => simpa using ih
  induction T with
  | nil => simp
  | cons u us ih =>
    obtain ⟨hs,hp⟩ := ih ht.2.2.2
    refine ⟨List.pairwise_cons.mpr ⟨?_,hs⟩,?_⟩
    · cases us with
      | nil => simp
      | cons v vs =>
        have hle := aboveLength (ht.2.2.1 v (by simp))
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hle
        · exact ((List.pairwise_cons.mp hs).1 _ ha).trans hle
    · simpa only [List.mem_cons,forall_eq_or_imp] using And.intro (List.length_pos_iff.mpr ht.1) hp

private def revTable (T : List (List ℕ)) := insertWord [] (reading T).reverse

private theorem revTable_eq {n : ℕ} {l : List ℕ} (P : StraightStandard n l) :
    revTable P.val = transposeRows P.val := by
  rw [revTable,reversal_insertion _ (P.prop.2.1.nodup_iff.mpr List.nodup_range),straight_word_inserts _ P.prop.1]

private theorem revTable_labels {n : ℕ} {l : List ℕ} (P : StraightStandard n l) :
    (reading (revTable P.val)).Perm (List.range n) :=
  (reading_insertion_perm _).trans ((List.reverse_perm _).trans P.prop.2.1)

private theorem revTable_involution {n : ℕ} {l : List ℕ} (P : StraightStandard n l) :
    revTable (revTable P.val) = P.val := by
  have h := (word_reading (reading P.val).reverse).reverse (List.nodup_reverse.mpr (P.prop.2.1.nodup_iff.mpr List.nodup_range))
  simpa only [revTable,List.reverse_reverse,straight_word_inserts _ P.prop.1] using h.inserts.symm

private theorem sum_row_lengths (T : List (List ℕ)) : (T.map List.length).sum = (reading T).length := by
  induction T with
  | nil => rfl
  | cons r rs ih => simp [reading,ih,Nat.add_comm]

def conjugateIndex {n : ℕ} (C : SchurIndex n) : SchurIndex n := by
  let T := revTable (canonicalStandard C).val
  have hT : Tableau T := insertion_tableau _
  have hshape := shape_ordered T hT
  have hh := (revTable_labels (canonicalStandard C)).length_eq
  exact ⟨⟨T.map List.length,by simpa using hshape.2,by simpa only [sum_row_lengths,List.length_range] using hh⟩,hshape.1⟩

private theorem transpose_shape_class {n : ℕ} (C : SchurIndex n) (P : StraightStandard n C.val.blocks) :
    (revTable P.val).map List.length = (conjugateIndex C).val.blocks := by
  let Q := canonicalStandard C
  have he : P.val.map List.length = Q.val.map List.length := P.prop.2.2.trans Q.prop.2.2.symm
  change (revTable P.val).map List.length = (revTable Q.val).map List.length
  apply lengths_of_shape (insertion_tableau (reading P.val).reverse) (insertion_tableau (reading Q.val).reverse)
  intro k
  change shapeRow (revTable P.val) k = shapeRow (revTable Q.val) k
  rw [revTable_eq,revTable_eq,transpose_width,transpose_width]
  have H := congrArg (fun l : List ℕ => (l.filter (fun a => decide (k<a))).length) he
  simpa only [List.filter_map,Function.comp_def,List.length_map] using H

def conjugateTableau {n : ℕ} (C : SchurIndex n) (P : StraightStandard n C.val.blocks) :
    StraightStandard n (conjugateIndex C).val.blocks :=
  ⟨revTable P.val,insertion_tableau _,revTable_labels P,transpose_shape_class C P⟩

theorem conjugate_twice {n : ℕ} (C : SchurIndex n) : conjugateIndex (conjugateIndex C) = C := by
  apply blocks_injective
  let P := canonicalStandard C
  have he := (conjugateTableau (conjugateIndex C) (conjugateTableau C P)).prop.2.2
  change (revTable (revTable P.val)).map List.length = _ at he
  rw [revTable_involution] at he
  exact he.symm.trans P.prop.2.2

def conjugateEquiv (n : ℕ) : Equiv.Perm (SchurIndex n) := ⟨conjugateIndex,conjugateIndex,conjugate_twice,conjugate_twice⟩

theorem conjugate_width {n : ℕ} (C : SchurIndex n) :
    (conjugateIndex C).val.blocks.headD 0 = C.val.blocks.length := by
  let P := canonicalStandard C
  have hh : (conjugateIndex C).val.blocks.headD 0 = shapeRow (revTable P.val) 0 := by
    change ((revTable P.val).map List.length).headD 0 = _
    cases revTable P.val <;> rfl
  rw [hh,revTable_eq,transpose_width]
  have he : (P.val.filter (fun r => decide (0 < r.length))) = P.val :=
    List.filter_eq_self.mpr fun r hr => decide_eq_true ((shape_ordered P.val P.prop.1).2 r hr)
  rw [he]
  simpa only [List.length_map] using congrArg List.length P.prop.2.2

noncomputable def conjugateTableauEquiv {n : ℕ} (C : SchurIndex n) :
    StraightStandard n C.val.blocks ≃ StraightStandard n (conjugateIndex C).val.blocks :=
  Equiv.ofBijective (conjugateTableau C) ⟨by
    intro P Q h
    apply Subtype.ext
    have he := congrArg (fun U => revTable U.val) h
    exact (revTable_involution P).symm.trans (he.trans (revTable_involution Q)),by
    intro Q
    have he := transpose_shape_class (conjugateIndex C) Q
    rw [conjugate_twice] at he
    exact ⟨⟨revTable Q.val,insertion_tableau _,revTable_labels Q,he⟩,Subtype.ext (revTable_involution Q)⟩⟩

noncomputable def schurCuts {n : ℕ} (C : SchurIndex n) (K : Finset (Fin (n-1))) : ℂ :=
  ∑ P : StraightStandard n C.val.blocks, cutTerm (descentCuts n (reading P.val)) K 1

theorem schurCuts_composition {n : ℕ} (C : SchurIndex n) (B : Composition n) :
    schurCuts C (compositionCuts n B) = straightContent n C.val.blocks B.blocks := by
  apply Finset.sum_congr rfl
  intro P _
  have he := ordered_iff_descent_subset B P.prop.2.1
  by_cases h : OrderedContent (reading P.val) 0 B.blocks
  · simp [cutTerm,h,he.mp h]
  · simp [cutTerm,h,mt he.mpr h]

theorem cutOmega_schur {n : ℕ} (C : SchurIndex n) : cutOmega (schurCuts C) = schurCuts (conjugateIndex C) := by
  funext K
  let D (P : StraightStandard n C.val.blocks) := descentCuts n (reading P.val)
  refine (omega_weighted D (fun _ => 1) K).trans (Eq.trans ?_ (Equiv.sum_comp (conjugateTableauEquiv C)
    (fun P => cutTerm (descentCuts n (reading P.val)) K (1 : ℂ))))
  apply Finset.sum_congr rfl
  intro P _
  have he := (descentCuts_knuth n (word_reading (reading P.val).reverse)).symm.trans (descentCuts_reverse P.prop.2.1)
  unfold cutTerm
  split <;> split
  · rfl
  · rename_i h₁ h₂
    exact False.elim (h₂ (fun i hi => h₁ (by
      change i ∈ descentCuts n (reading (insertWord [] (reading P.val).reverse)) at hi
      rw [he] at hi
      simpa only [Finset.mem_sdiff,Finset.mem_univ,true_and,D] using hi)))
  · rename_i h₁ h₂
    exact False.elim (h₁ (fun i hi => h₂ (by
      change i ∈ descentCuts n (reading (insertWord [] (reading P.val).reverse))
      rw [he]
      simpa only [Finset.mem_sdiff,Finset.mem_univ,true_and,D] using hi)))
  · rfl

private theorem omega_combo {α γ : Type*} [Fintype α] [Fintype γ]
    (a : γ → ℂ) (F : γ → Finset α → ℂ) (K : Finset α) :
    cutOmega (fun J => ∑ i, a i * F i J) K = ∑ i, a i * cutOmega (F i) K := by
  unfold cutOmega
  simp_rw [Finset.mul_sum,Finset.ite_sum_zero,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro J _
  split <;> ring

private theorem extend_schur_expansion {n : ℕ} (f : Finset (Fin (n-1)) → ℂ)
    (hs : ∀ C D : Composition n, C.blocks.Perm D.blocks → f (compositionCuts n C) = f (compositionCuts n D))
    (a : SchurIndex n → ℂ) (h : schurTransform n a = fun B => f (compositionCuts n B.val)) :
    f = fun K => ∑ P, a P * schurCuts P K := by
  funext K
  let B := (compositionCuts n).symm K
  let l := B.blocks.mergeSort (fun a b => decide (b ≤ a))
  have hp : l.Perm B.blocks := List.mergeSort_perm .. 
  let C : SchurIndex n := ⟨⟨l,fun {_} hm => B.blocks_pos (hp.mem_iff.mp hm),hp.sum_eq.trans B.blocks_sum⟩,
    List.pairwise_mergeSort' (· ≥ ·) _⟩
  have he : compositionCuts n B = K := Equiv.apply_symm_apply ..
  rw [← he,← hs C.val B hp,← congrFun h C]
  change (∑ P : SchurIndex n, _) = _
  apply Finset.sum_congr rfl
  intro P _
  rw [schurCuts_composition]
  exact congrArg (a P * ·) (straight_content_symmetric n _ hp C.val.blocks_sum.le)

def rectIndex (r s : ℕ) (hs : 0 < s) : SchurIndex (r*s) :=
  ⟨⟨List.replicate r s,fun {_} h => (List.mem_replicate.mp h).2 ▸ hs,by simp [List.sum_replicate]⟩,
    List.pairwise_replicate.mpr (Or.inr le_rfl)⟩

/-- Only the rectangle survives the width bound on both sides of the
transpose identity. The remaining scalar is independent of the content. -/
theorem rescaled_scalar_rectangle (c r s : ℕ) (hc : 0 < c) (hr : 0 < r) (hs : 0 < s)
    (q : ℂ) (hq : IsPrimitiveRoot q c) :
    ∃ z : ℂ, ∀ B : Composition (r*s), rescaledCharacter c (r*s) hc (r,s) q (compositionCuts _ B) =
      z * straightContent (r*s) (List.replicate r s) B.blocks := by
  let n := r*s
  let f := rescaledCharacter c n hc (r,s) q
  obtain ⟨a,ha⟩ := (schurTransform_bijective n).2 (fun B => f (compositionCuts n B.val))
  have H := extend_schur_expansion f (fun _ _ hp => rescaled_symmetric c r s hc hs q hp) a ha
  have hrow := schur_width_forcing (s := s) a (fun C hC => by
    rw [ha]
    apply rescaled_width c r s hc hr hs q C.val _ hC
    cases he : C.val.blocks with
    | nil => simp [he] at hC
    | cons x xs => simp)
  let b := a ∘ conjugateIndex
  have htrans (K) : rescaledCharacter c n hc (s,r) q K = ∑ P, b P * schurCuts P K := by
    have ht := congrFun (rescaled_transpose c r s hc hr hs q hq) K
    change _ = cutOmega f K at ht
    rw [ht,H,omega_combo]
    simp_rw [cutOmega_schur]
    have he := Equiv.sum_comp (conjugateEquiv n) (fun P => a P * schurCuts (conjugateIndex P) K)
    simpa only [conjugateEquiv,Equiv.coe_fn_mk,conjugate_twice,Function.comp_def,b] using he.symm
  have hcol := schur_width_forcing (s := r) b (fun C hC => by
    have h := htrans (compositionCuts n C.val)
    simp_rw [schurCuts_composition] at h
    change (∑ P : SchurIndex n, _) = _
    rw [← h]
    apply rescaled_width c s r hc hs hr q C.val _ hC
    cases he : C.val.blocks with
    | nil => simp [he] at hC
    | cons x xs => simp)
  let R := rectIndex r s hs
  have hzero (P : SchurIndex n) (hP : P ≠ R) : a P = 0 := by
    by_contra hp
    have he : b (conjugateIndex P) ≠ 0 := by simpa [b,conjugate_twice] using hp
    have hlen := hcol _ he
    rw [conjugate_width] at hlen
    have hw := hrow _ hp
    apply hP
    apply blocks_injective
    apply shape_fills_rectangle r s hs P.val.blocks hlen _ P.val.blocks_sum
    intro x hx
    apply le_trans _ hw
    have h := P.prop
    cases hh : P.val.blocks with
    | nil => simp [hh] at hx
    | cons y ys =>
      rw [hh] at hx h
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · exact (List.pairwise_cons.mp h).1 _ hx
  refine ⟨a R,fun B => ?_⟩
  change f _ = _
  rw [H]
  change (∑ P : SchurIndex n, a P * schurCuts P (compositionCuts n B)) = _
  rw [Finset.sum_eq_single R,schurCuts_composition]
  · rfl
  · intro P _ hP
    simp [hzero P hP]
  · simp

end KRRect

namespace KRRect

open OMA.S_arxiv_2510_24490
open scoped Classical

private def cutLeft {n : ℕ} (i : Fin (n-1)) : Fin n := ⟨i.val,by have := i.isLt; omega⟩
private def cutRight {n : ℕ} (i : Fin (n-1)) : Fin n := ⟨i.val+1,by have := i.isLt; omega⟩

noncomputable def letterCuts {n v : ℕ} (f : Fin n → Fin v) :=
  Finset.univ.filter (fun i : Fin (n-1) => f (cutLeft i) < f (cutRight i))

private theorem mem_desc_idx {n : ℕ} {w : List ℕ} (hw : w.Perm (List.range n)) (i : Fin (n-1)) :
    i ∈ descentCuts n w ↔ w.idxOf (i.val+1) < w.idxOf i.val := by
  obtain ⟨p,rfl⟩ := permWord_of_perm hw
  have hb : i.val+2 ≤ n := by have := i.isLt; omega
  simp only [descentCuts,Finset.mem_filter,Finset.mem_univ,true_and,interval_order_positions p _ _ hb]
  have h : StrictMonoOn (fun j => (permWord p).idxOf j) (Set.Ico i.val (i.val+2)) ↔
      (permWord p).idxOf i.val < (permWord p).idxOf (i.val+1) := by
    constructor
    · exact fun H => H ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by omega)
    · intro H j hj k hk hjk
      obtain rfl : j = i.val := by obtain ⟨_,_⟩ := hj; obtain ⟨_,_⟩ := hk; omega
      obtain rfl : k = i.val+1 := by obtain ⟨_,_⟩ := hk; omega
      exact H
  rw [h]
  change ¬ (permWord p).idxOf (cutLeft i).val < (permWord p).idxOf (cutRight i).val ↔ _
  have hn : (permWord p).idxOf (cutLeft i).val ≠ (permWord p).idxOf (cutRight i).val := by
    simp only [permWord,rank_idx]
    intro he
    have hh := p.symm.injective (Fin.ext he)
    exact (show (cutLeft i).val ≠ (cutRight i).val by simp [cutLeft,cutRight]) (congrArg Fin.val hh)
  change (permWord p).idxOf i.val ≠ (permWord p).idxOf (i.val+1) at hn
  change ¬ (permWord p).idxOf i.val < (permWord p).idxOf (i.val+1) ↔ _
  omega

private theorem fund_cut_cond {n v : ℕ} {w : List ℕ} (hw : w.Perm (List.range n)) (f : Fin n → Fin v) :
    (∀ i j : Fin n, j.val = i.val+1 → w.idxOf j.val < w.idxOf i.val → f i < f j) ↔ descentCuts n w ⊆ letterCuts f := by
  constructor
  · intro H i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,H (cutLeft i) (cutRight i) rfl ((mem_desc_idx hw _).mp hi)⟩
  · intro H i j he hj
    let k : Fin (n-1) := ⟨i.val,by have := j.isLt; omega⟩
    have hh := (Finset.mem_filter.mp (H ((mem_desc_idx hw k).mpr (he ▸ hj)))).2
    exact (show cutRight k = j from Fin.ext he.symm) ▸ hh

noncomputable def evaluateCuts {n v : ℕ} (F : Finset (Fin (n-1)) → ℂ) (x : Fin v → ℂ) :=
  ∑ f : Fin n → Fin v, if Monotone f then F (letterCuts f) * ∏ i, x (f i) else 0

private theorem evaluated_tuple {n v c : ℕ} (S : Rectangle) (q : ℂ) (x : Fin v → ℂ) :
    evaluateCuts (tupleCutCharacter n c S q) x =
      ∑ T : StandardTuple n c S, q^singleBlockEnergy T.val * fundamental n (tupleWord T.val) x := by
  unfold evaluateCuts tupleCutCharacter fundamental
  simp_rw [Finset.sum_mul,Finset.ite_sum_zero,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  apply Finset.sum_congr rfl
  intro f _
  by_cases hm : Monotone f <;> by_cases hd : descentCuts n (tupleWord T.val) ⊆ letterCuts f <;>
    simp [hm,hd,cutTerm,fund_cut_cond T.prop.2 f]

private theorem sum_residue_weights {α : Type*} [Fintype α] {m : ℕ} (hm : 0 < m)
    (q : ℂ) (hq : q^m=1) (E : α → ℕ) (F : α → ℂ) :
    (∑ a : Fin m, q^a.val * ∑ t, if E t % m = a.val then F t else 0) = ∑ t, q^(E t)*F t := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  let a : Fin m := ⟨E t % m,Nat.mod_lt _ hm⟩
  have H (j : Fin m) : E t % m = j.val ↔ a = j := ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
  simp only [H,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  apply congrArg (· * F t)
  exact pow_eq_pow_of_modEq (by simp [a,Nat.ModEq]) hq

private theorem ones_weight {v : ℕ} {ι : Type*} [Fintype ι] {R : ι → Rectangle}
    (T : (i : ι) → Filling v (R i)) :
    (∏ i, weight (fun _ => 1) (T i)) = if ∀ i, IsSemistandard (T i) then 1 else 0 := by
  by_cases h : ∀ i, IsSemistandard (T i)
  · simp [weight,h]
  · obtain ⟨j,hj⟩ := Classical.not_forall.mp h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [weight,hj])

private noncomputable def standardWeight {v : ℕ} (n : ℕ) (q : ℂ) (x : Fin v → ℂ) (w : Words) :=
  if (w.flatMap Prod.snd).Nodup then q^semichargeFrom 1 w * fundamental n (w.flatMap Prod.snd) x else 0

set_option maxHeartbeats 800000 in
private theorem evaluate_standard_draw {v m : ℕ} (L : List Rectangle) (hm : 0 < m) (q : ℂ)
    (hq : q^m=1) (x : Fin v → ℂ) :
    energySum x q L = draw (v := area L) (fun _ => 1) L (standardWeight (area L) q x) := by
  let E {t} (T : TensorFilling t L) := semichargeFrom 1 (tensorWords T)
  let W (T : TensorFilling (area L) L) := (tensorWords T).flatMap Prod.snd
  let F (T : TensorFilling (area L) L) := if (∀ j, IsSemistandard (T j)) ∧ (W T).Nodup then
    fundamental (area L) (W T) x else 0
  have hcc (a : Fin m) : componentCharacter L m a.val x =
      ∑ T, if E T % m = a.val then F T else 0 := by
    unfold componentCharacter
    apply Finset.sum_congr rfl
    intro T _
    simp only [E,F,W]
    split_ifs <;> tauto
  have H : energySum x q L = ∑ a : Fin m, q^a.val * componentCharacter L m a.val x := by
    simp_rw [character_identity L]
    rw [sum_residue_weights hm q hq]
    apply Finset.sum_congr rfl
    intro T _
    exact mul_comm _ _
  rw [H]
  simp_rw [hcc]
  rw [sum_residue_weights hm q hq]
  apply Finset.sum_congr rfl
  intro T _
  simp only [ones_weight,F,W,E,standardWeight]
  split_ifs <;> simp_all

theorem block_evaluate_cuts {v m : ℕ} (c : ℕ) (S : Rectangle) (hm : 0 < m)
    (q : ℂ) (hq : q^m=1) (x : Fin v → ℂ) :
    energySum x q (List.replicate c S) = evaluateCuts (tupleCutCharacter (c*(S.1*S.2)) c S q) x := by
  let n := c*(S.1*S.2)
  have he : area (List.replicate c S) = n := by simp [area,n,List.sum_replicate]
  rw [evaluate_standard_draw _ hm q hq,draw_replicate,he,evaluated_tuple]
  symm
  apply Fintype.sum_of_injective Subtype.val (Subtype.val_injective (p := fun T : Fin c → Filling n S =>
    (∀ j, IsSemistandard (T j)) ∧ (tupleWord T).Perm (List.range n)))
  · intro T h
    rw [ones_weight]
    by_cases hs : ∀ j, IsSemistandard (T j)
    · rw [if_pos hs,one_mul]
      simp only [standardWeight,List.flatMap_map]
      apply if_neg
      intro hn
      change (tupleWord T).Nodup at hn
      have hb : ∀ a ∈ tupleWord T, a < n := by
        intro a ha
        obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp ha
        exact rowWord_bound (T j) a hj
      have hp : (tupleWord T).Perm (List.range n) := (hn.subperm (fun a ha => List.mem_range.mpr (hb a ha))).perm_of_length_le (by simp [tuple_word_length,n])
      exact h ⟨⟨T,hs,hp⟩,rfl⟩
    · simp [hs]
  · intro T
    rw [ones_weight,if_pos T.prop.1,one_mul]
    have hn := T.prop.2.nodup_iff.mpr List.nodup_range
    simp only [standardWeight,List.flatMap_map,tupleWord] at hn ⊢
    rw [if_pos hn]
    rfl

private def rankBlock {c d : ℕ} (hc : 0 < c) (i : Fin (c*d)) : Fin d :=
  ⟨i.val/c,(Nat.div_lt_iff_lt_mul hc).mpr (by simp [Nat.mul_comm])⟩

private def blockStart {c d : ℕ} (hc : 0 < c) (i : Fin d) : Fin (c*d) :=
  ⟨c*i.val,Nat.mul_lt_mul_of_pos_left i.isLt hc⟩

private theorem rank_at_start {c d : ℕ} (hc : 0 < c) (i : Fin d) :
    rankBlock hc (blockStart hc i) = i := Fin.ext (Nat.mul_div_cancel_left _ hc)

private theorem before_after_dilate {c d : ℕ} (hc : 0 < c) (j : Fin (d-1)) :
    rankBlock hc (cutLeft (dilateCut c d hc j)) = cutLeft j ∧
    rankBlock hc (cutRight (dilateCut c d hc j)) = cutRight j := by
  have he : c*(j.val+1)-1 = c-1+c*j.val := by rw [Nat.mul_add,Nat.mul_one]; omega
  constructor <;> apply Fin.ext
  · change (c*(j.val+1)-1)/c = j.val
    rw [he,Nat.add_mul_div_left _ _ hc,Nat.div_eq_of_lt (by omega),Nat.zero_add]
  · change (c*(j.val+1)-1+1)/c = j.val+1
    rw [Nat.sub_add_cancel (Nat.mul_pos hc (Nat.zero_lt_succ _)),Nat.mul_div_cancel_left _ hc]

private theorem quotient_step (a c : ℕ) (hc : 0 < c) :
    (a+1)/c = a/c ∨ (a+1 = c*(a/c+1) ∧ (a+1)/c = a/c+1) := by
  have hm := Nat.mod_lt a hc
  have he := Nat.mod_add_div a c
  by_cases h : a%c+1 < c
  · left
    calc
      (a+1)/c = (a%c+1+c*(a/c))/c := by congr 1; omega
      _ = a/c := by rw [Nat.add_mul_div_left _ _ hc,Nat.div_eq_of_lt h,Nat.zero_add]
  · have H : a+1 = c*(a/c+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
    exact Or.inr ⟨H,by rw [H,Nat.mul_div_cancel_left _ hc]⟩

private theorem repeated_cuts {c d v : ℕ} (hc : 0 < c) (g : Fin d → Fin v) :
    letterCuts (g ∘ rankBlock hc) = (letterCuts g).map (dilateCut c d hc) := by
  ext i
  simp only [letterCuts,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,Function.comp_apply]
  constructor
  · intro h
    rcases quotient_step i.val c hc with he | ⟨he,hq⟩
    · exact False.elim (h.ne (congrArg g (Fin.ext he.symm)))
    · have hlt : i.val+1 < c*d := (cutRight i).isLt
      have hh : i.val/c+1 < d := (Nat.mul_lt_mul_left hc).mp (he ▸ hlt)
      let j : Fin (d-1) := ⟨i.val/c,by omega⟩
      have hj : dilateCut c d hc j = i := Fin.ext (by change c*(i.val/c+1)-1=i.val; omega)
      use j
      have H := before_after_dilate hc j
      rw [← hj,H.1,H.2] at h
      exact ⟨h,hj⟩
  · rintro ⟨j,hj,rfl⟩
    rw [(before_after_dilate hc j).1,(before_after_dilate hc j).2]
    exact hj

private theorem repeat_injective {c d v : ℕ} (hc : 0 < c) :
    Function.Injective (fun g : Fin d → Fin v => g ∘ rankBlock hc) := by
  intro g h he
  funext i
  simpa only [Function.comp_apply,rank_at_start] using congrFun he (blockStart hc i)

private theorem repeat_monotone {c d v : ℕ} (hc : 0 < c) (g : Fin d → Fin v) :
    Monotone (g ∘ rankBlock hc) ↔ Monotone g := by
  constructor
  · intro h i j hij
    have H := h (show blockStart hc i ≤ blockStart hc j from Nat.mul_le_mul_left c hij)
    simpa only [Function.comp_apply,rank_at_start] using H
  · exact fun h => h.comp (fun _ _ hij => Nat.div_le_div_right hij)

private theorem repeat_of_cuts {c d v : ℕ} (hc : 0 < c) (f : Fin (c*d) → Fin v) (hf : Monotone f)
    (I : Finset (Fin (d-1))) (h : I.map (dilateCut c d hc) = letterCuts f) :
    ∃ g : Fin d → Fin v, g ∘ rankBlock hc = f := by
  let g := f ∘ blockStart hc
  refine ⟨g,?_⟩
  have H (a : ℕ) (ha : a < c*d) : g (rankBlock hc ⟨a,ha⟩) = f ⟨a,ha⟩ := by
    induction a with
    | zero =>
      apply congrArg f
      exact Fin.ext (by simp [blockStart,rankBlock])
    | succ a ih =>
      have ha' : a < c*d := by omega
      rcases quotient_step a c hc with he | ⟨he,hq⟩
      · let j : Fin (c*d-1) := ⟨a,by omega⟩
        have hn : j ∉ letterCuts f := by
          rw [← h]
          rintro hj
          obtain ⟨k,_,hk⟩ := Finset.mem_map.mp hj
          have hb := before_after_dilate hc k
          rw [hk] at hb
          have hz : rankBlock hc (cutLeft j) = rankBlock hc (cutRight j) := Fin.ext he.symm
          have hh := congrArg Fin.val (hb.1.symm.trans (hz.trans hb.2))
          change k.val = k.val+1 at hh
          omega
        have hh : f (cutLeft j) = f (cutRight j) := le_antisymm (hf (show cutLeft j ≤ cutRight j from Nat.le_succ _))
          (le_of_not_gt (fun hl => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩)))
        exact (congrArg g (Fin.ext he)).trans ((ih ha').trans hh)
      · apply congrArg f
        exact Fin.ext (show c*((a+1)/c) = a+1 by rw [hq,← he])
  funext i
  exact H i.val i.isLt

private theorem repeated_monomial {c d v : ℕ} (hc : 0 < c) (g : Fin d → Fin v) (x : Fin v → ℂ) :
    (∏ i : Fin (c*d), x (g (rankBlock hc i))) = ∏ j, x (g j)^c := by
  let e : (Fin d × Fin c) ≃ Fin (c*d) := finProdFinEquiv.trans (finCongr (Nat.mul_comm d c))
  rw [← e.prod_comp (fun i => x (g (rankBlock hc i))),Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  have he (j : Fin c) : rankBlock hc (e (i,j)) = i := Fin.ext (by
    change (j.val+c*i.val)/c = i.val
    rw [Nat.add_mul_div_left _ _ hc,Nat.div_eq_of_lt j.isLt,Nat.zero_add])
  simp [he]

theorem evaluate_dilation {c d v : ℕ} (hc : 0 < c) (f : Finset (Fin (d-1)) → ℂ) (x : Fin v → ℂ) :
    evaluateCuts (n := c*d) (embedCuts (dilateCut c d hc) f) x = evaluateCuts (n := d) f (fun j => x j^c) := by
  unfold evaluateCuts
  symm
  apply Fintype.sum_of_injective (fun g : Fin d → Fin v => g ∘ rankBlock hc) (repeat_injective hc)
  · intro g hout
    by_cases hm : Monotone g
    · rw [if_pos hm]
      have he (I : Finset (Fin (d-1))) : I.map (dilateCut c d hc) ≠ letterCuts g :=
        fun h => hout (repeat_of_cuts hc g hm I h)
      simp [embedCuts,he]
    · simp [hm]
  · intro g
    simp only [repeat_monotone,repeated_cuts,embedCuts_at]
    by_cases h : Monotone g
    · simp only [if_pos h,Function.comp_apply,repeated_monomial]
    · simp [h]

private theorem one_word {n : ℕ} {S : Rectangle} (T : Fin 1 → Filling n S) : tupleWord T = rowWord (T 0) := by
  simp [tupleWord,List.finRange_succ]

private def oneInsertion {n r s : ℕ} (hs : 0 < s) (T : StandardTuple n 1 (r,s)) :
    StraightStandard n (List.replicate r s) := by
  refine ⟨insertWord [] (rowWord (T.val 0)),insertion_tableau _,(reading_insertion_perm _).trans ?_,?_⟩
  · simpa only [one_word] using T.prop.2
  · simp [rowWord_inserts _ (T.prop.1 0) hs,List.map_map,Function.comp_def]

private noncomputable def oneEquiv {n r s : ℕ} (hs : 0 < s) :
    StandardTuple n 1 (r,s) ≃ StraightStandard n (List.replicate r s) :=
  Equiv.ofBijective (oneInsertion hs) ⟨by
    intro T U he
    have hh := congrArg Subtype.val he
    change insertWord [] (rowWord (T.val 0)) = insertWord [] (rowWord (U.val 0)) at hh
    rw [rowWord_inserts _ (T.prop.1 0) hs,rowWord_inserts _ (U.prop.1 0) hs] at hh
    apply Subtype.ext
    funext j a b
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact Fin.ext (List.map_inj_left.mp (List.map_inj_left.mp hh a (List.mem_finRange a)) b (List.mem_finRange b)),by
    intro P
    obtain ⟨A,hA,hp⟩ := realize_rectangle P.val P.prop.1 P.prop.2.2 hs (fun u hu a ha =>
      List.mem_range.mp (P.prop.2.1.mem_iff.mp ((reading_mem ..).2 ⟨u,hu,ha⟩)))
    have hd := (reading_insertion_perm (rowWord A)).symm
    rw [hp] at hd
    exact ⟨⟨fun _ => A,fun _ => hA,by rw [one_word]; exact hd.trans P.prop.2.1⟩,Subtype.ext hp⟩⟩

private theorem one_cut_schur (r s : ℕ) (hs : 0 < s) :
    tupleCutCharacter (r*s) 1 (r,s) 1 = schurCuts (rectIndex r s hs) := by
  funext K
  unfold tupleCutCharacter schurCuts
  refine Eq.trans ?_ (Equiv.sum_comp (oneEquiv (n := r*s) (r := r) hs)
    (fun P => cutTerm (descentCuts (r*s) (reading P.val)) K (1 : ℂ)))
  apply Finset.sum_congr rfl
  intro T _
  change cutTerm (descentCuts (r*s) (tupleWord T.val)) K (1^singleBlockEnergy T.val) =
    cutTerm (descentCuts (r*s) (reading (insertWord [] (rowWord (T.val 0))))) K 1
  rw [one_pow,one_word,← descentCuts_knuth _ (word_reading _)]

theorem rectangular_schur_evaluate {v : ℕ} (r s : ℕ) (hs : 0 < s) (x : Fin v → ℂ) :
    rectangularSchur (r,s) x = evaluateCuts (n := r*s) (schurCuts (rectIndex r s hs)) x := by
  have H := block_evaluate_cuts (m := 1) 1 (r,s) (by decide) 1 (by simp) x
  rw [List.replicate_one,energy_one] at H
  exact H.trans ((congrArg (fun n => evaluateCuts (n := n) (tupleCutCharacter n 1 (r,s) 1) x) (Nat.one_mul (r*s))).trans
    (congrArg (fun F => evaluateCuts (n := r*s) F x) (one_cut_schur r s hs)))

private theorem evaluate_multiple {n v : ℕ} (z : ℂ) (F : Finset (Fin (n-1)) → ℂ) (x : Fin v → ℂ) :
    evaluateCuts (n := n) (fun K => z*F K) x = z*evaluateCuts (n := n) F x := by
  unfold evaluateCuts
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  split <;> simp [mul_assoc]

theorem larger_alphabet_identity : LargerAlphabetIdentity := by
  intro r s c hr hs hc q hq hprim v _ x
  have hpos : 0 < c := by omega
  have hroot := (IsPrimitiveRoot.iff hpos).mpr ⟨hq,hprim⟩
  obtain ⟨z,hz⟩ := rescaled_scalar_rectangle c r s hpos hr hs q hroot
  let R := rectIndex r s hs
  have he : rescaledCharacter c (r*s) hpos (r,s) q = fun K => z * schurCuts R K := by
    funext K
    let B := (compositionCuts (r*s)).symm K
    have hK : compositionCuts _ B = K := Equiv.apply_symm_apply ..
    rw [← hK,hz,schurCuts_composition]
    rfl
  have H {u : ℕ} (y : Fin u → ℂ) : energySum y q (List.replicate c (r,s)) =
      z * rectangularSchur (r,s) (fun i => y i^c) := by
    rw [block_evaluate_cuts c (r,s) hpos q hq,
      rescale_cut_character c (r*s) r s hpos (Nat.mul_pos hr hs) hr hs q hroot,
      evaluate_dilation,he,evaluate_multiple,rectangular_schur_evaluate r s hs]
  have hz1 := H (fun _ : Fin r => (1 : ℂ))
  rw [block_sum,height_alphabet r s c q (fun _ : Fin r => (1 : ℂ))] at hz1
  simp [rectangularSchur,fixed_filling] at hz1
  have Hx := H x
  rw [block_sum,← hz1,one_mul] at Hx
  exact Hx

end KRRect

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_24490.main := KRRect.reduce_to_block (KRRect.primitive_of_larger KRRect.larger_alphabet_identity)
