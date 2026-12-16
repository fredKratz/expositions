import OMAStatements.S_oeis_a216359

namespace BalaCoeff

noncomputable def bin (t k : ℤ) : ℚ :=
  if k < 0 then 0 else OMA.S_oeis_a216359.gchoose t k.toNat

lemma bin_negative (t k : ℤ) (hk : k < 0) : bin t k = 0 := by simp [bin, hk]

lemma bin_nat (t : ℤ) (k : ℕ) : bin t k = OMA.S_oeis_a216359.gchoose t k := by
  simp [bin]

lemma gchoose_eq (t : ℤ) (k : ℕ) :
    OMA.S_oeis_a216359.gchoose t k = Ring.choose (t : ℚ) k := by
  unfold OMA.S_oeis_a216359.gchoose
  have h := Ring.descPochhammer_eq_factorial_smul_choose (t : ℚ) k
  have hv : (descPochhammer ℤ k).smeval (t : ℚ) =
      (descPochhammer ℚ k).eval (t : ℚ) := by
    rw [← Polynomial.eval₂_smulOneHom_eq_smeval]
    rw [← Polynomial.eval_map]
    simp
  rw [hv, nsmul_eq_mul] at h
  have hf : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  apply (div_eq_iff hf).2
  nlinarith

lemma bin_zero_right (t : ℤ) : bin t 0 = 1 := by
  rw [show (0 : ℤ) = (0 : ℕ) by rfl, bin_nat, gchoose_eq]
  exact Ring.choose_zero_right _

lemma bin_zero_left {k : ℤ} (h : 0 < k) : bin 0 k = 0 := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt h)
  rw [bin_nat, gchoose_eq]
  exact Ring.choose_zero_pos ℚ (by exact_mod_cast h)

lemma bin_pascal (t k : ℤ) : bin (t+1) k = bin t k + bin t (k-1) := by
  by_cases hk : k < 0
  · simp [bin_negative _ _ hk, bin_negative _ _ (by omega : k-1 < 0)]
  · have hk0 : 0 ≤ k := by omega
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    cases n with
    | zero => simp [bin_zero_right, bin_negative t (-1) (by norm_num)]
    | succ n =>
      have he : ((n+1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
      rw [he, bin_nat, bin_nat, bin_nat, gchoose_eq, gchoose_eq, gchoose_eq]
      simpa [add_comm] using Ring.choose_succ_succ (t : ℚ) n

lemma bin_lower (t k : ℤ) : (t : ℚ) * bin (t-1) (k-1) = (k : ℚ)*bin t k := by
  by_cases hk : k < 0
  · simp [bin_negative _ _ hk, bin_negative _ _ (by omega : k-1 < 0)]
  · have hk0 : 0 ≤ k := by omega
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    cases n with
    | zero => simp [bin_negative (t-1) (-1) (by norm_num)]
    | succ n =>
      have he : ((n+1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
      rw [he, bin_nat, bin_nat, gchoose_eq, gchoose_eq]
      have hh := Ring.choose_smul_choose (t : ℚ) (n := n+1) (k := 1) (by omega)
      simpa [nsmul_eq_mul, Ring.choose_one_right, mul_comm] using hh.symm

end BalaCoeff
namespace BalaCoeff

open PowerSeries Finset OMA.S_oeis_a216359

private noncomputable def kernel (t k l : ℤ) : ℚ :=
  bin t k * bin t l - 2 * bin (t-1) (k-1) * bin t l +
    bin t k * bin (t-1) (l-1)

private lemma tensor_step (a b k l : ℤ) :
    bin (a+1) k * bin (b+1) l =
      bin a k * bin b l + bin a (k-1) * bin b l +
      bin a k * bin b (l-1) + bin a (k-1) * bin b (l-1) := by
  rw [bin_pascal a k,bin_pascal b l]
  ring

private lemma kernel_step (t k l : ℤ) :
    kernel (t+1) k l = kernel t k l + kernel t (k-1) l +
      kernel t k (l-1) + kernel t (k-1) (l-1) := by
  have h0 := tensor_step t t k l
  have h1 := tensor_step (t-1) t (k-1) l
  have h2 := tensor_step t (t-1) k (l-1)
  simp only [sub_add_cancel] at h1 h2
  simp only [kernel,add_sub_cancel_right]
  linear_combination h0 - 2*h1 + h2

private noncomputable def W (r k l : ℤ) := kernel (r+2*k-l) k l

private lemma W_step (r k l : ℤ) : W (r+1) k l = W r k l +
    W (r+2) (k-1) l + W (r-1) k (l-1) + W (r+1) (k-1) (l-1) := by
  unfold W
  convert kernel_step (r+2*k-l) k l using 1 <;> ring_nf

private lemma WnegL (r k l : ℤ) (h : k < 0) : W r k l = 0 := by
  simp [W,kernel,bin_negative _ _ h,bin_negative _ _ (show k-1<0 by omega)]

private lemma WnegR (r k l : ℤ) (h : l < 0) : W r k l = 0 := by
  simp [W,kernel,bin_negative _ _ h,bin_negative _ _ (show l-1<0 by omega)]

private lemma kernel_mul (t k l : ℤ) :
    (t:ℚ)*kernel t k l = (t-2*k+l : ℤ) * (bin t k * bin t l : ℚ) := by
  unfold kernel
  push_cast
  linear_combination -2*bin t l * bin_lower t k + bin t k * bin_lower t l

private lemma Wzero (k l : ℕ) (h : 0<k+l) : W 0 k l = 0 := by
  let t : ℤ := 2*k-l
  change kernel (0+2*(k:ℤ)-l) k l = 0
  rw [zero_add]
  change kernel t k l = 0
  by_cases ht : t=0
  · have hk : 0 < (k:ℤ) := by dsimp [t] at ht; omega
    have hl : 0 < (l:ℤ) := by dsimp [t] at ht; omega
    simp [ht,kernel,bin_zero_left hk,bin_zero_left hl]
  · have hh := kernel_mul t k l
    rw [show t-2*(k:ℤ)+l=0 by dsimp [t]; omega] at hh
    simp only [Int.cast_zero,zero_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast ht)

private noncomputable def series (f : ℤ → ℤ → ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ∑ k ∈ range (n+1), f k ((n:ℤ)-k)

private lemma shiftL (f : ℤ → ℤ → ℚ) (hf : ∀ l, f (-1) l = 0) :
    series (fun k l => f (k-1) l) = X*series f := by
  ext n
  cases n with
  | zero => simp [series, coeff_zero_eq_constantCoeff_apply, hf]
  | succ n =>
    rw [coeff_succ_X_mul]
    simp only [series,coeff_mk]
    rw [sum_range_succ']
    simp [hf,Nat.cast_add,Nat.cast_one,add_sub_add_right_eq_sub]

private lemma shiftR (f : ℤ → ℤ → ℚ) (hf : ∀ k, f k (-1) = 0) :
    series (fun k l => f k (l-1)) = X*series f := by
  ext n
  cases n with
  | zero => simp [series, coeff_zero_eq_constantCoeff_apply, hf]
  | succ n =>
    rw [coeff_succ_X_mul]
    simp only [series,coeff_mk]
    rw [sum_range_succ]
    simp [hf,Nat.cast_add,Nat.cast_one,show ∀ x : ℤ, (n:ℤ)+1-x-1=n-x by intro; omega]

private noncomputable abbrev D (r : ℤ) := series (W r)

private lemma Dstep (r : ℤ) :
    D (r+1) = D r + X*D (r+2) + X*D (r-1) + X*(X*D (r+1)) := by
  have hl (j : ℤ) := shiftL (W j) (fun l => WnegL j (-1) l (by decide))
  have hr (j : ℤ) := shiftR (W j) (fun k => WnegR j k (-1) (by decide))
  have hb := shiftL (fun k l => W (r+1) k (l-1))
    (fun l => WnegL (r+1) (-1) (l-1) (by decide))
  rw [← hr (r+1), ← hb, ← hl (r+2), ← hr (r-1)]
  ext n
  simp only [D,series,coeff_mk,map_add, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => W_step r _ _

private lemma Dzero : D 0 = 1 := by
  ext n
  cases n with
  | zero => simp [D,series,W,kernel,bin_zero_right,bin_negative _ _ (by decide : (-1:ℤ)<0)]
  | succ n =>
    rw [coeff_one,if_neg (by omega)]
    simp only [D,series,coeff_mk]
    apply sum_eq_zero
    intro k hk
    have hk' := mem_range.mp hk
    rw [show ((n+1:ℕ):ℤ)-(k:ℤ) = ((n+1-k:ℕ):ℤ) by omega]
    exact Wzero k (n+1-k) (by omega)

end BalaCoeff
namespace BalaCoeff

open PowerSeries Finset OMA.S_oeis_a216359

private lemma powers_eq (A : PowerSeries ℚ) (hc : constantCoeff A=1)
    (he : A^2=(1+X*A^2)*(A+X)) : D 1 = A := by
  have hunit : IsUnit A := isUnit_iff_constantCoeff.mpr (by rw [hc]; exact isUnit_one)
  let u := hunit.unit
  let U (j : ℤ) : PowerSeries ℚ := ↑(u^j)
  have Uadd (a b : ℤ) : U (a+b) = U a * U b := by simp [U,zpow_add]
  have Uone : U 1=A := by simp [U,u]
  have Uzero : U 0=1 := by simp [U]
  have Utwo : U 2=A^2 := by rw [show (2:ℤ)=1+1 by decide,Uadd,Uone,pow_two]
  have Uthree : U 3=A^3 := by rw [show (3:ℤ)=2+1 by decide,Uadd,Utwo,Uone]; ring
  have eq0 : U 2 = U 1+X*U 3+X*U 0+X*(X*U 2) := by
    rw [Utwo,Uone,Uthree,Uzero]
    linear_combination he
  have Ustep (r : ℤ) :
      U (r+1)=U r+X*U (r+2)+X*U (r-1)+X*(X*U (r+1)) := by
    have h := congrArg (fun x => x * U (r-1)) eq0
    simp only [add_mul,mul_assoc,←Uadd] at h
    convert h using 1 <;> ring_nf
  let E (r : ℤ) := D r - U r
  have Ezero : E 0=0 := by simp [E,Dzero,Uzero]
  have Estep (r : ℤ) : E (r+1)=E r + X*(E (r+2)+E (r-1)+X*E (r+1)) := by
    dsimp [E]
    linear_combination Dstep r - Ustep r
  have hall (n : ℕ) : ∀ r, coeff n (E r)=0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hs (r : ℤ) : coeff n (E (r+1)) = coeff n (E r) := by
        conv_lhs => rw [Estep r,map_add]
        cases n with
        | zero => simp
        | succ n =>
          rw [coeff_succ_X_mul,map_add,map_add,ih n (by omega),ih n (by omega)]
          cases n with
          | zero => simp
          | succ n => rw [coeff_succ_X_mul,ih n (by omega)]; simp
      intro r
      refine Int.inductionOn' (motive := fun x => coeff n (E x)=0) r 0 ?_ ?_ ?_
      · rw [Ezero,map_zero]
      · intro i _ hi
        exact (hs i).trans hi
      · intro i _ hi
        have hs' := hs (i-1)
        rw [sub_add_cancel] at hs'
        exact hs'.symm.trans hi
  have hE : E 1=0 := by ext n; simpa using hall n 1
  exact (sub_eq_zero.mp hE).trans Uone

end BalaCoeff

theorem OMA.solution : type_of% @OMA.S_oeis_a216359.main := by
  intro A hA he n hn
  rw [←BalaCoeff.powers_eq A hA he]
  simp only [BalaCoeff.D,BalaCoeff.series,PowerSeries.coeff_mk,OMA.S_oeis_a216359.bala]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by simpa using hk
  let t : ℤ := -(n:ℤ)+3*k+1
  have ht : t≠0 := by dsimp [t]; omega
  have hl : (n:ℤ)-k=((n-k:ℕ):ℤ) := by omega
  have hw := BalaCoeff.kernel_mul t k (n-k : ℕ)
  rw [show t-2*(k:ℤ)+(n-k:ℕ)=1 by dsimp [t]; omega] at hw
  simp only [Int.cast_one,one_mul,BalaCoeff.bin_nat] at hw
  change BalaCoeff.kernel (1+2*(k:ℤ)-((n:ℤ)-k)) k ((n:ℤ)-k) = _ / (t:ℚ)
  rw [show 1+2*(k:ℤ)-((n:ℤ)-k)=t by dsimp [t]; ring,hl]
  apply (eq_div_iff (by exact_mod_cast ht)).2
  simpa only [mul_comm (BalaCoeff.kernel _ _ _) _] using hw
