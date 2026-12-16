import OMAStatements.S_oeis_a374606

-- Problem: A374606: a(n) = Sum_{k = 0..n} binomial(n, k)^2*binomial(n+k, k)*binomial(3*n+2*k+1, n).
-- Upstream: formal-conjectures statements/oeis-a374606.lean:0 (declaration OMA.S_oeis_a374606.main)
-- Credit: @Medrov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Sequence and conjecture: Peter Bala, https://oeis.org/A374606.
-- Lean statement: azmiozgen. Proof and specialization: Medrov using Codex.
-- Sources of the two classical transformations proved here: Euler, NIST DLMF
-- https://dlmf.nist.gov/15.8.E1 and F. J. W. Whipple, https://dlmf.nist.gov/16.4.E14.

namespace A374Hyper

open Finset

def rise (x : ℚ) (k : ℕ) : ℚ := ∏ u ∈ range k, (x + u)

lemma rise_zero (x : ℚ) : rise x 0 = 1 := by simp [rise]

lemma rise_succ (x : ℚ) (k : ℕ) : rise x (k+1) = rise x k * (x+k) := by
  simp [rise, prod_range_succ]

lemma rise_shift (x : ℚ) (k : ℕ) : x * rise (x+1) k = rise x k * (x+k) := by
  induction k with
  | zero => simp [rise_zero]
  | succ k ih =>
    rw [rise_succ, ← mul_assoc, ih, rise_succ]
    push_cast
    ring

def H (a b d : ℚ) (k : ℕ) : ℚ := rise a k * rise b k / rise d k

lemma H_shift (a b d : ℚ) (k : ℕ) :
    (a/d) * H (a+1) b (d+1) k = ((a+k)/(d+k)) * H a b d k := by
  unfold H
  calc
    _ = (a * rise (a+1) k * rise b k) / (d * rise (d+1) k) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by
      rw [rise_shift, rise_shift]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

lemma H_step (a b d : ℚ) (hd : 0 < d) (k : ℕ) :
    H a b d (k+1) = (k+a)*H a b d k + (b-d)*((a/d)*H (a+1) b (d+1) k) := by
  rw [H_shift]
  have he : (d + (k : ℚ)) ≠ 0 := ne_of_gt (by positivity)
  calc
    H a b d (k+1) = H a b d k * (a+k) * (b+k) / (d+k) := by
      simp only [H, rise_succ, div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by field_simp; ring

lemma sum_pascal (m : ℕ) (f : ℕ → ℚ) :
    (∑ j ∈ range (m+2), ((m+1).choose j : ℚ) * f j)
      = ∑ j ∈ range (m+1), (m.choose j : ℚ) * (f j + f (j+1)) := by
  have ht : (∑ j ∈ range (m+1), (m.choose (j+1) : ℚ) * f (j+1)) + f 0
      = ∑ j ∈ range (m+1), (m.choose j : ℚ) * f j := by
    rw [sum_range_succ _ m, sum_range_succ' (fun j => (m.choose j : ℚ) * f j) m]
    simp
  rw [sum_range_succ' (fun j => ((m+1).choose j : ℚ) * f j) (m+1)]
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, sum_add_distrib,
    Nat.choose_zero_right, Nat.cast_one, one_mul, mul_add]
  linarith

def E (a b d : ℚ) (m : ℕ) : ℚ :=
  ∑ j ∈ range (m+1), (m.choose j : ℚ) * (H a b d j * rise (d-a-b) (m-j))

lemma E_step (a b d : ℚ) (hd : 0 < d) (m : ℕ) :
    E a b d (m+1) = (m+d-b)*E a b d m + a*(b-d)/d*E (a+1) b (d+1) m := by
  unfold E
  rw [sum_pascal]
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have hk : j ≤ m := by have := mem_range.mp hj; omega
  rw [show m+1-j = (m-j)+1 by omega, show m+1-(j+1) = m-j by omega,
      rise_succ, H_step _ _ _ hd, show d+1-(a+1)-b=d-a-b by ring]
  push_cast [Nat.cast_sub hk]
  ring

lemma E_value (a b d : ℚ) (hd : 0 < d) (m : ℕ) : E a b d m = H (d-b) (d-a) d m := by
  induction m generalizing a b d with
  | zero => simp [E, H, rise_zero]
  | succ m ih =>
    rw [E_step _ _ _ hd, ih _ _ _ hd, ih _ _ _ (by positivity), H_step _ _ _ hd]
    rw [show d+1-b=d-b+1 by ring, show d+1-(a+1)=d-a by ring]
    ring

lemma euler (a b d : ℚ) (hd : 0 < d) (m : ℕ) :
    (∑ j ∈ range (m+1), (m.choose j : ℚ) * (rise a j * rise b j / rise d j) *
      rise (d-a-b) (m-j)) = rise (d-a) m * rise (d-b) m / rise d m := by
  simpa only [E, H, ← mul_assoc, mul_comm (rise (d-b) m) (rise (d-a) m)] using
    E_value a b d hd m

end A374Hyper

namespace A374Hyper

lemma rise_pos_choose (n k : ℕ) :
    rise ((n : ℚ) + 1) k = (k.factorial : ℚ) * (n+k).choose k := by
  rw [← Nat.cast_mul, ← Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
  unfold rise
  apply Finset.prod_congr rfl
  intro u _
  push_cast
  rfl

lemma rise_unit (k : ℕ) : rise 1 k = k.factorial := by
  simpa using rise_pos_choose 0 k

lemma rise_neg_choose (n k : ℕ) (hk : k ≤ n) :
    rise (-(n : ℚ)) k = (-1 : ℚ)^k * ((k.factorial : ℚ) * n.choose k) := by
  rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_prod_range, Nat.cast_prod,
    show (-1 : ℚ)^k = ∏ _i ∈ Finset.range k, (-1 : ℚ) by simp, ← Finset.prod_mul_distrib]
  unfold rise
  apply Finset.prod_congr rfl
  intro u hu
  rw [Nat.cast_sub (by have := Finset.mem_range.mp hu; omega)]
  ring

lemma choose_over_fac (n k : ℕ) (h : k ≤ n) :
    (n.choose k : ℚ) / n.factorial = 1 / ((k.factorial : ℚ) * (n-k).factorial) := by
  have hfac := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_factorial_mul_factorial h)
  push_cast at hfac
  field_simp
  linarith only [hfac]

lemma prefix_cut (n m : ℕ) (h : m ≤ n) (f : ℕ → ℚ) :
    (∑ i ∈ Finset.range (n+1), if i ≤ m then f i else 0) =
       ∑ i ∈ Finset.range (m+1), f i := by
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

lemma triangle_rev (n : ℕ) (f : ℕ → ℕ → ℚ) :
    (∑ j ∈ Finset.range (n+1), ∑ k ∈ Finset.range (j+1), f j k) =
    ∑ k ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n-k+1), f (n-i) k := by
  calc
    _ = ∑ j ∈ Finset.range (n+1), ∑ k ∈ Finset.range (n+1),
          if k ≤ j then f j k else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      exact (prefix_cut n j (by have := Finset.mem_range.mp hj; omega) _).symm
    _ = ∑ k ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n+1),
          if k ≤ j then f j k else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
      rw [← Finset.sum_range_reflect (fun j => if k ≤ j then f j k else 0) (n+1)]
      simp only [Nat.add_sub_cancel]
      rw [← prefix_cut n (n-k) (Nat.sub_le _ _) (fun i => f (n-i) k)]
      apply Finset.sum_congr rfl
      intro i hi
      have hin : i ≤ n := by have := Finset.mem_range.mp hi; omega
      by_cases h : k ≤ n-i
      · simp [h, show i ≤ n-k by omega]
      · simp [h, show ¬i ≤ n-k by omega]

lemma square_convolution (n m : ℕ) (hm : m ≤ n) :
    (∑ i ∈ Finset.range (m+1), (n.choose i : ℚ)^2 *
      (rise (2*(n:ℚ)+1) (m-i) / (m-i).factorial)) = ((n+m).choose m : ℚ)^2 := by
  have he := euler (-(n:ℚ)) (-(n:ℚ)) 1 (by norm_num) m
  rw [show (1:ℚ)-(-↑n)-(-↑n) = 2*↑n+1 by ring,
    show (1:ℚ)-(-↑n) = ↑n+1 by ring, rise_pos_choose, rise_unit] at he
  apply (mul_left_cancel₀ (by positivity : (m.factorial : ℚ) ≠ 0))
  rw [Finset.mul_sum]
  calc
    _ = ∑ i ∈ Finset.range (m+1), (m.choose i : ℚ) *
            (rise (-(n:ℚ)) i * rise (-(n:ℚ)) i / rise 1 i) *
            rise (2*(n:ℚ)+1) (m-i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have him : i ≤ m := by have := Finset.mem_range.mp hi; omega
      rw [rise_neg_choose n i (by omega), rise_unit]
      have hfac := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_factorial_mul_factorial him)
      push_cast at hfac
      have hsign : ((-1 : ℚ)^i)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
      rw [← hfac]
      calc
        _ = (m.choose i : ℚ) * (i.factorial : ℚ) * (n.choose i : ℚ)^2 * rise (2*(n:ℚ)+1) (m-i) := by
          field_simp
        _ = _ := by
          field_simp
          linear_combination -(m.choose i : ℚ) * (n.choose i : ℚ)^2 * rise (2*(n:ℚ)+1) (m-i) * hsign
    _ = _ := by rw [he]; field_simp

lemma sears (n : ℕ) (b c d : ℚ) (hd : 0 < d)
    (hbal : b + c - d = 2 * (n : ℚ) + 1) :
    (∑ j ∈ Finset.range (n+1), (n.choose j : ℚ)^2 *
      (rise b j * rise c j / rise d j) / j.factorial) =
    ∑ j ∈ Finset.range (n+1), ((2*n-j).choose n : ℚ)^2 *
      (rise (d-b) j * rise (d-c) j / rise d j) / j.factorial := by
  let v (k : ℕ) := rise (d-b) k * rise (d-c) k / rise d k
  let u (j k : ℕ) := (n.choose j : ℚ)^2 * v k * (rise (2*(n:ℚ)+1) (j-k)) *
    ((j.choose k : ℚ) / j.factorial)
  have expn (j : ℕ) : (n.choose j : ℚ)^2 * (rise b j * rise c j / rise d j) / j.factorial =
      ∑ k ∈ Finset.range (j+1), u j k := by
    have he := euler (d-b) (d-c) d hd j
    rw [show d-(d-b)-(d-c) = 2*(n:ℚ)+1 by linarith, sub_sub_cancel, sub_sub_cancel] at he
    rw [← he, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [u, v]
    ring
  simp_rw [expn]
  rw [triangle_rev]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
  have hbin : (n + (n-k)).choose (n-k) = (2*n-k).choose n := by
    rw [show n+(n-k)=2*n-k by omega]
    apply Nat.choose_symm_of_eq_add
    omega
  calc
    _ = ∑ i ∈ Finset.range (n-k+1), (v k / k.factorial) * ((n.choose i : ℚ)^2 *
        (rise (2*(n:ℚ)+1) (n-k-i) / (n-k-i).factorial)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hik : i ≤ n-k := by have := Finset.mem_range.mp hi; omega
      dsimp only [u]
      rw [Nat.choose_symm (by omega : i ≤ n), choose_over_fac (n-i) k (by omega),
        show n-i-k = n-k-i by omega]
      ring
    _ = _ := by
      rw [← Finset.mul_sum, square_convolution n (n-k) (Nat.sub_le _ _), hbin]
      dsimp [v]
      ring

end A374Hyper

namespace A374Bridge

open Finset A374Hyper OMA.S_oeis_a374606

def fac (n : ℕ) : ℚ := n.factorial

lemma fac_pos (n : ℕ) : 0 < fac n := by unfold fac; exact_mod_cast Nat.factorial_pos n

lemma fac_ne (n : ℕ) : fac n ≠ 0 := (fac_pos n).ne'

lemma fac_step (n : ℕ) : fac (n+1) = fac n * ((n:ℚ)+1) := by
  unfold fac
  rw [Nat.factorial_succ]
  push_cast
  ring

lemma choose_fac (a b : ℕ) (h : b ≤ a) :
    (a.choose b : ℚ) = fac a / (fac b * fac (a-b)) := by
  apply (eq_div_iff (mul_ne_zero (fac_ne _) (fac_ne _))).2
  rw [← mul_assoc]
  unfold fac
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

lemma bridge_step (x : ℚ) (k : ℕ) : rise x (k+1) = rise x k * (x+k) := by
  simp [rise,prod_range_succ]

lemma bridge_pos (x : ℚ) (hx : 0 < x) (k : ℕ) : 0 < rise x k := by
  unfold rise
  apply prod_pos
  intro i hi
  positivity

lemma bridge_nat (a k : ℕ) : rise ((a:ℚ)+1) k = fac (a+k) / fac a := by
  induction k with
  | zero => simp [rise,fac_ne]
  | succ k ih =>
    rw [bridge_step,ih,show a+(k+1)=a+k+1 by omega,fac_step]
    push_cast
    ring

lemma bridge_double (x : ℚ) (k : ℕ) :
    rise (x/2) k * rise ((x+1)/2) k = rise x (2*k) / 4^k := by
  induction k with
  | zero => simp [rise]
  | succ k ih =>
    have e := congrArg (fun q : ℚ => q * ((x/2+(k:ℚ))*((x+1)/2+(k:ℚ)))) ih
    rw [bridge_step (x/2),bridge_step ((x+1)/2),show 2*(k+1)=2*k+1+1 by omega,
      bridge_step x,bridge_step x,pow_succ]
    push_cast
    field_simp at e ⊢
    linear_combination 4 * e

lemma bridge_neg (n k : ℕ) (hk : k ≤ n) :
    rise (-(n:ℚ)) k = (-1:ℚ)^k * fac n / fac (n-k) := by
  induction k with
  | zero => simp [rise,fac_ne]
  | succ k ih =>
    have hk' : k < n := by omega
    rw [bridge_step,ih (by omega),pow_succ,show n-k=(n-(k+1))+1 by omega,fac_step]
    have he : ((n-(k+1):ℕ):ℚ) = n-k-1 := by
      rw [Nat.cast_sub hk]
      push_cast
      ring
    rw [he]
    have hne : (n:ℚ)-k ≠ 0 := by exact sub_ne_zero.mpr (by exact_mod_cast hk'.ne')
    simp only [sub_add_cancel]
    field_simp [fac_ne,hne]
    ring

lemma bridge_neg_zero (n k : ℕ) (h : n < k) : rise (-(n:ℚ)) k=0 := by
  unfold rise
  apply prod_eq_zero (Finset.mem_range.mpr h : n ∈ range k)
  ring

lemma middle (n k : ℕ) (x : ℚ) :
    (rise (x/2) k * rise ((x+1)/2) k / rise ((2*(n:ℚ)+3)/2) k) / k.factorial =
    (rise x (2*k) / rise ((2*(n:ℚ)+2)) (2*k)) * ((n+k).choose k : ℚ) := by
  have hn : 0 < rise ((2*(n:ℚ)+3)/2) k := bridge_pos _ (by positivity) _
  have hnd : 0 < rise (2*(n:ℚ)+2) (2*k) := bridge_pos _ (by positivity) _
  have hpow : (4:ℚ)^k ≠ 0 := by positivity
  have hb := bridge_double (2*(n:ℚ)+2) k
  rw [show (2*(n:ℚ)+2)/2 = (n:ℚ)+1 by ring,
      show (2*(n:ℚ)+2+1)/2=(2*(n:ℚ)+3)/2 by ring,bridge_nat] at hb
  rw [bridge_double x,choose_fac (n+k) k (by omega),show n+k-k=n by omega]
  change _ / fac k = _
  have ratio (u v dd f a b c : ℚ) (hv : v ≠ 0) (hd : dd ≠ 0) (hf : f ≠ 0)
      (hb0 : b ≠ 0) (hc : c ≠ 0) (rel : a/b*dd=v/f) :
      u/f/dd/c = u/v * (a/(c*b)) := by
    field_simp [hv,hd,hf,hb0,hc] at rel ⊢
    linear_combination -u * rel
  exact ratio _ _ _ _ _ _ _ hnd.ne' hn.ne' hpow (fac_ne _) (fac_ne _) hb

lemma upper (n k : ℕ) :
    ((3*n+1).choose n : ℚ) *
      (rise (3*(n:ℚ)+2) (2*k) / rise (2*(n:ℚ)+2) (2*k)) =
    ((3*n+2*k+1).choose n : ℚ) := by
  rw [show 3*(n:ℚ)+2=((3*n+1:ℕ):ℚ)+1 by push_cast;ring,
    show 2*(n:ℚ)+2=((2*n+1:ℕ):ℚ)+1 by push_cast;ring,
    bridge_nat,bridge_nat,choose_fac _ _ (by omega),choose_fac _ _ (by omega)]
  rw [show 3*n+1-n=2*n+1 by omega,show 3*n+2*k+1-n=2*n+1+2*k by omega,
    show 3*n+2*k+1=3*n+1+2*k by omega]
  field_simp [fac_ne]

lemma lower (n k : ℕ) (hk : 2*k ≤ n) :
    ((3*n+1).choose n : ℚ) *
      (rise (-(n:ℚ)) (2*k) / rise (2*(n:ℚ)+2) (2*k)) =
    ((3*n+1).choose (n-2*k) : ℚ) := by
  rw [show 2*(n:ℚ)+2=((2*n+1:ℕ):ℚ)+1 by push_cast;ring,
    bridge_nat,bridge_neg _ _ hk,choose_fac _ _ (by omega),choose_fac _ _ (by omega)]
  rw [pow_mul, show (-1:ℚ)^2 = 1 by norm_num, one_pow, one_mul,
    show 3*n+1-n=2*n+1 by omega,show 3*n+1-(n-2*k)=2*n+1+2*k by omega]
  field_simp [fac_ne]

lemma leftTerm (n k : ℕ) :
    ((3*n+1).choose n : ℚ) *
      ((n.choose k : ℚ)^2 * (rise ((3*(n:ℚ)+2)/2) k * rise ((3*(n:ℚ)+3)/2) k /
      rise ((2*(n:ℚ)+3)/2) k) / k.factorial) =
      (n.choose k : ℚ)^2 * (n+k).choose k * (3*n+2*k+1).choose n := by
  rw [show (3*(n:ℚ)+3)/2=(3*(n:ℚ)+2+1)/2 by ring,mul_div_assoc, middle]
  linear_combination (n.choose k : ℚ)^2 * ((n+k).choose k : ℚ) * (upper n k)

lemma rightTerm (n k : ℕ) :
    ((3*n+1).choose n : ℚ) *
      (((2*n-k).choose n : ℚ)^2 *
       (rise ((2*(n:ℚ)+3)/2-(3*(n:ℚ)+2)/2) k * rise ((2*(n:ℚ)+3)/2-(3*(n:ℚ)+3)/2) k /
       rise ((2*(n:ℚ)+3)/2) k) / k.factorial) =
    if 2*k ≤ n then ((2*n-k).choose n : ℚ)^2 * (3*n+1).choose (n-2*k) * (n+k).choose k else 0 := by
  rw [show (2*(n:ℚ)+3)/2-(3*(n:ℚ)+2)/2=(-(n:ℚ)+1)/2 by ring,
      show (2*(n:ℚ)+3)/2-(3*(n:ℚ)+3)/2=(-(n:ℚ))/2 by ring,
      mul_comm (rise _ k) (rise _ k),mul_div_assoc, middle]
  by_cases hk : 2*k ≤ n
  · rw [if_pos hk]
    linear_combination (((2*n-k).choose n : ℚ)^2 * ((n+k).choose k : ℚ)) * (lower n k hk)
  · rw [if_neg hk,bridge_neg_zero _ _ (by omega)]
    ring

lemma transform_with (n : ℕ)
    (hw : (∑ j ∈ range (n+1), (n.choose j : ℚ)^2 *
      (rise ((3*(n:ℚ)+2)/2) j * rise ((3*(n:ℚ)+3)/2) j / rise ((2*(n:ℚ)+3)/2) j) / j.factorial) =
      ∑ j ∈ range (n+1), ((2*n-j).choose n : ℚ)^2 *
        (rise ((2*(n:ℚ)+3)/2-(3*(n:ℚ)+2)/2) j * rise ((2*(n:ℚ)+3)/2-(3*(n:ℚ)+3)/2) j /
        rise ((2*(n:ℚ)+3)/2) j) / j.factorial) :
    a n = ∑ k ∈ range (n/2+1), ((2*n-k).choose n)^2 * (3*n+1).choose (n-2*k) * (n+k).choose k := by
  have he := congrArg (fun v : ℚ => ((3*n+1).choose n : ℚ) * v) hw
  rw [mul_sum,mul_sum] at he
  simp_rw [leftTerm,rightTerm] at he
  have filt : ((range (n+1)).filter (fun k => 2*k ≤ n)) = range (n/2+1) := by
    ext k
    simp only [mem_filter,mem_range]
    omega
  rw [← Finset.sum_filter,filt] at he
  unfold a
  exact_mod_cast he

lemma transform (n : ℕ) : a n =
    ∑ k ∈ range (n/2+1), ((2*n-k).choose n)^2 * (3*n+1).choose (n-2*k) * (n+k).choose k := by
  apply transform_with n
  exact A374Hyper.sears n ((3*(n:ℚ)+2)/2) ((3*(n:ℚ)+3)/2) ((2*(n:ℚ)+3)/2)
    (by positivity) (by ring)

end A374Bridge

namespace A374Factors

open Nat Finset OMA.S_oeis_a374606

def transformed (n : ℕ) : ℕ :=
  ∑ k ∈ range (n/2+1), (2*n-k).choose n ^ 2 * (3*n+1).choose (n-2*k) * (n+k).choose k

lemma choose_carry (p b r : ℕ) (hp : p.Prime) (hr : r < p)
    (hrem : b % p < r) : p ∣ b.choose r := by
  let : Fact p.Prime := ⟨hp⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=b) (k:=r)
  rw [Nat.mod_eq_of_lt hr, Nat.choose_eq_zero_of_lt hrem, zero_mul] at h
  exact Nat.modEq_zero_iff_dvd.mp h

lemma bounds (p n : ℕ) (hp : p.Prime)
    (h : 2*(p:ℤ) + jacobiSym p 3 ≤ 3*n) (hn : n ≤ p-1) :
    n < p ∧ 2*p ≤ 3*n+1 := by
  have h0 := hp.two_le
  rcases jacobiSym.trichotomy (p:ℤ) 3 with h'|h'|h' <;> omega

lemma left_carry (p n k : ℕ) (hp : p.Prime) (hn : n < p)
    (hb : 2*p ≤ 3*n+1) (hk : k ≤ n/2) : p ∣ (2*n-k).choose n := by
  apply hp.dvd_choose hn <;> omega

lemma right_carry (p n k : ℕ) (hp : p.Prime) (hn : n < p)
    (hb : 2*p ≤ 3*n+1) (hk : k ≤ n/2) :
    p ∣ (3*n+1).choose (n-2*k) ∨ p ∣ (n+k).choose k := by
  by_cases h : p ≤ n+k
  · exact Or.inr (hp.dvd_choose (by omega) (by omega) h)
  · apply Or.inl
    apply choose_carry p _ _ hp (by omega)
    have e : 3*n+1 = (3*n+1-2*p)+2*p := by omega
    have lt : 3*n+1-2*p < p := by omega
    calc
      (3*n+1)%p = (3*n+1-2*p)%p := by
        conv_lhs => rw [e, Nat.add_mul_mod_self_right]
      _ = 3*n+1-2*p := Nat.mod_eq_of_lt lt
      _ < n-2*k := by omega

lemma cube (p n : ℕ) (hp : p.Prime) (hn : n < p) (hb : 2*p ≤ 3*n+1) :
    p^3 ∣ transformed n := by
  apply Finset.dvd_sum
  intro k hk
  have hk' : k ≤ n/2 := by have := mem_range.mp hk; omega
  have h1 := pow_dvd_pow_of_dvd (left_carry p n k hp hn hb hk') 2
  have h2 : p ∣ (3*n+1).choose (n-2*k) * (n+k).choose k :=
    hp.dvd_mul.mpr (right_carry p n k hp hn hb hk')
  simpa only [pow_succ p 2,mul_assoc] using Nat.mul_dvd_mul h1 h2

lemma solution_of_transform (he : ∀ n, a n = transformed n) :
    type_of% @OMA.S_oeis_a374606.main := by
  intro p n hp h hn
  obtain ⟨hn',hb⟩ := bounds p n hp h hn
  rw [he]
  exact cube p n hp hn' hb

end A374Factors

theorem OMA.solution : type_of% @OMA.S_oeis_a374606.main := by
  exact A374Factors.solution_of_transform A374Bridge.transform
