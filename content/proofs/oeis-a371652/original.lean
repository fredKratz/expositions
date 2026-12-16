import OMAStatements.S_oeis_a371652

/-! Proof of Zhi-Wei Sun’s OEIS A371652 conjecture. Registered statement by @azmiozgen.
The finite-difference certificate `flux` converts the weighted partial sum to a strip of
binomial squares. Vandermonde expansion and the hockey-stick identity reduce its exact
normalization to `indexInt`, where 2(m+j+1)-2j-(2m+1)=1 supplies an integer witness.
Credit: @my-other-github-account. Replay: tools/oma.sh check proofs/oeis-a371652.lean.
-/
namespace A371652Proof
open Finset
private def C (m k : ℕ) : ℚ := (m+k).choose m
private lemma cS (m k : ℕ) : C (m+1) k = C m k * (m+k+1) / (m+1) := by
  apply (eq_div_iff (by positivity)).2
  have h := Nat.add_one_mul_choose_eq (m+k) m
  unfold C
  rw [show m+1+k=m+k+1 by omega]
  push_cast
  exact_mod_cast (by nlinarith only [h] : (m+k+1).choose (m+1)*(m+1) = (m+k).choose m*(m+k+1))
private lemma cK (m k : ℕ) : C m (k+1) = C m k * (m+k+1) / (k+1) := by
  apply (eq_div_iff (by positivity)).2
  have h := Nat.choose_mul_succ_eq (m+k) m
  rw [show m+k+1-m=k+1 by omega] at h
  unfold C
  rw [show m+(k+1)=m+k+1 by omega]
  exact_mod_cast h.symm
private def B (m k : ℕ) : ℚ := (2*m+1)*C m m*(C m k)^2
private def Q (m k : ℕ) : ℚ := B m k*k^2*(2*k+3*(m+1))/(m+1)^3
private lemma flux (m k : ℕ) : B (m+1) k - B m k = Q m (k+1) - Q m k := by
  unfold Q B
  rw [cS m (m+1), cK m m, cS m k, cK m k]
  push_cast
  field_simp <;> ring
private lemma rectangle (m K : ℕ) :
    (∑ k ∈ range K, B (m+1) k) - (∑ k ∈ range K, B m k) = Q m K := by
  induction K with
  | zero => simp [Q]
  | succ k ih => rw [sum_range_succ, sum_range_succ]; linarith [flux m k]
private lemma square (m k : ℕ) : ((m+k).choose m)^2 =
    ∑ j ∈ range (m+1), ((m+k).choose (m+j))*((m+j).choose m)*(m.choose j) := by
  have v := Nat.add_choose_eq k m m
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.add_comm k m] at v
  conv_lhs => rw [sq]; lhs; rw [v]
  rw [Finset.sum_mul]
  apply sum_congr rfl; intro j hj
  have hj' := mem_range_succ_iff.mp hj
  rw [Nat.choose_symm hj', Nat.choose_mul (by omega : m ≤ m+j)]
  simp only [Nat.add_sub_cancel_left]
  ring

private lemma hockey (m j K : ℕ) : (∑ k ∈ range K, (m+k).choose (m+j)) = (m+K).choose (m+j+1) := by
  induction K with
  | zero => simp [Nat.choose_eq_zero_of_lt (by omega : m < m+j+1)]
  | succ k ih => rw [sum_range_succ, ih, ← Nat.add_assoc, Nat.choose_succ_succ']; omega
private def F (m : ℕ) : ℚ := m.factorial
private lemma fpos (m : ℕ) : 0 < F m := by unfold F; exact_mod_cast Nat.factorial_pos m
private lemma fs (m : ℕ) : F (m+1) = (m+1)*F m := by unfold F; simp [Nat.factorial_succ]
private lemma cfac (a b t : ℕ) (h : a=b+t) : (a.choose b : ℚ) = F a/(F b*F t) := by
  subst a; apply (eq_div_iff (mul_ne_zero (fpos _).ne' (fpos _).ne')).2
  unfold F; exact_mod_cast (by simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm, Nat.add_comm b t] using Nat.add_choose_mul_factorial_mul_factorial t b : (b+t).choose b*(b.factorial*t.factorial)=(b+t).factorial)
private lemma coeff (m j : ℕ) (hj : j ≤ m) :
  3*(2*(m:ℚ)+1)*((2*m).choose m : ℚ)*((3*m+2).choose (m+j+1) : ℚ)*(m.choose j : ℚ) =
  2*(m+1)*((3*m+3).choose (m+1) : ℚ)*((2*m+1).choose (m+j+1) : ℚ)*((2*m+1).choose j : ℚ) := by
  rw [cfac (2*m) m m (by omega), cfac (3*m+2) (m+j+1) (2*m+1-j) (by omega),
    cfac m j (m-j) (by omega), cfac (3*m+3) (m+1) (2*m+2) (by omega),
    cfac (2*m+1) (m+j+1) (m-j) (by omega), cfac (2*m+1) j (2*m+1-j) (by omega)]
  rw [show 3*m+3=(3*m+2)+1 by omega, show 2*m+2=(2*m+1)+1 by omega, fs (3*m+2), fs (2*m+1), fs (2*m), fs m]
  push_cast
  field_simp [ne_of_gt (fpos _)] <;> ring
private lemma indexMul (L r : ℕ) : ∃ b : ℤ, (r:ℤ)*L.choose r = L*b := by
  cases L with
  | zero => cases r <;> simp
  | succ L => cases r with
    | zero => exact ⟨0, by simp⟩
    | succ r => refine ⟨L.choose r, ?_⟩; exact_mod_cast (Nat.mul_comm _ _).trans (Nat.add_one_mul_choose_eq L r).symm
private lemma indexInt (m j : ℕ) : ∃ b : ℤ,
    (((2*m+1).choose (m+j+1):ℚ)*((m+j).choose m : ℚ)*((2*m+1).choose j : ℚ)) = (2*m+1:ℚ)*b := by
  obtain ⟨u,hu⟩ := indexMul (2*m+1) (m+j+1)
  obtain ⟨v,hv⟩ := indexMul (2*m+1) j
  push_cast at hu hv
  let A : ℤ := (2*m+1).choose (m+j+1)
  let J : ℤ := (2*m+1).choose j
  let M : ℤ := (m+j).choose m
  refine ⟨(2*u*J-2*v*A-A*J)*M, ?_⟩
  change ((A:ℚ)*(M:ℚ)*(J:ℚ)) = _
  have eq : A*M*J=(2*(m:ℤ)+1)*((2*u*J-2*v*A-A*J)*M) := by
    change ((m:ℤ)+j+1)*A=(2*m+1)*u at hu
    change (j:ℤ)*J=(2*m+1)*v at hv
    linear_combination 2*M*J*hu - 2*M*A*hv
  exact_mod_cast eq

private def term (n : ℕ) : ℚ := (145*(n:ℚ)^2+104*n+18)*C n n*(C n (2*n))^2/(2*n+1)
private lemma endpoint (m : ℕ) :
    9*(Q m (2*(m+1))+B (m+1) (2*(m+1))+B (m+1) (2*(m+1)+1)) = term (m+1) := by
  unfold Q B term
  rw [cK (m+1) (2*(m+1)), cS m (2*(m+1)), cS m (m+1), cK m m]
  push_cast
  field_simp <;> ring
private lemma strip (m : ℕ) : (∑ k ∈ range (m+1), term k) = 9 * ∑ k ∈ range (2*(m+1)), B m k := by
  induction m with
  | zero => norm_num [Finset.sum_range_succ, term,B,C]
  | succ m ih =>
    rw [sum_range_succ, ih, show 2*(m+1+1)=(2*(m+1)+1)+1 by omega, sum_range_succ, sum_range_succ]
    linarith [rectangle m (2*(m+1)), endpoint m]
private lemma squareSum (m K : ℕ) : (∑ k ∈ range K, ((m+k).choose m)^2) =
    ∑ j ∈ range (m+1), ((m+K).choose (m+j+1))*((m+j).choose m)*(m.choose j) := by
  simp_rw [square]; rw [sum_comm]; apply sum_congr rfl; intro j _
  rw [← sum_mul, ← sum_mul, hockey]

private lemma witness (m : ℕ) : ∃ z : ℤ, (∑ k ∈ range (m+1), term k) =
    6*(m+1:ℚ)*(2*m+1)*((3*(m+1)).choose (m+1):ℚ)*z := by
  choose z hz using indexInt m
  refine ⟨∑ j ∈ range (m+1), z j, ?_⟩
  rw [strip]; simp only [B, C, ← mul_sum]; rw [show m+m=2*m by omega]
  have hs := squareSum m (2*(m+1))
  rw [show m+2*(m+1)=3*m+2 by omega] at hs
  have hs' := congrArg (fun x : ℕ => (x:ℚ)) hs
  push_cast at hs'
  rw [hs',show 3*(m+1)=3*m+3 by omega]; push_cast
  simp only [mul_sum]; apply sum_congr rfl; intro j hj
  have hc := coeff m j (mem_range_succ_iff.mp hj)
  linear_combination 3*((m+j).choose m : ℚ)*hc + 6*(m+1)*((3*m+3).choose (m+1):ℚ)*(hz j)
end A371652Proof

open A371652Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a371652.main := by
  intro n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨z,hz⟩ := witness m
  refine ⟨z, ?_⟩
  unfold OMA.S_oeis_a371652.a
  have hp := Nat.choose_pos (by omega : m+1 ≤ 3*(m+1))
  push_cast
  have hpos : 0 < 2*((m:ℚ)+1)-1 := by linarith [Nat.cast_nonneg (α := ℚ) m]
  have hc : (0:ℚ) < (3*m.succ).choose m.succ := by exact_mod_cast hp
  apply (div_eq_iff (mul_ne_zero (mul_ne_zero (by positivity) hpos.ne') hc.ne')).2
  convert hz using 1
  · apply Finset.sum_congr rfl; intro k _
    simp [term,C,show k+k=2*k by omega,show k+2*k=3*k by omega]
  · push_cast; ring
