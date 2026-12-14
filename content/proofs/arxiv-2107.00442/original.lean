import OMAStatements.S_arxiv_2107_00442
/- Separating even and odd matrix indices gives four determinant recurrences.
For the already known shifted determinant recurrences see Allouche, Han and
Shallit, On some conjectures of P. Barry, equation (21), arXiv:2006.08909.
We derive all four from the matrix entries, then track their signs using
the runs in the binary expansion. -/
open OMA.S_arxiv_2107_00442 Matrix

private def mat (s n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => rueppel (i.val+j.val+s)

private theorem re (n : ℕ) : rueppel (2*n) = if n = 0 then 1 else 0 := by
  rw [rueppel.eq_def]
  split_ifs <;> first | rfl | omega | simp_all

private theorem ro (n : ℕ) : rueppel (2*n+1) = rueppel n := by
  rw [rueppel.eq_def]
  have hn : 2*n+1 ≠ 0 := by omega
  have hm : (2*n+1)%2 ≠ 0 := by omega
  rw [if_neg hn,if_neg hm]
  exact congrArg rueppel (by omega)

private def ev (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2*n) where
  toFun x := match x with
    | .inl i => ⟨2*i.val, by omega⟩
    | .inr i => ⟨2*i.val+1, by omega⟩
  invFun i := if h : i.val%2=0 then .inl ⟨i.val/2, by omega⟩ else .inr ⟨i.val/2, by omega⟩
  left_inv := by intro x; rcases x with x|x <;> simp <;> apply Fin.ext <;> dsimp <;> omega
  right_inv := by intro i; by_cases h : i.val % 2 = 0 <;> simp [h] <;> apply Fin.ext <;> dsimp <;> omega

private def od (n : ℕ) : Fin (n+1) ⊕ Fin n ≃ Fin (2*n+1) where
  toFun x := match x with
    | .inl i => ⟨2*i.val, by omega⟩
    | .inr i => ⟨2*i.val+1, by omega⟩
  invFun i := if h : i.val%2=0 then .inl ⟨i.val/2, by omega⟩ else .inr ⟨i.val/2, by omega⟩
  left_inv := by intro x; rcases x with x|x <;> simp <;> apply Fin.ext <;> dsimp <;> omega
  right_inv := by intro i; by_cases h : i.val % 2 = 0 <;> simp [h] <;> apply Fin.ext <;> dsimp <;> omega

private theorem offDet {n : ℕ} (X Y D : Matrix (Fin n) (Fin n) ℤ) :
    (fromBlocks D X Y 0).det = (-1)^n * X.det * Y.det := by
  let U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ := fromBlocks 1 1 0 1
  let V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ := fromBlocks 1 0 (-1) 1
  have huv : U.det = 1 := by simp [U, det_fromBlocks_zero₂₁]
  have hv : V.det = 1 := by simp [V, det_fromBlocks_zero₁₂]
  have h : U * V * U = fromBlocks 0 1 (-1) (0 : Matrix (Fin n) (Fin n) ℤ) := by
    simp [U,V,fromBlocks_multiply]
  have h₂ : (fromBlocks D X Y 0) * (U * V * U) = fromBlocks (-X) D 0 Y := by
    rw [h]; simp [fromBlocks_multiply]
  have := congrArg det h₂
  simpa [det_mul,huv,hv,det_fromBlocks_zero₂₁,det_neg,mul_assoc] using this

private def E (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  of fun i j => if i.val+j.val=0 then 1 else 0

private theorem hEven (n : ℕ) : hankel 0 (2*n) = (-1)^n * hankel 0 n * hankel 0 n := by
  have he : (mat 0 (2*n)).submatrix (ev n) (ev n) =
      fromBlocks (E n) (mat 0 n) (mat 0 n) 0 := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp only [mat,E,submatrix_apply,ev,Equiv.coe_fn_mk,of_apply,
        fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
        Nat.add_zero,of_apply,Matrix.zero_apply]
    · rw [show 2*i.val+2*j.val=2*(i.val+j.val) by omega,re]
    · rw [show 2*i.val+(2*j.val+1)=2*(i.val+j.val)+1 by omega,ro]
    · rw [show 2*i.val+1+2*j.val=2*(i.val+j.val)+1 by omega,ro]
    · rw [show 2*i.val+1+(2*j.val+1)=2*(i.val+j.val+1) by omega,re,if_neg (by omega)]
  simpa [mat,hankel,offDet] using congrArg det he

private theorem gEven (n : ℕ) : hankel 1 (2*n) = hankel 0 n * hankel 1 n := by
  have he : (mat 1 (2*n)).submatrix (ev n) (ev n) =
      fromBlocks (mat 0 n) 0 0 (mat 1 n) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp only [mat,submatrix_apply,ev,Equiv.coe_fn_mk,of_apply,
        fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
        Nat.add_zero,Matrix.zero_apply]
    · rw [show 2*i.val+2*j.val+1=2*(i.val+j.val)+1 by omega,ro]
    · rw [show 2*i.val+(2*j.val+1)+1=2*(i.val+j.val+1) by omega,re,if_neg (by omega)]
    · rw [show 2*i.val+1+2*j.val+1=2*(i.val+j.val+1) by omega,re,if_neg (by omega)]
    · rw [show 2*i.val+1+(2*j.val+1)+1=2*(i.val+j.val+1)+1 by omega,ro]
  simpa [mat,hankel,det_fromBlocks_zero₂₁] using congrArg det he
private theorem gOdd (n : ℕ) : hankel 1 (2*n+1) = hankel 0 (n+1) * hankel 1 n := by
  have he : (mat 1 (2*n+1)).submatrix (od n) (od n) =
      fromBlocks (mat 0 (n+1)) 0 0 (mat 1 n) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp only [mat,submatrix_apply,od,Equiv.coe_fn_mk,of_apply,
        fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
        Nat.add_zero,Matrix.zero_apply]
    · rw [show 2*i.val+2*j.val+1=2*(i.val+j.val)+1 by omega,ro]
    · rw [show 2*i.val+(2*j.val+1)+1=2*(i.val+j.val+1) by omega,re,if_neg (by omega)]
    · rw [show 2*i.val+1+2*j.val+1=2*(i.val+j.val+1) by omega,re,if_neg (by omega)]
    · rw [show 2*i.val+1+(2*j.val+1)+1=2*(i.val+j.val+1)+1 by omega,ro]
  simpa [mat,hankel,det_fromBlocks_zero₂₁] using congrArg det he

private def leftover (n : ℕ) : Fin 1 ⊕ (Fin n ⊕ Fin n) ≃ Fin (2*n+1) where
  toFun x := match x with
    | .inl _ => ⟨0,by omega⟩
    | .inr (.inl i) => ⟨2*i.val+1, by omega⟩
    | .inr (.inr i) => ⟨2*i.val+2, by omega⟩
  invFun i := if h0 : i.val=0 then .inl 0 else if h : i.val%2=1 then
    .inr (.inl ⟨i.val/2,by omega⟩) else .inr (.inr ⟨i.val/2-1,by omega⟩)
  left_inv := by
    rintro (v | (v|v))
    · simp [Subsingleton.elim v 0]
    · simp; apply Fin.ext; dsimp; omega
    · have hn : 2*v.val+2 ≠ 0 := by omega
      have hm : (2*v.val+2)%2 ≠ 1 := by omega
      simp [hn,hm] <;> apply Fin.ext <;> dsimp <;> omega
  right_inv := by
    intro i
    by_cases h : i.val=0
    · simp [h]; apply Fin.ext; exact h.symm
    · by_cases h' : i.val%2=1 <;> simp [h,h'] <;> apply Fin.ext <;> dsimp <;> omega

private def strip (n : ℕ) : Matrix (Fin 1) (Fin n ⊕ Fin n) ℤ :=
  of fun _ j => Sum.elim (fun i : Fin n => rueppel i.val) (fun _ => 0) j

private theorem hOdd (n : ℕ) : hankel 0 (2*n+1) = (-1)^n * hankel 1 n * hankel 1 n := by
  let D := fromBlocks (0 : Matrix (Fin n) (Fin n) ℤ) (mat 1 n) (mat 1 n) 0
  have he : (mat 0 (2*n+1)).submatrix (leftover n) (leftover n) =
      fromBlocks 1 (strip n) (strip n).transpose D := by
    ext i j
    rcases i with i|(i|i) <;> rcases j with j|(j|j) <;>
      simp only [mat,D,strip,Matrix.transpose_apply,submatrix_apply,leftover,Equiv.coe_fn_mk,
        of_apply,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
        Nat.add_zero,Nat.zero_add,Sum.elim_inl,Sum.elim_inr,Matrix.zero_apply]
    · simp [rueppel,Matrix.one_apply,Subsingleton.elim i j]
    · exact ro _
    · rw [show 2*j.val+2=2*(j.val+1) by omega,re,if_neg (by omega)]
    · exact ro _
    · rw [show 2*i.val+1+(2*j.val+1)=2*(i.val+j.val+1) by omega,re,if_neg (by omega)]
    · rw [show 2*i.val+1+(2*j.val+2)=2*(i.val+j.val+1)+1 by omega,ro]
    · rw [show 2*i.val+2=2*(i.val+1) by omega,re,if_neg (by omega)]
    · rw [show 2*i.val+2+(2*j.val+1)=2*(i.val+j.val+1)+1 by omega,ro]
    · rw [show 2*i.val+2+(2*j.val+2)=2*(i.val+j.val+2) by omega,re,if_neg (by omega)]
  have hs : D - (strip n).transpose * strip n =
      fromBlocks (of fun i j : Fin n => -(rueppel i.val * rueppel j.val))
        (mat 1 n) (mat 1 n) 0 := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp [D,strip,Matrix.mul_apply]
  have hr := congrArg det he
  rw [det_submatrix_equiv_self,det_fromBlocks_one₁₁,hs,offDet] at hr
  exact hr

private def signOf (k : ℕ) : ℤ := if k%2=0 then 1 else -1

private theorem powerSign (k : ℕ) : (-1 : ℤ)^k = signOf k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ,ih]
    unfold signOf
    split_ifs <;> norm_num <;> omega

private theorem signMul (i j : ℕ) : signOf i * signOf j = signOf (i+j) := by
  rw [← powerSign,← powerSign,← powerSign,pow_add]

private theorem signEqual {i j : ℕ} (h : i%2=j%2) : signOf i = signOf j := by
  simp [signOf,h]

private theorem runsEven (n : ℕ) : runs (2*n) = runs n := by
  by_cases hn : n=0
  · simp [hn]
  · rw [runs.eq_def (2*n), if_neg (by omega),if_neg (by omega)]
    simp

private theorem runsOdd (n : ℕ) : runs (2*n+1) = runs n + (if n%2=0 then 1 else 0) := by
  rw [runs.eq_def (2*n+1),if_neg (by omega)]
  rw [show (2*n+1)/2=n by omega]
  split_ifs <;> omega

private theorem evals (m : ℕ) :
    hankel 0 m = signOf (m/2) ∧ hankel 1 m = signOf (runs m + m/2 + m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hsmall : m < 2
    · interval_cases m <;> norm_num [hankel,det_fin_one,signOf,
        show runs 0=0 by decide +kernel, show runs 1=1 by decide +kernel,
        show rueppel 0=1 by decide +kernel, show rueppel 1=1 by decide +kernel]
    · let n := m/2
      have hn : n < m := by dsimp [n]; omega
      have hpos : 0 < n := by dsimp [n]; omega
      obtain ⟨h₀,h₁⟩ := ih n hn
      have hr : m = 2*n ∨ m = 2*n+1 := by dsimp [n]; omega
      rcases hr with he|ho
      · rw [he,hEven,gEven,h₀,h₁,powerSign,runsEven]
        constructor <;> simp only [signMul] <;> apply signEqual <;> omega
      · have hn' : n+1 < m := by omega
        obtain ⟨h₀',_⟩ := ih (n+1) hn'
        rw [ho,hOdd,gOdd,h₁,h₀',powerSign,runsOdd]
        constructor <;> simp only [signMul] <;> apply signEqual <;> (try split_ifs) <;> omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_00442.main := by
  intro n
  obtain ⟨h₀,h₁⟩ := evals (n+1)
  rw [h₀,h₁,powerSign,signMul,signMul]
  unfold signOf
  split_ifs <;> omega
