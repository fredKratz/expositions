import OMAStatements.S_arxiv_2209_04044

/-!
# Resultantal coefficient radical membership

The whole n=1 conjecture is proved by factoring the odd-coefficient multiplication
operator through a shared factor of the even and odd parts of its polynomial.
Rectangular determinant commutation reduces the dimension; strong induction bounds
the reverse characteristic polynomial after multiplication by a linear factor.
Infinite field points and the intersection of prime ideals give radical membership.

Statement: Ehbauer, Grishkov and Logachev, arXiv:2209.04044, Conjecture 9.
Formalization: @AkiRA-COM-FP, upstream PR #67391.
The argument and Lean proof below were developed independently for this target.
-/

open scoped Matrix

noncomputable section
open Polynomial
namespace D7Resultantal
variable {K : Type*} [Field K]

noncomputable def evp (p : K[X]) : K[X] := contract 2 p
noncomputable def odp (p : K[X]) : K[X] := contract 2 p.divX

@[simp] lemma evp_coeff (p : K[X]) (n : ℕ) : (evp p).coeff n = p.coeff (2*n) := by
  simp [evp, coeff_contract (by decide : 2 ≠ 0), Nat.mul_comm]

@[simp] lemma odp_coeff (p : K[X]) (n : ℕ) : (odp p).coeff n = p.coeff (2*n+1) := by
  simp [odp, coeff_contract (by decide : 2 ≠ 0), coeff_divX, Nat.mul_comm]

lemma ext_parity {p q : K[X]}
    (he : ∀ n, p.coeff (2*n) = q.coeff (2*n))
    (ho : ∀ n, p.coeff (2*n+1) = q.coeff (2*n+1)) : p = q := by
  ext n
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have e : n = 2*(n/2) := by omega
    simpa only [← e] using he (n/2)
  · have e : n = 2*(n/2)+1 := by omega
    simpa only [← e] using ho (n/2)

@[simp] lemma expand_coeff_odd (p : K[X]) (n : ℕ) :
    (expand K 2 p).coeff (2*n+1) = 0 := by
  rw [coeff_expand (by decide : 0 < 2), if_neg (by omega)]

lemma coeff_X_mul_even (p : K[X]) (n : ℕ) :
    (X*p).coeff (2*(n+1)) = p.coeff (2*n+1) := by
  convert coeff_X_mul p (2*n+1) using 1 <;> congr 1 <;> omega

lemma decompose (p : K[X]) : p = expand K 2 (evp p) + X*expand K 2 (odp p) := by
  apply ext_parity
  · intro n
    cases n with
    | zero =>
      simp only [Nat.mul_zero, coeff_add, coeff_X_mul_zero, add_zero]
      change p.coeff 0 = (expand K 2 (evp p)).coeff (2*0)
      rw [coeff_expand_mul' (by decide : 0 < 2), evp_coeff]
    | succ n =>
      simp only [coeff_add, coeff_expand_mul' (by decide : 0 < 2),
        evp_coeff, coeff_X_mul_even, expand_coeff_odd, add_zero]
  · intro n
    simp only [coeff_add, expand_coeff_odd, coeff_X_mul,
      coeff_expand_mul' (by decide : 0 < 2), odp_coeff, zero_add]

@[simp] lemma odp_add (p q : K[X]) : odp (p+q) = odp p + odp q := by
  ext n
  simp

@[simp] lemma odp_smul (c : K) (p : K[X]) : odp (c • p) = c • odp p := by
  ext n
  simp

@[simp] lemma odp_zero : odp (0 : K[X]) = 0 := by ext n; simp

@[simp] lemma odp_expand (p : K[X]) : odp (expand K 2 p) = 0 := by ext n; simp

@[simp] lemma odp_X_expand (p : K[X]) : odp (X*expand K 2 p) = p := by
  ext n
  simp

@[simp] lemma odp_mul_X (p : K[X]) : odp (p*X) = evp p := by
  ext n
  simp

lemma odp_expand_mul (d p : K[X]) : odp (expand K 2 d * p) = d * odp p := by
  have h : expand K 2 d * p =
      expand K 2 (d*evp p) + X*expand K 2 (d*odp p) := by
    calc
      _ = expand K 2 d * (expand K 2 (evp p) + X*expand K 2 (odp p)) :=
        congrArg (fun q : K[X] => expand K 2 d * q) (decompose p)
      _ = _ := by simp only [map_mul]; ring
  rw [h, odp_add, odp_expand, odp_X_expand, zero_add]

lemma odp_mul_expand (p d : K[X]) : odp (p*expand K 2 d) = odp p*d := by
  rw [mul_comm p, odp_expand_mul, mul_comm]

lemma odp_mul (a p : K[X]) : odp (a*p) = odp a*evp p + evp a*odp p := by
  have h : a*p = a*expand K 2 (evp p) + (a*X)*expand K 2 (odp p) := by
    calc
      _ = a*(expand K 2 (evp p)+X*expand K 2 (odp p)) :=
        congrArg (fun q : K[X] => a*q) (decompose p)
      _ = _ := by ring
  rw [h, odp_add, odp_mul_expand, odp_mul_expand, odp_mul_X]

noncomputable def oddLinear : K[X] →ₗ[K] K[X] where
  toFun := odp
  map_add' := odp_add
  map_smul' := odp_smul

lemma odp_degree_lt {p : K[X]} {k : ℕ} (hp : p.degree < (2*k+1 : ℕ)) :
    (odp p).degree < k := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro i hi
  rw [odp_coeff]
  apply coeff_eq_zero_of_degree_lt
  exact hp.trans_le (by exact_mod_cast (show 2*k+1 ≤ 2*i+1 by omega))

lemma odp_mul_degree_lt {a p : K[X]} {n k : ℕ}
    (ha : a.natDegree+n ≤ 2*k+1) (hp : p.degree < n) :
    (odp (a*p)).degree < k := by
  by_cases hz : a = 0
  · simp [hz]
  apply odp_degree_lt
  apply lt_of_lt_of_le
  · exact (degree_mul_le a p).trans_lt
      (WithBot.add_lt_add_of_le_of_lt (by simpa using hz) a.degree_le_natDegree hp)
  · exact_mod_cast ha

noncomputable def oddMul (n k : ℕ) (a : K[X])
    (ha : a.natDegree+n ≤ 2*k+1) : degreeLT K n →ₗ[K] degreeLT K k where
  toFun p := ⟨odp (a*p.val), mem_degreeLT.mpr (odp_mul_degree_lt ha (mem_degreeLT.mp p.property))⟩
  map_add' p q := by ext1; simp [mul_add]
  map_smul' c p := by ext1; simp [mul_smul_comm]

lemma oddMul_coe (n k : ℕ) (a : K[X]) (ha) (p : degreeLT K n) :
    (oddMul n k a ha p : K[X]) = odp (a*(p : K[X])) := rfl

lemma oddMul_matrix (n k : ℕ) (a : K[X]) (ha) (r : Fin k) (c : Fin n) :
    LinearMap.toMatrix (degreeLT.basis K n) (degreeLT.basis K k)
      (oddMul n k a ha) r c =
      if c.val ≤ 2*r.val+1 then a.coeff (2*r.val+1-c.val) else 0 := by
  simp [LinearMap.toMatrix_apply, oddMul_coe, degreeLT.basis_val, coeff_mul_X_pow']

noncomputable def oddMatrix (n k : ℕ) (a : K[X]) : Matrix (Fin k) (Fin n) K :=
  fun r c => if c.val ≤ 2*r.val+1 then a.coeff (2*r.val+1-c.val) else 0

lemma oddMul_toMatrix (n k : ℕ) (a : K[X]) (ha) :
    LinearMap.toMatrix (degreeLT.basis K n) (degreeLT.basis K k)
      (oddMul n k a ha) = oddMatrix n k a := by
  ext r c
  exact oddMul_matrix n k a ha r c

noncomputable def mulBound (n k : ℕ) (d : K[X]) (hd : d.natDegree+k ≤ n) :
    degreeLT K k →ₗ[K] degreeLT K n where
  toFun p := ⟨d*p.val, mem_degreeLT.mpr (by
    by_cases hz : d = 0
    · simp [hz]
    exact lt_of_lt_of_le ((degree_mul_le d p.val).trans_lt
      (WithBot.add_lt_add_of_le_of_lt (by simpa using hz) d.degree_le_natDegree
        (mem_degreeLT.mp p.property))) (by exact_mod_cast hd))⟩
  map_add' p q := by ext1; simp [mul_add]
  map_smul' c p := by ext1; simp

lemma charpolyRev_mul_rect (n k : ℕ)
    (U : Matrix (Fin n) (Fin k) K) (V : Matrix (Fin k) (Fin n) K) :
    (U*V).charpolyRev = (V*U).charpolyRev := by
  simpa [Matrix.charpolyRev, Matrix.map_mul, Matrix.smul_mul, Matrix.mul_smul]
    using Matrix.det_one_sub_mul_comm ((X : K[X]) • U.map C) (V.map C)

noncomputable def rev (n : ℕ) (a : K[X]) : K[X] := (oddMatrix n n a).charpolyRev

lemma rev_factor (n k : ℕ) (d b : K[X])
    (hu : d.natDegree+k ≤ n) (hv : b.natDegree+n ≤ 2*k+1) :
    rev n (expand K 2 d*b) = rev k (b*d) := by
  have ha : (expand K 2 d*b).natDegree+n ≤ 2*n+1 := by
    have h : (expand K 2 d*b).natDegree ≤ (expand K 2 d).natDegree+b.natDegree := natDegree_mul_le
    rw [natDegree_expand] at h
    omega
  have hs : (b*d).natDegree+k ≤ 2*k+1 := by
    have h : (b*d).natDegree ≤ b.natDegree+d.natDegree := natDegree_mul_le
    omega
  let U := mulBound n k d hu
  let V := oddMul n k b hv
  have hUV : U.comp V = oddMul n n (expand K 2 d*b) ha := by
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    change d*odp (b*(p : K[X])) = odp ((expand K 2 d*b)*(p : K[X]))
    rw [mul_assoc, odp_expand_mul]
  have hVU : V.comp U = oddMul k k (b*d) hs := by
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    change odp (b*(d*(p : K[X]))) = odp ((b*d)*(p : K[X]))
    rw [mul_assoc]
  let MU := LinearMap.toMatrix (degreeLT.basis K k) (degreeLT.basis K n) U
  let MV := LinearMap.toMatrix (degreeLT.basis K n) (degreeLT.basis K k) V
  have hMUV : oddMatrix n n (expand K 2 d*b) = MU*MV := by
    rw [← oddMul_toMatrix n n _ ha, ← hUV]
    exact LinearMap.toMatrix_comp _ _ _ U V
  have hMVU : oddMatrix k k (b*d) = MV*MU := by
    rw [← oddMul_toMatrix k k _ hs, ← hVU]
    exact LinearMap.toMatrix_comp _ _ _ V U
  change (oddMatrix n n (expand K 2 d*b)).charpolyRev =
    (oddMatrix k k (b*d)).charpolyRev
  rw [hMUV, hMVU]
  exact charpolyRev_mul_rect n k MU MV

lemma rev_natDegree_le (n : ℕ) (a : K[X]) : (rev n a).natDegree ≤ n := by
  unfold rev
  rw [← Matrix.reverse_charpoly]
  simpa using (oddMatrix n n a).charpoly.reverse_natDegree_le

lemma rev_natDegree_eq_of_det_ne_zero (n : ℕ) (a : K[X])
    (h : (oddMatrix n n a).det ≠ 0) : (rev n a).natDegree = n := by
  have hc : (oddMatrix n n a).charpoly.coeff 0 ≠ 0 := by
    intro hz
    apply h
    rw [Matrix.det_eq_sign_charpoly_coeff, hz, mul_zero]
  have ht : (oddMatrix n n a).charpoly.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hc)
  unfold rev
  rw [← Matrix.reverse_charpoly, Polynomial.reverse_natDegree, ht, Nat.sub_zero]
  simp

@[simp] lemma rev_zero (n : ℕ) : rev n (0 : K[X]) = 1 := by
  have h : oddMatrix n n (0 : K[X]) = 0 := by ext r c; simp [oddMatrix]
  simp [rev, h, Matrix.charpolyRev]

lemma evp_degree_lt {p : K[X]} {k : ℕ} (hp : p.degree < (2*k : ℕ)) :
    (evp p).degree < k := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro i hi
  rw [evp_coeff]
  exact coeff_eq_zero_of_degree_lt
    (hp.trans_le (by exact_mod_cast (show 2*k ≤ 2*i by omega)))

lemma dominant_part {a : K[X]} (ha : a ≠ 0) (n : ℕ) (hn : n ≤ a.natDegree) :
    (((n+1)/2 : ℕ) : WithBot ℕ) ≤ (evp a).degree ∨
      ((n/2 : ℕ) : WithBot ℕ) ≤ (odp a).degree := by
  have hc : a.coeff a.natDegree ≠ 0 := by
    change a.leadingCoeff ≠ 0
    exact leadingCoeff_ne_zero.mpr ha
  rcases Nat.mod_two_eq_zero_or_one a.natDegree with h | h
  · left
    have he : 2*(a.natDegree/2) = a.natDegree := by omega
    have hec : (evp a).coeff (a.natDegree/2) ≠ 0 := by rwa [evp_coeff, he]
    have hk : (((n+1)/2 : ℕ) : WithBot ℕ) ≤ (a.natDegree/2 : ℕ) := by
      exact_mod_cast (show (n+1)/2 ≤ a.natDegree/2 by omega)
    exact hk.trans (le_degree_of_ne_zero hec)
  · right
    have he : 2*(a.natDegree/2)+1 = a.natDegree := by omega
    have hec : (odp a).coeff (a.natDegree/2) ≠ 0 := by rwa [odp_coeff, he]
    have hk : ((n/2 : ℕ) : WithBot ℕ) ≤ (a.natDegree/2 : ℕ) := by
      exact_mod_cast (show n/2 ≤ a.natDegree/2 by omega)
    exact hk.trans (le_degree_of_ne_zero hec)

lemma coprime_kernel {a p : K[X]} {n : ℕ} (ha : a ≠ 0)
    (hn : n ≤ a.natDegree) (hcop : IsCoprime (evp a) (odp a))
    (hp : p.degree < n) (hz : odp (a*p) = 0) : p = 0 := by
  have he : (evp p).degree < ((n+1)/2 : ℕ) :=
    evp_degree_lt (hp.trans_le (by exact_mod_cast
      (show n ≤ 2*((n+1)/2) by omega)))
  have ho : (odp p).degree < (n/2 : ℕ) :=
    odp_degree_lt (hp.trans_le (by exact_mod_cast
      (show n ≤ 2*(n/2)+1 by omega)))
  have hz' : odp a*evp p + evp a*odp p = 0 := by rwa [← odp_mul]
  have hE : evp a ∣ evp p := hcop.dvd_of_dvd_mul_left
    ⟨-odp p, by linear_combination hz'⟩
  have hO : odp a ∣ odp p := hcop.symm.dvd_of_dvd_mul_left
    ⟨-evp p, by linear_combination hz'⟩
  have hb : evp p = 0 ∧ odp p = 0 := by
    rcases dominant_part ha n hn with h | h
    · have hne : evp a ≠ 0 := by intro ha0; simpa [ha0] using h
      have hEp : evp p = 0 := by
        by_contra hp0
        exact (not_lt_of_ge (h.trans (degree_le_of_dvd hE hp0))) he
      have hOp : odp p = 0 := by
        have hmul : evp a*odp p = 0 := by simpa [hEp] using hz'
        exact (mul_eq_zero.mp hmul).resolve_left hne
      exact ⟨hEp, hOp⟩
    · have hne : odp a ≠ 0 := by intro ha0; simpa [ha0] using h
      have hOp : odp p = 0 := by
        by_contra hp0
        exact (not_lt_of_ge (h.trans (degree_le_of_dvd hO hp0))) ho
      have hEp : evp p = 0 := by
        have hmul : odp a*evp p = 0 := by simpa [hOp] using hz'
        exact (mul_eq_zero.mp hmul).resolve_left hne
      exact ⟨hEp, hOp⟩
  rw [decompose p, hb.1, hb.2]
  simp

lemma det_ne_zero_of_coprime {a : K[X]} (n : ℕ) (ha0 : a ≠ 0)
    (ha : a.natDegree ≤ n+1) (hn : n ≤ a.natDegree)
    (hcop : IsCoprime (evp a) (odp a)) : (oddMatrix n n a).det ≠ 0 := by
  have hbound : a.natDegree+n ≤ 2*n+1 := by omega
  let T := oddMul n n a hbound
  have hker : LinearMap.ker T = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro p hp
    apply Subtype.ext
    apply coprime_kernel ha0 hn hcop (mem_degreeLT.mp p.property)
    exact congrArg Subtype.val hp
  have hdet : T.det ≠ 0 := by
    intro h
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h) hker
  rw [← oddMul_toMatrix n n a hbound, LinearMap.det_toMatrix]
  exact hdet

lemma linear_natDegree_le (t : K) : (C t-X : K[X]).natDegree ≤ 1 := by
  have h : C t-X = -(X-C t : K[X]) := by ring
  rw [h, natDegree_neg, natDegree_X_sub_C]

lemma growth_via_factor (n k : ℕ) (d b : K[X])
    (hu : d.natDegree+k ≤ n) (hv : b.natDegree+n ≤ 2*k+1)
    (IH : ∀ a : K[X], a.natDegree ≤ k+1 → ∀ t : K,
      (rev (k+1) ((C t-X)*a)).natDegree ≤ (rev k a).natDegree+1)
    (t : K) :
    (rev (n+1) ((C t-X)*(expand K 2 d*b))).natDegree ≤
      (rev n (expand K 2 d*b)).natDegree+1 := by
  have hs : (b*d).natDegree ≤ k+1 := by
    have h : (b*d).natDegree ≤ b.natDegree+d.natDegree := natDegree_mul_le
    omega
  have hu' : d.natDegree+(k+1) ≤ n+1 := by omega
  have hv' : ((C t-X)*b).natDegree+(n+1) ≤ 2*(k+1)+1 := by
    have h : ((C t-X)*b).natDegree ≤ (C t-X).natDegree+b.natDegree :=
      natDegree_mul_le
    have ht := linear_natDegree_le t
    omega
  have he : (C t-X)*(expand K 2 d*b) = expand K 2 d*((C t-X)*b) := by ring
  have he' : ((C t-X)*b)*d = (C t-X)*(b*d) := by ring
  rw [he, rev_factor (n+1) (k+1) d ((C t-X)*b) hu' hv', he',
    rev_factor n k d b hu hv]
  exact IH (b*d) hs t

lemma rev_growth (n : ℕ) (a : K[X]) (ha : a.natDegree ≤ n+1) (t : K) :
    (rev (n+1) ((C t-X)*a)).natDegree ≤ (rev n a).natDegree+1 := by
  classical
  induction n using Nat.strong_induction_on generalizing a t with
  | h n IH =>
    by_cases ha0 : a = 0
    · simp [ha0]
    by_cases hlow : a.natDegree < n
    · let k := (a.natDegree+n)/2
      have hk : k < n := by dsimp [k]; omega
      have hu : (1 : K[X]).natDegree+k ≤ n := by simp; omega
      have hv : a.natDegree+n ≤ 2*k+1 := by dsimp [k]; omega
      simpa using growth_via_factor n k 1 a hu hv (fun b hb t => IH k hk b hb t) t
    by_cases hcop : IsCoprime (evp a) (odp a)
    · have hd := det_ne_zero_of_coprime n ha0 ha (by omega) hcop
      rw [rev_natDegree_eq_of_det_ne_zero n a hd]
      exact rev_natDegree_le (n+1) ((C t-X)*a)
    letI : GCDMonoid K[X] := EuclideanDomain.gcdMonoid K[X]
    let d : K[X] := gcd (evp a) (odp a)
    obtain ⟨f0, hf0⟩ : d ∣ evp a := gcd_dvd_left _ _
    obtain ⟨g0, hg0⟩ : d ∣ odp a := gcd_dvd_right _ _
    let b : K[X] := expand K 2 f0+X*expand K 2 g0
    have hab : a = expand K 2 d*b := by
      calc
        _ = expand K 2 (evp a)+X*expand K 2 (odp a) := decompose a
        _ = expand K 2 (d*f0)+X*expand K 2 (d*g0) := by rw [hf0, hg0]
        _ = _ := by dsimp [b]; simp only [map_mul]; ring
    have hd0 : d ≠ 0 := by
      intro h
      apply ha0
      rw [hab, h, map_zero, zero_mul]
    have hb0 : b ≠ 0 := by
      intro h
      apply ha0
      rw [hab, h, mul_zero]
    have hdunit : ¬IsUnit d := by
      intro h
      exact hcop ((_root_.gcd_isUnit_iff (evp a) (odp a)).mp h)
    have hdpos : 0 < d.natDegree := by
      by_contra h
      apply hdunit
      apply Polynomial.isUnit_iff_degree_eq_zero.mpr
      rw [degree_eq_natDegree hd0, show d.natDegree = 0 by omega]
      rfl
    have hdeg : a.natDegree = 2*d.natDegree+b.natDegree := by
      rw [hab, natDegree_mul (by simpa using (expand_ne_zero (by decide : 0 < 2)).mpr hd0) hb0,
        natDegree_expand]
      omega
    let k := (a.natDegree+n)/2-d.natDegree
    have hk : k < n := by dsimp [k]; omega
    have hu : d.natDegree+k ≤ n := by dsimp [k]; omega
    have hv : b.natDegree+n ≤ 2*k+1 := by dsimp [k]; omega
    rw [hab]
    exact growth_via_factor n k d b hu hv (fun c hc t => IH k hk c hc t) t

end D7Resultantal

namespace D7Resultantal
open OMA.S_arxiv_2209_04044
variable {K : Type*} [Field K]

def icoeff (p : K[X]) (j : ℤ) : K := if 0 ≤ j then p.coeff j.toNat else 0

noncomputable def coeffPoly (m : ℕ) (f : CoeffRing m →+* K) : K[X] := by
  classical
  exact Polynomial.ofFn (m+1) (fun j => f (MvPolynomial.X j))

lemma coeffPoly_natDegree (m : ℕ) (f : CoeffRing m →+* K) :
    (coeffPoly m f).natDegree ≤ m := by
  classical
  exact Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (by omega) _)

lemma map_indexed (m : ℕ) (f : CoeffRing m →+* K) (j : ℤ) :
    f (indexedVariable m j) = icoeff (coeffPoly m f) j := by
  classical
  by_cases h0 : 0 ≤ j
  · by_cases hj : j.toNat ≤ m
    · have hn : j.toNat < m+1 := by omega
      simp [indexedVariable, h0, hj, icoeff, coeffPoly, hn]
    · have hn : m+1 ≤ j.toNat := by omega
      simp [indexedVariable, h0, hj, icoeff, coeffPoly,
        Polynomial.ofFn_coeff_eq_zero_of_ge _ hn]
  · simp [indexedVariable, h0, icoeff]

lemma icoeff_sub (a b : K[X]) (j : ℤ) : icoeff (a-b) j = icoeff a j-icoeff b j := by
  by_cases h : 0 ≤ j <;> simp [icoeff, h]

lemma icoeff_C_mul (c : K) (a : K[X]) (j : ℤ) : icoeff (C c*a) j = c*icoeff a j := by
  by_cases h : 0 ≤ j <;> simp [icoeff, h]

lemma icoeff_X_mul (a : K[X]) (j : ℤ) : icoeff (X*a) j = icoeff a (j-1) := by
  by_cases h0 : 0 ≤ j
  · by_cases hj : j = 0
    · subst j; simp [icoeff]
    · have h1 : 0 ≤ j-1 := by omega
      simp only [icoeff, if_pos h0, if_pos h1]
      have hn : j.toNat = (j-1).toNat+1 := by omega
      rw [hn, coeff_X_mul]
  · have h1 : ¬0 ≤ j-1 := by omega
    simp only [icoeff, if_neg h0, if_neg h1]

lemma icoeff_linear (t : K) (a : K[X]) (j : ℤ) :
    icoeff ((C t-X)*a) j = t*icoeff a j-icoeff a (j-1) := by
  rw [sub_mul, icoeff_sub, icoeff_C_mul, icoeff_X_mul]

lemma oddMatrix_icoeff (n k : ℕ) (a : K[X]) (r : Fin k) (c : Fin n) :
    oddMatrix n k a r c = icoeff a (2*(r.val : ℤ)-(c.val : ℤ)+1) := by
  unfold oddMatrix icoeff
  by_cases h : c.val ≤ 2*r.val+1
  · have hz : 0 ≤ 2*(r.val : ℤ)-(c.val : ℤ)+1 := by omega
    rw [if_pos h, if_pos hz]
    congr 1
    omega
  · have hz : ¬0 ≤ 2*(r.val : ℤ)-(c.val : ℤ)+1 := by omega
    rw [if_neg h, if_neg hz]

noncomputable def dMatrix (m : ℕ) :
    Matrix (Fin (m-1)) (Fin (m-1)) (Polynomial (CoeffRing m)) := fun r c =>
  Polynomial.C (indexedVariable m (2*(c.val : ℤ)-(r.val : ℤ)+1))-
    (if r=c then Polynomial.X else 0)

noncomputable def hMatrix (m : ℕ) :
    Matrix (Fin m) (Fin m) (Polynomial (Polynomial (CoeffRing m))) := fun r c =>
  let j : ℤ := 2*(c.val : ℤ)-(r.val : ℤ)+1
  let entry := Polynomial.C (indexedVariable m j)*Polynomial.X-
    Polynomial.C (indexedVariable m (j-1))
  (if r=c then 1 else 0)-Polynomial.C entry*Polynomial.X

noncomputable def hPoly (m i : ℕ) : Polynomial (CoeffRing m) :=
  (hMatrix m).det.coeff (m-i)

lemma coefficientD_eq (m i : ℕ) : coefficientD m i = (dMatrix m).det.coeff i := rfl
lemma coefficientH_eq (m i j : ℕ) : coefficientH m i j = (hPoly m i).coeff j := rfl

lemma mapped_dMatrix (m : ℕ) (f : CoeffRing m →+* K) :
    (dMatrix m).map (Polynomial.map f) =
      -(Matrix.charmatrix (oddMatrix (m-1) (m-1) (coeffPoly m f))ᵀ) := by
  ext r c
  by_cases h : r=c
  · subst c
    simp [dMatrix, Matrix.map_apply, Matrix.charmatrix_apply, Matrix.diagonal_apply,
      oddMatrix_icoeff, map_indexed]
  · simp [dMatrix, Matrix.map_apply, Matrix.charmatrix_apply, Matrix.diagonal_apply,
      h, Ne.symm h, oddMatrix_icoeff, map_indexed]

lemma map_D (m i : ℕ) (f : CoeffRing m →+* K) :
    f (coefficientD m i) = (-1 : K)^(m-1)*
      (oddMatrix (m-1) (m-1) (coeffPoly m f)).charpoly.coeff i := by
  have hd : Polynomial.map f ((dMatrix m).det) =
      ((dMatrix m).map (Polynomial.map f)).det := by
    simpa only [Polynomial.coe_mapRingHom, RingHom.mapMatrix_apply] using
      (Polynomial.mapRingHom f).map_det (dMatrix m)
  rw [coefficientD_eq, ← Polynomial.coeff_map, hd, mapped_dMatrix, Matrix.det_neg]
  have hp : (-1 : K[X])^(m-1) = C ((-1 : K)^(m-1)) := by simp
  rw [Fintype.card_fin, hp, coeff_C_mul]
  change (-1 : K)^(m-1)*((oddMatrix (m-1) (m-1) (coeffPoly m f))ᵀ).charpoly.coeff i = _
  rw [Matrix.charpoly_transpose]

lemma map_D_zero (m i : ℕ) (f : CoeffRing m →+* K) (h : f (coefficientD m i) = 0) :
    (oddMatrix (m-1) (m-1) (coeffPoly m f)).charpoly.coeff i = 0 := by
  rw [map_D] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (by simp))

lemma charpolyRev_transpose (n : ℕ) (A : Matrix (Fin n) (Fin n) K) :
    Aᵀ.charpolyRev = A.charpolyRev := by
  rw [← Matrix.reverse_charpoly, Matrix.charpoly_transpose, Matrix.reverse_charpoly]

lemma mapped_hMatrix (m : ℕ) (f : CoeffRing m →+* K) (t : K) :
    (hMatrix m).map (Polynomial.map (Polynomial.eval₂RingHom f t)) =
      1-(X : K[X]) • (oddMatrix m m ((C t-X)*coeffPoly m f))ᵀ.map C := by
  ext r c
  by_cases h : r=c
  · subst c
    simp [hMatrix, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.transpose_apply, oddMatrix_icoeff, icoeff_linear,
      map_indexed, Polynomial.eval₂RingHom]
    ring
  · simp [hMatrix, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.transpose_apply, h, oddMatrix_icoeff, icoeff_linear,
      map_indexed, Polynomial.eval₂RingHom]
    ring

lemma eval_hPoly (m i : ℕ) (f : CoeffRing m →+* K) (t : K) :
    Polynomial.eval₂ f t (hPoly m i) =
      (rev m ((C t-X)*coeffPoly m f)).coeff (m-i) := by
  let g := Polynomial.eval₂RingHom f t
  have hd : Polynomial.map g ((hMatrix m).det) =
      ((hMatrix m).map (Polynomial.map g)).det := by
    simpa only [Polynomial.coe_mapRingHom, RingHom.mapMatrix_apply] using
      (Polynomial.mapRingHom g).map_det (hMatrix m)
  change g ((hMatrix m).det.coeff (m-i)) = _
  rw [← Polynomial.coeff_map, hd]
  dsimp [g]
  rw [mapped_hMatrix]
  change ((oddMatrix m m ((C t-X)*coeffPoly m f))ᵀ.charpolyRev).coeff (m-i) = _
  rw [charpolyRev_transpose]
  rfl

lemma rev_bound (n i : ℕ) (a : K[X]) (hi : i < n)
    (hz : ∀ j, j ≤ i → (oddMatrix n n a).charpoly.coeff j = 0) :
    (rev n a).natDegree ≤ n-(i+1) := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_cases hn : j ≤ n
  · rw [rev, ← Matrix.reverse_charpoly, coeff_reverse]
    simp only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, revAt_le hn]
    exact hz (n-j) (by omega)
  · exact coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (rev_natDegree_le n a) (by omega))

lemma pencil_coeff_zero (m i : ℕ) (a : K[X]) (ha : a.natDegree ≤ m) (hi : i < m)
    (hz : ∀ j, j ≤ i → (oddMatrix (m-1) (m-1) a).charpoly.coeff j = 0) (t : K) :
    (rev m ((C t-X)*a)).coeff (m-i) = 0 := by
  let n := m-1
  have hm : m = n+1 := by dsimp [n]; omega
  by_cases hin : i < n
  · have hA := rev_bound n i a hin hz
    have hG := rev_growth n a (by omega) t
    have hC : (rev m ((C t-X)*a)).natDegree < m-i := by
      rw [hm]
      omega
    exact coeff_eq_zero_of_natDegree_lt hC
  · have hc := hz n (by omega)
    have hlead : (oddMatrix n n a).charpoly.coeff n = 1 := by
      simpa using (Matrix.charpoly_monic (oddMatrix n n a)).coeff_natDegree
    rw [hlead] at hc
    exact (one_ne_zero hc).elim

universe v

theorem mem_radical_of_infinite_field_points
    {R : Type v} [CommRing R] (s : Set R) (x : R)
    (h : ∀ (K : Type v) [Field K] [Infinite K] (f : R →+* K),
      (∀ y ∈ s, f y = 0) → f x = 0) :
    x ∈ (Ideal.span s).radical := by
  classical
  rw [Ideal.radical_eq_sInf]
  rw [Ideal.mem_sInf]
  intro P hP
  letI : P.IsPrime := hP.2
  let A := Polynomial (R ⧸ P)
  letI : Infinite A := Infinite.of_injective (fun n : ℕ => (Polynomial.X : A)^n) (by
    intro n m hnm
    have he := congrArg Polynomial.natDegree hnm
    simpa using he)
  let K := FractionRing A
  letI : Infinite K := Infinite.of_injective (algebraMap A K)
    (IsFractionRing.injective A K)
  let f : R →+* K := (algebraMap A K).comp (Polynomial.C.comp (Ideal.Quotient.mk P))
  have hs : ∀ y ∈ s, f y = 0 := by
    intro y hy
    have hyP : y ∈ P := hP.1 (Ideal.subset_span hy)
    change algebraMap A K (Polynomial.C (Ideal.Quotient.mk P y)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hyP, map_zero, map_zero]
  have hz := h K f hs
  change algebraMap A K (Polynomial.C (Ideal.Quotient.mk P x)) = 0 at hz
  have hz' : (Polynomial.C (Ideal.Quotient.mk P x) : A) = 0 :=
    (IsFractionRing.injective A K) (by simpa using hz)
  have hx' : Ideal.Quotient.mk P x = 0 := Polynomial.C_injective (by simpa using hz')
  exact Ideal.Quotient.eq_zero_iff_mem.mp hx'


theorem whole_target (m i j : ℕ) (hi : i < m) :
    coefficientH m i j ∈ (Ideal.span (coefficientD m '' Set.Iic i)).radical := by
  apply mem_radical_of_infinite_field_points
  intro L _ _ f hf
  have hz : ∀ r, r ≤ i →
      (oddMatrix (m-1) (m-1) (coeffPoly m f)).charpoly.coeff r = 0 := by
    intro r hr
    apply map_D_zero
    exact hf _ ⟨r, hr, rfl⟩
  have hev : ∀ t : L, Polynomial.eval₂ f t (hPoly m i) = 0 := by
    intro t
    rw [eval_hPoly]
    exact pencil_coeff_zero m i (coeffPoly m f) (coeffPoly_natDegree m f) hi hz t
  have hq : Polynomial.map f (hPoly m i) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_univ.mono
    intro t ht
    change Polynomial.eval t (Polynomial.map f (hPoly m i)) = 0
    rw [Polynomial.eval_map]
    exact hev t
  have hcoeff := congrArg (fun q : L[X] => q.coeff j) hq
  simpa only [Polynomial.coeff_map, coefficientH_eq, Polynomial.coeff_zero] using hcoeff

end D7Resultantal

open OMA.S_arxiv_2209_04044

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_04044.main := by
  intro m i j hi _
  exact D7Resultantal.whole_target m i j hi
