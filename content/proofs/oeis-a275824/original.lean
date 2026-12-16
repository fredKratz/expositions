import OMAStatements.S_oeis_a275824
/- References:
Zhi-Wei Sun, OEIS A275824, 2016. https://oeis.org/A275824
Dmitry Krachun and Zhi-Wei Sun, On sums of four pentagonal numbers with coefficients, 2020. https://arxiv.org/abs/2001.05325
P. G. L. Dirichlet, theorem on primes in arithmetic progressions, 1837 (Mathlib formalization). https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LSeries/PrimesInAP.html
C. F. Gauss, quadratic reciprocity in Disquisitiones Arithmeticae, 1801 (Mathlib formalization). https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LegendreSymbol/JacobiSymbol.html
Binary reduction and auxiliary-prime construction adapted from the related Lean proof oeis-a306439.lean.
-/

-- Problem: A275824: Number of ways to write n as pen(x) + pen(y) + pen (z) + 2*pen(w), where x,y,z,w are nonnegative integers with x <= y <= z, and pe
-- Upstream: formal-conjectures statements/oeis-a275824.lean:0 (declaration OMA.S_oeis_a275824.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)

namespace A275824

/-! ### Representations and the bounded check -/

open OMA.S_oeis_a275824

abbrev RepTuple := ℕ × ℕ × ℕ × ℕ

def IsRep (n : ℕ) (t : RepTuple) : Prop := P n t.1 t.2.1 t.2.2.1 t.2.2.2

instance (n : ℕ) (t : RepTuple) : Decidable (IsRep n t) := by
  unfold IsRep P
  infer_instance

def exceptional : Finset ℕ := {0,1,4,6,8,9,18,19,21,33,40,43}

theorem pen_ge (k : ℕ) : k ≤ pen k := by
  unfold pen
  rw [Nat.le_div_iff_mul_le (by decide)]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact Nat.mul_le_mul_left k (by omega)

theorem repFinite (n : ℕ) : {t : RepTuple | IsRep n t}.Finite := by
  open Finset in
  refine (range (n+1) ×ˢ range (n+1) ×ˢ range (n+1) ×ˢ range (n+1)).finite_toSet.subset ?_
  rintro ⟨x,y,z,w⟩ ⟨-, -, h⟩
  change pen x + pen y + pen z + 2*pen w = n at h
  have hx := pen_ge x
  have hy := pen_ge y
  have hz := pen_ge z
  have hw := pen_ge w
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
  omega

theorem countOne (n : ℕ) (s : RepTuple) (hs : IsRep n s) : 0 < a n := by
  change 0 < Set.ncard {t : RepTuple | IsRep n t}
  exact (Set.ncard_pos (repFinite n)).mpr ⟨s, hs⟩

theorem countTwo (n : ℕ) (s t : RepTuple) (hs : IsRep n s) (ht : IsRep n t)
    (hne : s ≠ t) : 2 ≤ a n := by
  change 2 ≤ Set.ncard {t : RepTuple | IsRep n t}
  rw [← Set.ncard_pair hne]
  refine Set.ncard_le_ncard ?_ (repFinite n)
  intro u hu
  rcases hu with rfl | rfl
  · exact hs
  · exact ht

theorem sortThree {α M N : Type} [LinearOrder α] [AddCommMonoid M] [AddCommMonoid N]
    (f : α → M) (g : α → N) (x y z : α) :
    ∃ u v w : α, u ≤ v ∧ v ≤ w ∧
      f u + f v + f w = f x + f y + f z ∧
      g u + g v + g w = g x + g y + g z := by
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · exact ⟨x,y,z,hxy,hyz,rfl,rfl⟩
    · rcases le_total x z with hxz | hzx
      · exact ⟨x,z,y,hxz,hzy,by ac_rfl,by ac_rfl⟩
      · exact ⟨z,x,y,hzx,hxy,by ac_rfl,by ac_rfl⟩
  · rcases le_total x z with hxz | hzx
    · exact ⟨y,x,z,hyx,hxz,by ac_rfl,by ac_rfl⟩
    · rcases le_total y z with hyz | hzy
      · exact ⟨y,z,x,hyz,hzx,by ac_rfl,by ac_rfl⟩
      · exact ⟨z,y,x,hzy,hyx,by ac_rfl,by ac_rfl⟩

theorem repSortedNat (n x y z w : ℕ) (h : pen x+pen y+pen z+2*pen w=n) :
    ∃ a b c : ℕ, IsRep n (a,b,c,w) := by
  obtain ⟨a,b,c,hab,hbc,hs,-⟩ := sortThree pen (fun _ => (0:ℕ)) x y z
  exact ⟨a,b,c,hab,hbc,by rw [hs]; exact h⟩


def mask (base : ℕ) (shift : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => mask base shift k ||| (base <<< shift k)

def triples (k : ℕ) : ℕ := mask (mask (mask 1 pen k) pen k) pen k

def evenMask (k l : ℕ) : ℕ := mask (triples k) (fun i => 2*pen (2*i)) l

def oddMask (k l : ℕ) : ℕ := mask (triples k) (fun i => 2*pen (2*i+1)) l

def intervalMask (k : ℕ) : ℕ := (1 <<< k)-1

theorem intervalMask_eq (k : ℕ) : intervalMask k = 2^k-1 := by
  simp [intervalMask, Nat.shiftLeft_eq]

set_option maxRecDepth 10000 in
theorem maskCertificate :
    ((evenMask 419 150 &&& oddMask 419 150) >>> 138) &&& intervalMask 262006 = intervalMask 262006 := by rfl

theorem maskSound (base : ℕ) (shift : ℕ → ℕ) (k n : ℕ)
    (h : (mask base shift k).testBit n = true) :
    ∃ i < k, shift i ≤ n ∧ base.testBit (n-shift i) = true := by
  induction k with
  | zero => simp [mask] at h
  | succ k ih =>
    simp only [mask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨h,nbit⟩
    · obtain ⟨i,hi,hs,ht⟩ := ih h
      exact ⟨i,by omega,hs,ht⟩
    · exact ⟨k,by omega,h,nbit⟩

theorem maskRep (k l n : ℕ) (f : ℕ → ℕ)
    (h : (mask (triples k) (fun i => 2*pen (f i)) l).testBit n = true) :
    ∃ x y z i : ℕ, IsRep n (x,y,z,f i) := by
  obtain ⟨i,-,hi,h⟩ := maskSound _ _ _ _ h
  unfold triples at h
  obtain ⟨z,-,hz,h⟩ := maskSound _ _ _ _ h
  obtain ⟨y,-,hy,h⟩ := maskSound _ _ _ _ h
  obtain ⟨x,-,hx,h⟩ := maskSound _ _ _ _ h
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h
  obtain ⟨a,b,c,hh⟩ := repSortedNat n x y z (f i) (by omega)
  exact ⟨a,b,c,i,hh⟩

theorem medium (n : ℕ) (hn : 138 ≤ n) (hbig : n < 262144) : 2 ≤ a n := by
  have h := congrArg (fun x : ℕ => x.testBit (n-138)) maskCertificate
  have hlt : n-138 < 262006 := by omega
  have hh : 138 + (n-138) = n := by omega
  simp only [intervalMask_eq, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    hlt, decide_true, Bool.and_true, hh, Bool.and_eq_true] at h
  obtain ⟨x,y,z,i,hi⟩ := maskRep 419 150 n (2*·) h.1
  obtain ⟨X,Y,Z,j,hj⟩ := maskRep 419 150 n (fun k => 2*k+1) h.2
  apply countTwo n _ _ hi hj
  intro hh
  have he := congrArg (fun t : RepTuple => t.2.2.2) hh
  change 2*i=2*j+1 at he
  omega

def smallWitnesses : Array ℕ := #[
  0x00000000, 0x01000100, 0x01101000, 0x01111100, 0x11101110, 0x11110200, 0x02100210, 0x02111200,
  0x12101210, 0x12111211, 0x02202000, 0x02212100, 0x21100300, 0x21110310, 0x03111300, 0x13102200,
  0x13112210, 0x22110320, 0x03210321, 0x13201320, 0x13212220, 0x22212221, 0x04002300, 0x04102310,
  0x14003000, 0x14103100, 0x13303110, 0x04202320, 0x04212321, 0x14203200, 0x14213210, 0x13323211,
  0x23222400, 0x24102410, 0x23303220, 0x32210500, 0x05103300, 0x33101500, 0x33111510, 0x32221511,
  0x05200520, 0x05213320, 0x33211520, 0x15211521, 0x24304000, 0x25004100, 0x41103400, 0x05303410,
  0x34113330, 0x15304200, 0x25204210, 0x34200600, 0x34210610, 0x06111600, 0x42201610, 0x42211611,
  0x06204300, 0x25304310, 0x34301620, 0x15403500, 0x15413510, 0x43202600, 0x43212610, 0x26110630,
  0x06313520, 0x35211630, 0x26204400, 0x25404410, 0x34404330, 0x34414331, 0x07005000, 0x07105100,
  0x51101700, 0x26301710, 0x26311711, 0x36005200, 0x36105210, 0x52111720, 0x17214430, 0x44314500,
  0x45102700, 0x35402710, 0x07305300, 0x26405310, 0x17304520, 0x45212720, 0x27210650, 0x36305320,
  0x16504440, 0x16514441, 0x44332722, 0x06524530, 0x08005400, 0x08105410, 0x18003700, 0x37104600,
  0x26504610, 0x08205420, 0x08215421, 0x18203720, 0x37214620, 0x46214540, 0x28006000, 0x28106100,
  0x54306110, 0x07505500, 0x37305510, 0x28206200, 0x28216210, 0x54326211, 0x36505520, 0x36515521,
  0x26606220, 0x26616221, 0x47006300, 0x47106310, 0x37403800, 0x38100900, 0x38110910, 0x63201900,
  0x63211910, 0x38205600, 0x09205610, 0x56111760, 0x19206400, 0x19216410, 0x63305620, 0x55402900,
  0x38302910, 0x09306420, 0x64214650, 0x27601930, 0x19312920, 0x29215630, 0x64225631, 0x17634652,
  0x64304800, 0x48106500
]

def decode (w : ℕ) : RepTuple := (w%16,w/16%16,w/256%16,w/4096%16)

set_option maxRecDepth 10000 in
theorem smallCert : ∀ n : Fin 138,
    let record := smallWitnesses[n.val]?.getD 0
    let s := decode record
    let t := decode (record/65536)
    IsRep n.val s ∧ (n.val ∈ exceptional ∨ (IsRep n.val t ∧ s ≠ t)) := by decide

theorem small (n : ℕ) (hn : n < 138) : 0 < a n ∧ (a n=1 → n ∈ exceptional) := by
  obtain ⟨hs, h | ⟨ht,hne⟩⟩ := smallCert ⟨n,hn⟩
  · exact ⟨countOne _ _ hs, fun _ => h⟩
  · have hh : 2 ≤ a n := countTwo n _ _ hs ht hne
    exact ⟨by omega, by omega⟩

/-! ### Reduction of even ternary forms of determinant 10 -/

/-- Value of the ternary form with Gram matrix [[a,p,q],[p,b,r],[q,r,c]]. -/
def T_F (a b c p q r x y z : ℤ) : ℤ :=
  a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * p * x * y + 2 * q * x * z + 2 * r * y * z

/-- Determinant of the Gram matrix [[a,p,q],[p,b,r],[q,r,c]]. -/
def T_det (a b c p q r : ℤ) : ℤ :=
  a * b * c + 2 * p * q * r - a * r ^ 2 - b * q ^ 2 - c * p ^ 2

/-- Value of the binary form A y^2 + 2 B y z + C z^2. -/
def T_G (A B C y z : ℤ) : ℤ := A * y ^ 2 + 2 * B * y * z + C * z ^ 2

/-- Rounding: some multiple of A brings 2 B into [-A, A]. -/
theorem T_round (A B : ℤ) (hA : 0 < A) :
    ∃ k : ℤ, -A ≤ 2 * (B + A * k) ∧ 2 * (B + A * k) ≤ A := by
  have h1 := Int.emod_nonneg (2 * B + A) (show (2 * A) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos (2 * B + A) (show 0 < 2 * A by omega)
  have h3 := Int.mul_ediv_add_emod (2 * B + A) (2 * A)
  generalize (2 * B + A) / (2 * A) = d at h3
  generalize (2 * B + A) % (2 * A) = e at h1 h2 h3
  refine ⟨-d, ?_, ?_⟩ <;> linarith

/-- A positive-definite binary form is positive at a primitive vector. -/
theorem T_G_pos (A B C s t u v : ℤ) (hA : 0 < A) (hD : 0 < A * C - B ^ 2)
    (h : s * v - t * u = 1) : 0 < T_G A B C s u := by
  unfold T_G
  have key : A * (A * s ^ 2 + 2 * B * s * u + C * u ^ 2) =
      (A * s + B * u) ^ 2 + (A * C - B ^ 2) * u ^ 2 := by ring
  rcases eq_or_ne u 0 with hu | hu
  · subst hu
    have hs : s ≠ 0 := by
      rintro rfl
      simp at h
    have : 0 < s ^ 2 := by positivity
    nlinarith
  · have hu2 : 0 < u ^ 2 := by positivity
    have h3 := mul_pos hD hu2
    nlinarith [sq_nonneg (A * s + B * u)]

/-- Binary Hermite bound, by Lagrange reduction (induction on a bound for A). -/
theorem T_bin_red_aux (n : ℕ) : ∀ A B C : ℤ, 0 < A → A ≤ n → 0 < A * C - B ^ 2 →
    ∃ s t u v : ℤ, s * v - t * u = 1 ∧ 3 * (T_G A B C s u) ^ 2 ≤ 4 * (A * C - B ^ 2) := by
  induction n with
  | zero =>
    intro A B C hA hn _
    exfalso
    omega
  | succ n ih =>
    intro A B C hA hn hD
    obtain ⟨k, hk1, hk2⟩ := T_round A B hA
    have hDk : A * C - B ^ 2 = (C + 2 * B * k + A * k ^ 2) * A - (B + A * k) ^ 2 := by ring
    by_cases hc : A ≤ C + 2 * B * k + A * k ^ 2
    · refine ⟨1, 0, 0, 1, by ring, ?_⟩
      have e : T_G A B C 1 0 = A := by unfold T_G; ring
      rw [e, hDk]
      have h1 : A * A ≤ (C + 2 * B * k + A * k ^ 2) * A := mul_le_mul_of_nonneg_right hc hA.le
      have h2 : (2 * (B + A * k)) ^ 2 ≤ A ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.2 hk2) (show 0 ≤ A + 2 * (B + A * k) by linarith)]
      nlinarith
    · push Not at hc
      have hCpos : 0 < C + 2 * B * k + A * k ^ 2 := by nlinarith
      generalize hC' : C + 2 * B * k + A * k ^ 2 = C' at hc hCpos hDk
      obtain ⟨s, t, u, v, h1, h2⟩ := ih C' (B + A * k) A hCpos
        (by push_cast at hn; omega) (by rw [← hDk]; exact hD)
      refine ⟨u + k * s, -(v + k * t), s, -t, by linear_combination h1, ?_⟩
      have e : T_G A B C (u + k * s) s = T_G C' (B + A * k) A s u := by
        rw [← hC']; unfold T_G; ring
      rw [e, hDk]
      exact h2

theorem T_bin_red (A B C : ℤ) (hA : 0 < A) (hD : 0 < A * C - B ^ 2) :
    ∃ s t u v : ℤ, s * v - t * u = 1 ∧ 3 * (T_G A B C s u) ^ 2 ≤ 4 * (A * C - B ^ 2) :=
  T_bin_red_aux A.toNat A B C hA (by omega) hD

theorem T_G_lin (A B C s t u v Y Z : ℤ) :
    T_G A B C (s * Y + t * Z) (u * Y + v * Z) =
      T_G (T_G A B C s u) (A * s * t + B * (s * v + t * u) + C * u * v) (T_G A B C t v) Y Z := by
  unfold T_G; ring

theorem T_G_det (A B C s t u v : ℤ) :
    T_G A B C s u * T_G A B C t v - (A * s * t + B * (s * v + t * u) + C * u * v) ^ 2 =
      (A * C - B ^ 2) * (s * v - t * u) ^ 2 := by
  unfold T_G; ring

theorem T_det_lin (a b c p q r s t u v : ℤ) :
    T_det a (T_G b r c s u) (T_G b r c t v) (p * s + q * u) (p * t + q * v)
        (b * s * t + r * (s * v + t * u) + c * u * v) =
      T_det a b c p q r * (s * v - t * u) ^ 2 := by
  unfold T_det T_G; ring

theorem T_det_shift (a b c p q r k : ℤ) :
    T_det a (b + 2 * p * k + a * k ^ 2) c (p + a * k) q (r + q * k) = T_det a b c p q r := by
  unfold T_det; ring

theorem T_det_swap (a b c p q r : ℤ) : T_det b a c p r q = T_det a b c p q r := by
  unfold T_det; ring

theorem T_adj_det (a b c p q r : ℤ) :
    (a * b - p ^ 2) * (a * c - q ^ 2) - (a * r - p * q) ^ 2 = a * T_det a b c p q r := by
  unfold T_det; ring

/-- The combined substitution y,z by (s t; u v), x by x - k y, then swap of x and y. -/
theorem T_transform (a b c p q r s t u v k : ℤ) (hδ : s * v - t * u = 1) :
    ∃ b' c' p' q' r' : ℤ, c' = T_G b r c t v ∧ p' = p * s + q * u + a * k ∧
      b' * a - p' ^ 2 = T_G (a * b - p ^ 2) (a * r - p * q) (a * c - q ^ 2) s u ∧
      T_det b' a c' p' q' r' = T_det a b c p q r ∧
      ∀ x y z : ℤ, ∃ x' y' z' : ℤ, T_F a b c p q r x y z = T_F b' a c' p' q' r' x' y' z' := by
  refine ⟨T_G b r c s u + 2 * (p * s + q * u) * k + a * k ^ 2, T_G b r c t v,
    p * s + q * u + a * k, b * s * t + r * (s * v + t * u) + c * u * v + (p * t + q * v) * k,
    p * t + q * v, rfl, rfl, ?_, ?_, ?_⟩
  · unfold T_G; ring
  · rw [T_det_swap, T_det_shift, T_det_lin, hδ]; ring
  · intro x y z
    obtain ⟨Y0, hY0⟩ : ∃ Y0 : ℤ, Y0 = v * y - t * z := ⟨_, rfl⟩
    obtain ⟨Z0, hZ0⟩ : ∃ Z0 : ℤ, Z0 = -u * y + s * z := ⟨_, rfl⟩
    have hy : s * Y0 + t * Z0 = y := by rw [hY0, hZ0]; linear_combination y * hδ
    have hz : u * Y0 + v * Z0 = z := by rw [hY0, hZ0]; linear_combination z * hδ
    refine ⟨Y0, x - k * Y0, Z0, ?_⟩
    rw [← hy, ← hz]
    unfold T_F T_G
    ring

def Q (x y z : ℤ) : ℤ := T_F 2 2 4 1 1 0 x y z

theorem T_even (a b c p q r x y z : ℤ) (ha : Even a) (hb : Even b) (hc : Even c) :
    Even (T_F a b c p q r x y z) := by
  rcases ha with ⟨a, rfl⟩
  rcases hb with ⟨b, rfl⟩
  rcases hc with ⟨c, rfl⟩
  refine ⟨a*x^2+b*y^2+c*z^2+p*x*y+q*x*z+r*y*z, ?_⟩
  unfold T_F
  ring

theorem T_small_normal (b c p q r : ℤ) (hb : Even b) (hc : Even c)
    (hp : -1 ≤ p ∧ p ≤ 1) (hq : -1 ≤ q ∧ q ≤ 1)
    (hg : 0 < 2*b - p^2) (hgb : 2*b - p^2 ≤ 5)
    (hh : -(2*b - p^2) ≤ 2*(2*r-p*q) ∧ 2*(2*r-p*q) ≤ 2*b-p^2)
    (hd : T_det 2 b c p q r = 10) (x y z : ℤ) :
    ∃ X Y Z : ℤ, T_F 2 b c p q r x y z = Q X Y Z := by
  have hp2 : p^2 ≤ 1 := by nlinarith [mul_nonneg (show 0 ≤ 1+p by omega) (show 0 ≤ 1-p by omega)]
  have hq2 : q^2 ≤ 1 := by nlinarith [mul_nonneg (show 0 ≤ 1+q by omega) (show 0 ≤ 1-q by omega)]
  have hb2 : b = 2 := by
    obtain ⟨k, hk⟩ := hb
    have hbpos : 0 < b := by nlinarith [sq_nonneg p]
    have hbb : b ≤ 3 := by nlinarith
    omega
  subst b
  have hh2 : (2*r-p*q)^2 ≤ 4 := by
    have h : (4 - 2*(2*r-p*q))*(4 + 2*(2*r-p*q)) ≥ 0 := by
      apply mul_nonneg <;> nlinarith [sq_nonneg p, hh.1, hh.2]
    nlinarith
  have hdet := T_adj_det 2 2 c p q r
  rw [hd] at hdet
  have hgc : 0 < 2*c - q^2 := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hg.le h, sq_nonneg (2*r-p*q)]
  have hgg : 3 ≤ 4 - p^2 := by linarith
  have hcc : 3 ≤ c ∧ c ≤ 4 := by
    constructor
    · by_contra! h
      have h' : (4 - p^2) * (2*c-q^2) ≤ 16 := by
        calc
          (4 - p^2) * (2*c-q^2) ≤ 4 * (2*c-q^2) :=
            mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg p]) hgc.le
          _ ≤ 16 := by nlinarith [sq_nonneg q]
      nlinarith [sq_nonneg (2*r-p*q)]
    · have h' := mul_le_mul_of_nonneg_right hgg hgc.le
      nlinarith
  have hc4 : c = 4 := by obtain ⟨k, hk⟩ := hc; omega
  subst c
  rcases (by omega : p = -1 ∨ p = 0 ∨ p = 1) with rfl | rfl | rfl <;>
    rcases (by omega : q = -1 ∨ q = 0 ∨ q = 1) with rfl | rfl | rfl <;>
    norm_num at hh hdet <;>
    have hr : -1 ≤ r ∧ r ≤ 1 := by omega
  all_goals
    rcases (by omega : r = -1 ∨ r = 0 ∨ r = 1) with rfl | rfl | rfl <;>
      norm_num [T_det] at hd <;> norm_num at hh
  all_goals
    first
    | refine ⟨x, y, z, ?_⟩; unfold Q T_F; ring; done
    | refine ⟨x, y, -z, ?_⟩; unfold Q T_F; ring; done
    | refine ⟨x, -y, z, ?_⟩; unfold Q T_F; ring; done
    | refine ⟨x, -y, -z, ?_⟩; unfold Q T_F; ring; done
    | refine ⟨x+z, y, -z, ?_⟩; unfold Q T_F; ring; done
    | refine ⟨x+z, -y, -z, ?_⟩; unfold Q T_F; ring; done
    | refine ⟨x-z, y, z, ?_⟩; unfold Q T_F; ring; done
    | refine ⟨x-z, -y, z, ?_⟩; unfold Q T_F; ring

theorem T_small (b c p q r : ℤ) (hb : Even b) (hc : Even c)
    (hp : -1 ≤ p ∧ p ≤ 1) (hg : 0 < 2*b - p^2) (hgb : 2*b - p^2 ≤ 5)
    (hd : T_det 2 b c p q r = 10) (x y z : ℤ) :
    ∃ X Y Z : ℤ, T_F 2 b c p q r x y z = Q X Y Z := by
  obtain ⟨j, hjlo, hjhi⟩ := T_round (2*b-p^2) (2*r-p*q) hg
  obtain ⟨k, hklo, hkhi⟩ := T_round 2 (q+p*j) (by norm_num)
  let c' := T_F 2 b c p q r k j 1
  let q' := q + p*j + 2*k
  let r' := r + b*j + p*k
  have hd' : T_det 2 b c' p q' r' = T_det 2 b c p q r := by
    dsimp [c', q', r', T_F, T_det]
    ring
  have he : 2*r'-p*q' = 2*r-p*q+(2*b-p^2)*j := by dsimp [r',q']; ring
  have hv : T_F 2 b c p q r x y z = T_F 2 b c' p q' r' (x-k*z) (y-j*z) z := by
    dsimp [c', q', r', T_F]
    ring
  rw [hv]
  exact T_small_normal b c' p q' r' hb (T_even 2 b c p q r k j 1 (by decide) hb hc) hp
    ⟨by dsimp [q']; omega, by dsimp [q']; omega⟩ hg hgb ⟨by rw [he]; exact hjlo, by rw [he]; exact hjhi⟩
    (hd'.trans hd) _ _ _

theorem T_tern (n : ℕ) : ∀ a b c p q r : ℤ, 0 < a → a ≤ n → 0 < a * b - p ^ 2 →
    Even a → Even b → Even c → T_det a b c p q r = 10 →
    ∀ x y z : ℤ, ∃ X Y Z : ℤ, T_F a b c p q r x y z = Q X Y Z := by
  induction n with
  | zero =>
    intro a b c p q r ha hn
    exfalso
    omega
  | succ n ih =>
    intro a b c p q r ha hn hm hea heb hec hd x y z
    have hD : (a * b - p ^ 2) * (a * c - q ^ 2) - (a * r - p * q) ^ 2 = 10 * a := by
      rw [T_adj_det, hd]; ring
    obtain ⟨s, t, u, v, hδ, hbd⟩ :=
      T_bin_red (a * b - p ^ 2) (a * r - p * q) (a * c - q ^ 2) hm (by rw [hD]; omega)
    have hg := T_G_pos (a * b - p ^ 2) (a * r - p * q) (a * c - q ^ 2) s t u v hm
      (by rw [hD]; omega) hδ
    rw [hD] at hbd
    obtain ⟨k, hk1, hk2⟩ := T_round a (p * s + q * u) ha
    obtain ⟨b', c', p', q', r', hc', hp', hkey, hdet, hval⟩ := T_transform a b c p q r s t u v k hδ
    rw [← hp'] at hk1 hk2
    have hb'e : Even b' := by
      rw [hp'] at hkey
      have : a * (b' - T_F a b c p q r k s u) = 0 := by
        unfold T_G at hkey
        unfold T_F
        linear_combination hkey
      have hbb : b' = T_F a b c p q r k s u := by
        rcases mul_eq_zero.mp this with h | h
        · omega
        · omega
      rw [hbb]
      exact T_even a b c p q r k s u hea heb hec
    have hc'e : Even c' := by
      rw [hc']
      simpa [T_F, T_G, add_comm, add_left_comm, add_assoc] using T_even a b c p q r 0 t v hea heb hec
    generalize T_G (a * b - p ^ 2) (a * r - p * q) (a * c - q ^ 2) s u = g at hkey hbd hg
    obtain ⟨x', y', z', hxyz⟩ := hval x y z
    rw [hxyz]
    by_cases ha2 : a = 2
    · subst a
      have hs : T_F b' 2 c' p' q' r' x' y' z' = T_F 2 b' c' p' r' q' y' x' z' := by unfold T_F; ring
      rw [hs]
      apply T_small b' c' p' r' q' hb'e hc'e ⟨by omega, by omega⟩
      · rw [mul_comm, hkey]; exact hg
      · rw [mul_comm, hkey]; nlinarith
      · rw [T_det_swap, hdet, hd]
    · have ha4 : 4 ≤ a := by obtain ⟨l, hl⟩ := hea; omega
      have hb'lt : b' < a := by
        by_contra! hcon
        have h4 : 4 * p' ^ 2 ≤ a ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.2 hk2) (show 0 ≤ a + 2 * p' by linarith)]
        have h5 : a * a ≤ b' * a := mul_le_mul_of_nonneg_right hcon ha.le
        have h6 : 3 * a ^ 2 ≤ 4 * g := by nlinarith
        have h7 : 9 * a ^ 4 ≤ 16 * g ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.2 h6)
            (add_nonneg (show (0 : ℤ) ≤ 4 * g by linarith) (show (0 : ℤ) ≤ 3 * a ^ 2 by positivity))]
        have h8 : 64 ≤ a ^ 3 := by
          nlinarith [mul_nonneg (sub_nonneg.2 ha4) (sq_nonneg a), mul_nonneg (sub_nonneg.2 ha4) ha.le]
        have h9 : 64 * a ≤ a ^ 4 := by nlinarith [mul_le_mul_of_nonneg_right h8 ha.le]
        nlinarith
      have hb'pos : 0 < b' := by nlinarith [sq_nonneg p']
      exact ih b' a c' p' q' r' hb'pos (by push_cast at hn; omega) (by rw [hkey]; exact hg)
        hb'e hea hc'e (hdet.trans hd) x' y' z'

/-! ### Construction of an even ternary form with the prescribed first coefficient -/

theorem primeClass (d r bound : ℕ) (hd : 0 < d)
    (hr : IsCoprime (r : ℤ) (d : ℤ)) :
    ∃ P : ℕ, P.Prime ∧ bound < P ∧ (P : ℤ) ≡ r [ZMOD (d : ℤ)] := by
  letI : NeZero d := ⟨hd.ne'⟩
  have hunit : IsUnit (r : ZMod d) :=
    (ZMod.isUnit_iff_coprime r d).2 (Nat.isCoprime_iff_coprime.mp hr)
  obtain ⟨P, hPgt, hP, hmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit bound
  refine ⟨P, hP, hPgt, (ZMod.intCast_eq_intCast_iff (P : ℤ) r d).mp ?_⟩
  exact_mod_cast hmod

theorem primeOne (m : ℕ) (hm : 0 < m) (hm5 : m % 5 ≠ 0) :
    ∃ P : ℕ, P.Prime ∧ m < P ∧ P % 5 = 2 ∧ (4*(m : ℤ)) ∣ (P : ℤ)+1 := by
  have chooseK : ∀ u : Fin 5, u.val ≠ 0 → ∃ k : Fin 5,
      0 < k.val ∧ ((4*(u.val : ℤ)*k.val)-1) % 5 = 2 := by decide
  obtain ⟨k,hk,hk5⟩ := chooseK ⟨m%5, by omega⟩ hm5
  let r := 4*m*k.val-1
  have hr : (r : ℤ) = 4*(m : ℤ)*k.val-1 := by
    have hpos : 0 < 4*m*k.val := by positivity
    have h : 1 ≤ 4*m*k.val := by omega
    dsimp [r]
    rw [Nat.cast_sub h]
    push_cast
    ring
  have hrmod : (r : ℤ)%5 = 2 := by
    have h : (m : ℤ) = 5*((m : ℤ)/5) + ((m%5 : ℕ) : ℤ) := by omega
    have h' : (r : ℤ) = 4*((m%5 : ℕ) : ℤ)*k.val-1+5*(4*((m : ℤ)/5)*k.val) := by
      rw [hr]
      linear_combination (4*(k.val : ℤ))*h
    simpa [h', Int.add_mul_emod_self_left] using hk5
  have hc4 : IsCoprime (r : ℤ) (4*(m : ℤ)) := by
    exact ⟨-1, k.val, by rw [hr]; ring⟩
  have hc5 : IsCoprime (r : ℤ) 5 := by
    apply Nat.isCoprime_iff_coprime.mpr
    refine ((Nat.prime_five.coprime_iff_not_dvd).2 ?_).symm
    intro hd
    have hh : (5 : ℤ) ∣ (r : ℤ) := by exact_mod_cast hd
    have := Int.emod_eq_zero_of_dvd hh
    omega
  obtain ⟨P,hP,hgt,hPmod⟩ := primeClass (20*m) r m (by positivity) (by
    push_cast
    convert hc4.mul_right hc5 using 1 <;> ring)
  have hPmod' : (P : ℤ) ≡ r [ZMOD 20*(m : ℤ)] := by exact_mod_cast hPmod
  have e5 : (5 : ℤ) ∣ 20*(m : ℤ) := ⟨4*m, by ring⟩
  have e4 : 4*(m : ℤ) ∣ 20*(m : ℤ) := ⟨5, by ring⟩
  have hP5 := hPmod'.of_dvd e5
  change (P : ℤ) % 5 = (r : ℤ) % 5 at hP5
  have hdiv := (hPmod'.of_dvd e4).symm.dvd
  obtain ⟨t,ht⟩ := hdiv
  refine ⟨P,hP,hgt,by omega,⟨t+k.val, ?_⟩⟩
  linear_combination ht + hr

theorem primeFive (m : ℕ) (hm : 0 < m) (hm5 : m % 5 ≠ 0) :
    ∃ P : ℕ, P.Prime ∧ m < P ∧ (4*(m : ℤ)) ∣ (P : ℤ)+5 := by
  let r := 8*m-5
  have hr : (r : ℤ) = 8*(m : ℤ)-5 := by
    dsimp [r]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hc : IsCoprime (5 : ℤ) (4*(m : ℤ)) := by
    change IsCoprime ((5:ℕ):ℤ) (((4*m):ℕ):ℤ)
    apply Nat.isCoprime_iff_coprime.mpr
    apply (Nat.prime_five.coprime_iff_not_dvd).2
    intro h
    rcases (Nat.prime_five.dvd_mul).mp h with h | h
    · norm_num at h
    · have := Nat.mod_eq_zero_of_dvd h
      omega
  obtain ⟨a,b,hab⟩ := hc
  obtain ⟨P,hP,hgt,hPmod⟩ := primeClass (4*m) r m (by positivity) (by
    push_cast
    refine ⟨-a,b+2*a, ?_⟩
    rw [hr]
    linear_combination hab)
  have hPmod' : (P : ℤ) ≡ r [ZMOD 4*(m : ℤ)] := by exact_mod_cast hPmod
  obtain ⟨t,ht⟩ := hPmod'.symm.dvd
  refine ⟨P,hP,hgt,⟨t+2, ?_⟩⟩
  linear_combination ht + hr

theorem oddReciprocity (u P : ℕ) (hu : Odd u) (hP : P % 4 = 3)
    (q : ℤ) (hmod : (P : ℤ) % (u : ℤ) = (-q) % (u : ℤ)) :
    jacobiSym (u : ℤ) P = jacobiSym q u := by
  have hodd : Odd P := Nat.odd_iff.mpr (by omega)
  have hu2 := Nat.odd_iff.mp hu
  rcases (by omega : u%4=1 ∨ u%4=3) with h | h
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four h hodd, jacobiSym.mod_left' hmod,
      jacobiSym.neg _ hu, ZMod.χ₄_nat_one_mod_four h, one_mul]
  · rw [jacobiSym.quadratic_reciprocity_three_mod_four h hP, jacobiSym.mod_left' hmod,
      jacobiSym.neg _ hu, ZMod.χ₄_nat_three_mod_four h]
    ring

theorem twoFive : jacobiSym 2 5 = -1 := by
  rw [jacobiSym.at_two (by decide), ZMod.χ₈_nat_eq_if_mod_eight]
  norm_num

theorem fiveCharacter (m : ℕ) (hm : m % 5 = 2 ∨ m % 5 = 3) :
    jacobiSym (m : ℤ) 5 = -1 := by
  rcases hm with h | h
  · rw [jacobiSym.mod_left' (show (m : ℤ)%5=(2:ℤ)%5 by omega)]
    exact twoFive
  · rw [jacobiSym.mod_left' (show (m : ℤ)%5=(3:ℤ)%5 by omega)]
    have hr := jacobiSym.quadratic_reciprocity_one_mod_four (a:=5) (b:=3) (by decide) (by decide)
    change jacobiSym 5 3 = jacobiSym 3 5 at hr
    rw [← hr, jacobiSym.mod_left' (show (5:ℤ)%3=2%3 by decide), jacobiSym.at_two (by decide),
      ZMod.χ₈_nat_eq_if_mod_eight]
    norm_num

theorem twoCharacter (P : ℕ) (hP : P % 4 = 3) :
    jacobiSym 2 P = if P % 8 = 3 then -1 else 1 := by
  rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)), ZMod.χ₈_nat_eq_if_mod_eight]
  have ho : P%2 ≠ 0 := by omega
  have hc : P%8 = 3 ∨ P%8 = 7 := by omega
  rcases hc with h | h <;> simp [ho,h]

theorem auxCharacter (m P : ℕ) (hm : 0 < m) (q : ℤ) (hq : q = 1 ∨ q = 5)
    (hdiv : 4*(m : ℤ) ∣ (P : ℤ)+q) :
    jacobiSym (m : ℤ) P = if q=1 then 1 else jacobiSym (m : ℤ) 5 := by
  obtain ⟨j,u,hu,hmu⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : m ≠ 0)
  have hd4 : (4 : ℤ) ∣ (P : ℤ)+q := dvd_trans (dvd_mul_right _ _) hdiv
  have hP : P%4=3 := by
    have he := Int.emod_eq_zero_of_dvd hd4
    rcases hq with rfl | rfl <;> omega
  have hund : (u : ℤ) ∣ (P : ℤ)+q := dvd_trans (by rw [hmu]; push_cast; exact ⟨4*2^j, by ring⟩) hdiv
  have hmod : (P : ℤ) % (u : ℤ) = (-q) % (u : ℤ) :=
    (Int.modEq_iff_dvd.mpr (show (u : ℤ) ∣ -q-(P : ℤ) by
      simpa [neg_add_rev,sub_eq_add_neg] using dvd_neg.mpr hund) : _)
  have hrec := oddReciprocity u P hu hP q hmod
  have h2 : jacobiSym 2 P ^ j = (if q=1 then 1 else (-1 : ℤ)) ^ j := by
    rcases j with _ | j
    · simp
    · have hm2 : (2 : ℤ) ∣ (m : ℤ) := by
        rw [hmu]
        push_cast
        rw [pow_succ']
        exact ⟨2^j*u, by ring⟩
      have hd8 : (8:ℤ) ∣ (P : ℤ)+q := by
        obtain ⟨k,hk⟩ := hm2
        have h8 : (8:ℤ) ∣ 4*(m : ℤ) := ⟨k, by rw [hk]; ring⟩
        exact dvd_trans h8 hdiv
      have h8 := Int.emod_eq_zero_of_dvd hd8
      rcases hq with rfl | rfl
      · simp [twoCharacter P hP, show P%8≠3 by omega]
      · simp [twoCharacter P hP, show P%8=3 by omega]
  rw [hmu, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, jacobiSym.mul_left, jacobiSym.pow_left,
    h2,hrec]
  rcases hq with rfl | rfl
  · simp
  · have h5 : jacobiSym 5 u = jacobiSym (u : ℤ) 5 := by
      simpa using jacobiSym.quadratic_reciprocity_one_mod_four (a:=5) (by decide) hu
    have hc : jacobiSym 2 5 = -1 := twoFive
    rw [h5, jacobiSym.mul_left, jacobiSym.pow_left,hc]
    simp

theorem squareRootAux (m P s : ℕ) (hP : P.Prime) (hm : 0 < m) (hmp : m < P)
    (hJ : jacobiSym (-(s:ℤ)*(m:ℤ)) P = 1) :
    ∃ e c : ℕ, s + m*e^2 = P*c := by
  letI := Fact.mk hP
  obtain ⟨r,hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one hJ
  have hm0 : (m : ZMod P) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    intro h
    exact (not_le.mpr hmp) (Nat.le_of_dvd hm h)
  refine ⟨(r*(m : ZMod P)⁻¹).val, ?_⟩
  have he : ((s+m*(r*(m : ZMod P)⁻¹).val^2 : ℕ) : ZMod P) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    push_cast at hr
    have hi := mul_inv_cancel₀ hm0
    calc
      (s : ZMod P) + m*(r * (m : ZMod P)⁻¹)^2 =
          s + (r*r)*(m : ZMod P)⁻¹*((m : ZMod P)*(m : ZMod P)⁻¹) := by ring
      _ = 0 := by rw [← hr,hi]; linear_combination (-(s : ZMod P))*hi
  exact (ZMod.natCast_eq_zero_iff _ _).mp he

theorem gram (m : ℕ) (hm : 0 < m) :
    (m % 5 ≠ 0 → ∃ b c p r : ℤ, Even b ∧ Even c ∧
      0 < (2*(m : ℤ))*b-p^2 ∧ ((2*(m : ℤ))*b-p^2)*c-(2*(m : ℤ))*r^2=10) ∧
    ((m%5=2 ∨ m%5=3) → ∃ b c p r : ℤ, Even b ∧ Even c ∧
      0 < (10*(m : ℤ))*b-p^2 ∧ ((10*(m : ℤ))*b-p^2)*c-(10*(m : ℤ))*r^2=10) := by
  constructor
  · intro hm5
    obtain ⟨P,hP,hgt,hP5,hdiv⟩ := primeOne m hm hm5
    have hP4 : P%4=3 := by
      have he := Int.emod_eq_zero_of_dvd (dvd_trans (dvd_mul_right (4:ℤ) (m:ℤ)) hdiv)
      omega
    have hodd : Odd P := Nat.odd_iff.mpr (by omega)
    have hJ1 : jacobiSym (m:ℤ) P = 1 := by
      simpa using auxCharacter m P hm 1 (Or.inl rfl) hdiv
    have hJ5 : jacobiSym 5 P = -1 := by
      simpa using (jacobiSym.quadratic_reciprocity_one_mod_four (a:=5) (by decide) hodd).trans
        (fiveCharacter P (Or.inl hP5))
    have hJ : jacobiSym (-(5:ℤ)*(m:ℤ)) P = 1 := by
      rw [jacobiSym.mul_left, jacobiSym.neg _ hodd, ZMod.χ₄_nat_three_mod_four hP4, hJ1,hJ5]
      norm_num
    obtain ⟨e,c,hc⟩ := squareRootAux m P 5 hP hm hgt (by exact hJ)
    have hc' : (5:ℤ)+(m:ℤ)*(e:ℤ)^2=(P:ℤ)*(c:ℤ) := by exact_mod_cast hc
    obtain ⟨k,hk⟩ := hdiv
    refine ⟨2*k,2*c,1,e,⟨k,by ring⟩,⟨c,by ring⟩,?_,?_⟩
    · nlinarith [show 0 < (P:ℤ) by exact_mod_cast hP.pos]
    · have he : 2*(m:ℤ)*(2*k)-1^2=(P:ℤ) := by linear_combination -hk
      rw [he]
      linear_combination -2*hc'
  · intro hm5
    obtain ⟨P,hP,hgt,hdiv⟩ := primeFive m hm (by omega)
    have hP4 : P%4=3 := by
      have he := Int.emod_eq_zero_of_dvd (dvd_trans (dvd_mul_right (4:ℤ) (m:ℤ)) hdiv)
      omega
    have hodd : Odd P := Nat.odd_iff.mpr (by omega)
    have hJ1 : jacobiSym (m:ℤ) P = -1 := by
      simpa [fiveCharacter m hm5] using auxCharacter m P hm 5 (Or.inr rfl) hdiv
    have hJ : jacobiSym (-(1:ℤ)*(m:ℤ)) P = 1 := by
      rw [jacobiSym.mul_left, jacobiSym.neg _ hodd, ZMod.χ₄_nat_three_mod_four hP4, hJ1]
      norm_num
    obtain ⟨e,c,hc⟩ := squareRootAux m P 1 hP hm hgt (by exact hJ)
    have hc' : (1:ℤ)+(m:ℤ)*(e:ℤ)^2=(P:ℤ)*(c:ℤ) := by exact_mod_cast hc
    obtain ⟨k,hk⟩ := hdiv
    refine ⟨2*k,2*c,5,e,⟨k,by ring⟩,⟨c,by ring⟩,?_,?_⟩
    · nlinarith [show 0 < (P:ℤ) by exact_mod_cast hP.pos]
    · have he : 10*(m:ℤ)*(2*k)-5^2=5*(P:ℤ) := by linear_combination -5*hk
      rw [he]
      linear_combination -10*hc'

/-! ### Choosing an admissible center for large indices -/

def remainderNumerator (n B : ℤ) : ℤ := 2*n+5*B-15*B^2

theorem smallResidue : ∀ (n : Fin 12) (b : Fin 24), ∃ i : Fin 15,
    (remainderNumerator n.val ((b.val : ℤ)-i.val)) % 24 = 12 ∨
    (remainderNumerator n.val ((b.val : ℤ)-i.val)) % 24 = 18 := by decide

theorem fiveResidue : ∀ (n : Fin 15) (b : Fin 15), ∃ i : Fin 15,
    (remainderNumerator (5 * (n.val : ℤ)) ((b.val : ℤ)-i.val)) % 150 = 60 ∨
    (remainderNumerator (5 * (n.val : ℤ)) ((b.val : ℤ)-i.val)) % 150 = 90 := by decide

theorem windowResidue (n b : ℤ) :
    ∃ i : ℤ, 0 ≤ i ∧ i < 15 ∧
      if n % 5 = 0 then
        remainderNumerator n (b-i) % 150 = 60 ∨ remainderNumerator n (b-i) % 150 = 90
      else
        remainderNumerator n (b-i) % 24 = 12 ∨ remainderNumerator n (b-i) % 24 = 18 := by
  split_ifs with hn
  · let x : Fin 15 := ⟨((n/5)%15).toNat, by omega⟩
    let y : Fin 15 := ⟨(b%15).toNat, by omega⟩
    obtain ⟨i, hi⟩ := fiveResidue x y
    refine ⟨i.val, by positivity, by exact_mod_cast i.isLt, ?_⟩
    let j := (n/5)/15
    let k := b/15
    have hn' : n = 75*j+5*(x.val : ℤ) := by dsimp [j,x]; omega
    have hb' : b = 15*k+(y.val : ℤ) := by dsimp [k,y]; omega
    have e : remainderNumerator n (b-i.val) =
        remainderNumerator (5*(x.val : ℤ)) ((y.val : ℤ)-i.val) +
          150 * (j - 22*k - 3*k*((y.val : ℤ)-i.val) - 22*k*(k-1) - k*(k-1)/2) := by
      rw [hn', hb']
      unfold remainderNumerator
      have hk : k*(k-1) % 2 = 0 := by
        rw [Int.mul_emod]
        rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h | h
        · rw [h]; simp
        · have hm : (k-1) % 2 = 0 := by omega
          rw [hm]; simp
      have hh : 2*(k*(k-1)/2) = k*(k-1) := by omega
      linear_combination 75*hh
    rw [e, Int.add_mul_emod_self_left]
    exact hi
  · let x : Fin 12 := ⟨(n%12).toNat, by omega⟩
    let y : Fin 24 := ⟨(b%24).toNat, by omega⟩
    obtain ⟨i, hi⟩ := smallResidue x y
    refine ⟨i.val, by positivity, by exact_mod_cast i.isLt, ?_⟩
    let j := n/12
    let k := b/24
    have hn' : n = 12*j+(x.val : ℤ) := by dsimp [j,x]; omega
    have hb' : b = 24*k+(y.val : ℤ) := by dsimp [k,y]; omega
    have e : remainderNumerator n (b-i.val) =
        remainderNumerator x.val ((y.val : ℤ)-i.val) +
          24 * (j + 5*k - 30*k*((y.val : ℤ)-i.val) - 360*k*k) := by
      rw [hn', hb']
      unfold remainderNumerator
      ring
    rw [e, Int.add_mul_emod_self_left]
    exact hi

theorem chooseB (n : ℕ) (hn : 262144 ≤ n) :
    ∃ B R : ℤ, 0 ≤ B ∧ 0 < R ∧ R ≤ B^2 ∧ remainderNumerator n B = 3*R ∧
      (if (n : ℤ) % 5 = 0 then R % 50 = 20 ∨ R % 50 = 30
       else R % 8 = 4 ∨ R % 8 = 6) ∧
      ((n : ℤ) % 5 ≠ 0 → R % 5 ≠ 0) := by
  let m := (24*n+4)/5
  let s := Nat.sqrt m
  let b := (s+1)/6
  have hs1 : s^2 ≤ m := Nat.sqrt_le' m
  have hs2 : m < (s+1)^2 := Nat.lt_succ_sqrt' m
  have hb : 186 ≤ b := by
    by_contra! h
    have hsmall : (s+1)^2 ≤ 1116^2 := Nat.pow_le_pow_left (by dsimp [b] at h; omega) 2
    dsimp [m] at hs2
    omega
  have hB1 : 5 * (6*(b : ℤ)-1)^2 ≤ 24*(n : ℤ)+4 := by
    have hl : (6*(b : ℤ)-1)^2 ≤ (s : ℤ)^2 := by
      apply pow_le_pow_left₀ <;> dsimp [b] at * <;> omega
    have h : (5 : ℤ)*(s : ℤ)^2 ≤ 24*(n : ℤ)+4 := by
      have hh : 5*s^2 ≤ 24*n+4 := by dsimp [m] at hs1; omega
      exact_mod_cast hh
    omega
  have hB2 : 24*(n : ℤ)+5 ≤ 5 * (6*((b : ℤ)+1)-1)^2 := by
    have hl : ((s : ℤ)+1)^2 ≤ (6*((b : ℤ)+1)-1)^2 := by
      apply pow_le_pow_left₀ <;> dsimp [b] at * <;> omega
    have h : 24*(n : ℤ)+5 ≤ (5 : ℤ)*((s : ℤ)+1)^2 := by
      have hh : 24*n+5 ≤ 5*(s+1)^2 := by dsimp [m] at hs2; omega
      exact_mod_cast hh
    omega
  obtain ⟨i, hi, hi', hres⟩ := windowResidue (n : ℤ) b
  let B : ℤ := (b : ℤ)-i
  let E := remainderNumerator n B
  have hBe : 172 ≤ B := by dsimp [B]; omega
  have her : 3*(E/3) = E := by
    change (if (n : ℤ)%5=0 then E%150=60 ∨ E%150=90 else E%24=12 ∨ E%24=18) at hres
    split_ifs at hres <;> omega
  have hp : 0 < E := by
    have hh : (6*B-1)^2 ≤ (6*(b : ℤ)-1)^2 := by
      apply pow_le_pow_left₀ <;> dsimp [B] at * <;> omega
    have hE : 12*E = 24*(n : ℤ)+5-5*(6*B-1)^2 := by dsimp [E, remainderNumerator]; ring
    omega
  have hle : E/3 ≤ B^2 := by
    have hh : (6*((b : ℤ)+1)-1)^2 ≤ (6*(B+15)-1)^2 := by
      apply pow_le_pow_left₀ <;> dsimp [B] at * <;> omega
    have hbig := mul_nonneg (show 0 ≤ B-172 by omega) (show 0 ≤ B+22 by omega)
    have hE : 12*E = 24*(n : ℤ)+5-5*(6*B-1)^2 := by dsimp [E, remainderNumerator]; ring
    nlinarith
  refine ⟨B, E/3, by omega, by omega, hle, her.symm, ?_, ?_⟩
  · change (if (n : ℤ)%5=0 then E%150=60 ∨ E%150=90 else E%24=12 ∨ E%24=18) at hres
    split_ifs at hres ⊢ <;> omega
  · intro hn5 hR
    have hE : E = 2*(n : ℤ)+5*(B-3*B^2) := by dsimp [E, remainderNumerator]; ring
    omega

/-! ### Two reflected representations -/

theorem representR (R : ℤ) (hR : 0 < R) (he : R%2=0)
    (h : R%5 ≠ 0 ∨ R%50=20 ∨ R%50=30) :
    ∃ x y z w : ℤ, x+y+z+2*w=0 ∧ x^2+y^2+z^2+2*w^2=R := by
  have hgram : ∃ b c p r : ℤ, Even b ∧ Even c ∧ 0 < R*b-p^2 ∧
      (R*b-p^2)*c-R*r^2=10 := by
    rcases h with h5 | h50
    · let m := (R/2).toNat
      have hm : 0 < m := by dsimp [m]; omega
      have he : R=2*(m:ℤ) := by dsimp [m]; omega
      have hm5 : m%5 ≠ 0 := by omega
      rw [he]
      exact (gram m hm).1 hm5
    · let m := (R/10).toNat
      have hm : 0 < m := by dsimp [m]; omega
      have he : R=10*(m:ℤ) := by dsimp [m]; omega
      have hm5 : m%5=2 ∨ m%5=3 := by dsimp [m]; omega
      rw [he]
      exact (gram m hm).2 hm5
  obtain ⟨b,c,p,r,hb,hc,hminor,hdet⟩ := hgram
  have heven : Even R := ⟨R/2,by omega⟩
  have hd : T_det R b c p 0 r = 10 := by
    unfold T_det
    linear_combination hdet
  obtain ⟨u,v,t,ht⟩ := T_tern R.toNat R b c p 0 r hR (by omega) hminor heven hb hc hd 1 0 0
  refine ⟨u+v+t,-u,-v+t,-t,by ring,?_⟩
  unfold T_F Q at ht
  unfold T_F at ht
  linear_combination -ht

theorem penCast (k : ℕ) : 2*(pen k:ℤ) = 3*(k:ℤ)^2-(k:ℤ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · norm_num [pen]
  · have hsub : 1 ≤ 3*k := by omega
    have hd : k*(3*k-1)%2=0 := by
      rw [Nat.mul_mod]
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · rw [h]; simp
      · have hz : (3*k-1)%2=0 := by omega
        rw [hz]; simp
    have he : 2*pen k=k*(3*k-1) := by unfold pen; omega
    have ht : 2*(pen k:ℤ) = (k:ℤ) * ((3*k-1 : ℕ):ℤ) := by exact_mod_cast he
    rw [Nat.cast_sub hsub] at ht
    push_cast at ht
    linear_combination ht

theorem shiftNonneg {B v : ℤ} (hB : 0 ≤ B) (hv : v^2 ≤ B^2) : 0 ≤ B+v := by
  by_contra! h
  have hpos := mul_pos (show 0 < -v-B by omega) (show 0 < -v+B by omega)
  nlinarith

theorem shiftedRep (n : ℕ) (B R x y z w : ℤ) (hB : 0 ≤ B) (hR : R ≤ B^2)
    (hn : remainderNumerator n B = 3*R)
    (hlin : x+y+z+2*w=0) (hsq : x^2+y^2+z^2+2*w^2=R) (hxy : x≤y) (hyz : y≤z) :
    IsRep n ((B+x).toNat,(B+y).toNat,(B+z).toNat,(B+w).toNat) := by
  have hx := shiftNonneg hB (show x^2 ≤ B^2 by nlinarith [sq_nonneg y,sq_nonneg z,sq_nonneg w])
  have hy := shiftNonneg hB (show y^2 ≤ B^2 by nlinarith [sq_nonneg x,sq_nonneg z,sq_nonneg w])
  have hz := shiftNonneg hB (show z^2 ≤ B^2 by nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg w])
  have hw := shiftNonneg hB (show w^2 ≤ B^2 by nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg z,sq_nonneg w])
  change (B+x).toNat ≤ (B+y).toNat ∧ (B+y).toNat ≤ (B+z).toNat ∧
    pen (B+x).toNat+pen (B+y).toNat+pen (B+z).toNat+2*pen (B+w).toNat=n
  refine ⟨by omega,by omega,?_⟩
  have hp1 := penCast (B+x).toNat
  have hp2 := penCast (B+y).toNat
  have hp3 := penCast (B+z).toNat
  have hp4 := penCast (B+w).toNat
  rw [Int.toNat_of_nonneg hx] at hp1
  rw [Int.toNat_of_nonneg hy] at hp2
  rw [Int.toNat_of_nonneg hz] at hp3
  rw [Int.toNat_of_nonneg hw] at hp4
  have he : 2*((pen (B+x).toNat:ℤ)+(pen (B+y).toNat:ℤ)+(pen (B+z).toNat:ℤ)+2*(pen (B+w).toNat:ℤ))=2*(n:ℤ) := by
    unfold remainderNumerator at hn
    linear_combination hp1 + hp2 + hp3 + 2*hp4 + (6*B-1)*hlin + 3*hsq - hn
  have h : (pen (B+x).toNat:ℤ)+(pen (B+y).toNat:ℤ)+(pen (B+z).toNat:ℤ)+2*(pen (B+w).toNat:ℤ)=(n:ℤ) := by omega
  exact_mod_cast h

theorem doubleSquareMod (x modulus : ℤ) :
    (2*x^2)%modulus = (2*(x%modulus)^2)%modulus := by
  simp only [pow_two]
  rw [Int.mul_emod 2 (x*x) modulus, Int.mul_emod 2 ((x%modulus)*(x%modulus)) modulus,
    Int.mul_emod x x modulus]

theorem noDoubleSquare (R : ℤ) (h : (R%8=4 ∨ R%8=6) ∨ (R%50=20 ∨ R%50=30))
    (x : ℤ) : R ≠ 2*x^2 := by
  intro he
  subst R
  rcases h with h | h
  · have h2 : (2*x^2)%8=0 ∨ (2*x^2)%8=2 := by
      rw [doubleSquareMod]
      generalize hu : x%8 = u
      have hul : 0 ≤ u := by omega
      have huu : u < 8 := by omega
      interval_cases u <;> decide
    omega
  · have hx : (2*x^2)%25 ≠ 5 ∧ (2*x^2)%25 ≠ 20 := by
      rw [doubleSquareMod]
      generalize hu : x%25 = u
      have hul : 0 ≤ u := by omega
      have huu : u < 25 := by omega
      interval_cases u <;> decide
    omega

theorem reflectZero (B v : ℤ) (hB : 0 ≤ B) (hv : v^2 ≤ B^2)
    (h : (B+v).toNat = (B+ -v).toNat) : v=0 := by
  have hplus := shiftNonneg hB hv
  have hminus := shiftNonneg hB (show (-v)^2 ≤ B^2 by simpa using hv)
  have h' := congrArg (fun k : ℕ => (k:ℤ)) h
  rw [Int.toNat_of_nonneg hplus, Int.toNat_of_nonneg hminus] at h'
  omega

theorem reflDistinct (B R X Y Z w : ℤ) (hB : 0 ≤ B) (hRle : R ≤ B^2)
    (hlin : X+Y+Z+2*w=0) (hsq : X^2+Y^2+Z^2+2*w^2=R)
    (hs : (R%8=4 ∨ R%8=6) ∨ (R%50=20 ∨ R%50=30)) :
    (show RepTuple from ((B+X).toNat,(B+Y).toNat,(B+Z).toNat,(B+w).toNat)) ≠
      ((B+ -Z).toNat,(B+ -Y).toNat,(B+ -X).toNat,(B+ -w).toNat) := by
  intro heq
  have hyEq := congrArg (fun t : RepTuple => t.2.1) heq
  have hwEq := congrArg (fun t : RepTuple => t.2.2.2) heq
  have hySq : Y^2 ≤ B^2 := by nlinarith [sq_nonneg X, sq_nonneg Z, sq_nonneg w]
  have hwSq : w^2 ≤ B^2 := by nlinarith [sq_nonneg X, sq_nonneg Y, sq_nonneg Z, sq_nonneg w]
  have hY := reflectZero B Y hB hySq hyEq
  have hw := reflectZero B w hB hwSq hwEq
  have hXZ : Z = -X := by omega
  have hr : R=2*X^2 := by
    rw [hY,hw,hXZ] at hsq
    linear_combination -hsq
  exact noDoubleSquare R hs X hr

theorem large (n : ℕ) (hn : 262144 ≤ n) : 2 ≤ a n := by
  obtain ⟨B,R,hB,hR,hRle,he,hres,hnd⟩ := chooseB n hn
  have hs : (R%8=4 ∨ R%8=6) ∨ (R%50=20 ∨ R%50=30) := by
    split_ifs at hres <;> tauto
  have heven : R%2=0 := by omega
  have hv : R%5 ≠ 0 ∨ R%50=20 ∨ R%50=30 := by split_ifs at hres with hn5 <;> tauto
  obtain ⟨x,y,z,w,hlin,hsq⟩ := representR R hR heven hv
  obtain ⟨X,Y,Z,hXY,hYZ,h1,h2⟩ := sortThree id (·^2) x y z
  simp only [id_eq] at h1
  have hlin' : X+Y+Z+2*w=0 := by linarith
  have hsq' : X^2+Y^2+Z^2+2*w^2=R := by linarith
  have hlin2 : -Z + -Y + -X + 2*(-w)=0 := by linarith
  have hsq2 : (-Z)^2+(-Y)^2+(-X)^2+2*(-w)^2=R := by linear_combination hsq'
  have ha := shiftedRep n B R X Y Z w hB hRle he hlin' hsq' hXY hYZ
  have hb := shiftedRep n B R (-Z) (-Y) (-X) (-w) hB hRle he hlin2 hsq2 (by omega) (by omega)
  exact countTwo n _ _ ha hb (reflDistinct B R X Y Z w hB hRle hlin' hsq' hs)

end A275824

theorem OMA.solution : type_of% @OMA.S_oeis_a275824.main := by
  intro n
  by_cases hn : n < 138
  · exact A275824.small n hn
  · have hcount : 2 ≤ OMA.S_oeis_a275824.a n := by
      by_cases hbig : n < 262144
      · exact A275824.medium n (by omega) hbig
      · exact A275824.large n (by omega)
    exact ⟨by omega, by omega⟩
